#!/usr/bin/env python3
"""Mishkah free publisher (replaces Metricool / Claude Duet). Python 3 standard library only.

Runs from GitHub Actions in the public repo mishkahdawah/mishkah-media (.github/workflows/publish.yml, every 10 minutes).
Reads queue/v2/<New York day>.json (queue v2, written by tools/post_queue.py; Duet's v1 lists in queue/ are not touched), posts what is due, and keeps a ledger
results/<day>.json keyed by job key. Never posts twice: a "claimed" record is committed AND pushed before any API call that
could publish; a claim left without a result is checked on the platform first and, if unclear, becomes needs_check.

  publish.py --mode dry|test|live [--root <repo checkout>] [--now 2026-12-15T15:00:00Z]

  dry   print the plan, no network writes, no ledger
  test  Facebook: upload an unpublished photo and delete it. Instagram: create a container and read its status (never
        published). Zernio: ask its validation endpoint (no post is created). Nothing is written to the ledger.
  live  post for real

Final split (owner, $0, no Meta API): this publisher posts INSTAGRAM (carousel, reel) and TIKTOK through Zernio (BACKEND below).
Facebook gets the Instagram posts from Meta's own auto-share; YouTube stays on the Claude Duet list. The Meta Graph code is kept
but unused: a Facebook job (or an Instagram job with INSTAGRAM_VIA=meta) without Meta secrets is `skipped_not_configured`
(reported once, never red).

Secrets (environment, never printed): ZERNIO_API_KEY, ZERNIO_INSTAGRAM_ACCOUNT, ZERNIO_TIKTOK_ACCOUNT (and ZERNIO_YOUTUBE_ACCOUNT
if YouTube is ever listed here). Dormant Meta path only: META_PAGE_TOKEN, FB_PAGE_ID, IG_USER_ID. Optional: INSTAGRAM_VIA=meta,
META_GRAPH_VERSION (default v24.0), PUBLISH_GIT=1 (commit + push the ledger itself).
"""
import argparse
import datetime as dt
import json
import os
import re
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from zoneinfo import ZoneInfo

NY = ZoneInfo("America/New_York")
GRAPH_VERSION_DEFAULT = "v24.0"  # Meta retires old versions after ~2 years: bump when a run reports a version error
ZERNIO_BASE = "https://api.zernio.com/v2"
MEDIA_RE = re.compile(r"^https://raw\.githubusercontent\.com/mishkahdawah/mishkah-media/[0-9a-f]{40}/\S+$")
PLATFORMS = ("instagram", "facebook", "tiktok", "youtube")
TYPES = {
    "instagram": ("carousel", "reel", "photo"),
    "facebook": ("photo", "reel", "video"),
    "tiktok": ("video",),
    "youtube": ("short", "video"),
}
META = ("instagram", "facebook")   # platforms the (dormant) Meta Graph code can post to
# Which backend posts each platform. Explicit on purpose: Instagram -> Zernio by default (INSTAGRAM_VIA=meta switches it to the
# dormant Graph code); Facebook only has the Graph path, so without Meta secrets its jobs are skipped_not_configured.
BACKEND = {"instagram": "zernio", "facebook": "meta", "tiktok": "zernio", "youtube": "zernio"}
LATE_MIN = 90              # a job later than this after its due time is expired, never posted (owner rule)
ZERNIO_AHEAD_MIN = 60      # an Instagram/TikTok/YouTube job is sent to Zernio only when due is this close (so a removed job is cancelled)
TRIES = 3                  # HTTP tries on 5xx / 429
MAX_ATTEMPTS = 3           # runs that may claim the same job
BACKOFF = 2.0
POLL_INTERVAL = 10
POLL_MAX = 300             # seconds to wait for an Instagram container
ZERNIO_KEY_HOURS = 20      # Zernio keeps an Idempotency-Key 24 h: resend the same key only inside this window
IG_CAPTION_MAX = 2200
TIKTOK_CAPTION_MAX = 2200
YT_TITLE_MAX = 100
YT_DESC_MAX = 5000         # BYTES (utf-8), YouTube's limit
FB_CAPTION_MAX = 60000
IG_CAROUSEL_MAX = 20       # Zernio's carousel limit (JPEG or PNG, 8 MB each). The dormant Meta path only took 10.

SECRET_NAMES = ("META_PAGE_TOKEN", "FB_PAGE_ID", "IG_USER_ID", "ZERNIO_API_KEY", "ZERNIO_INSTAGRAM_ACCOUNT",
                "ZERNIO_TIKTOK_ACCOUNT", "ZERNIO_YOUTUBE_ACCOUNT")
_secrets = []


def now():
    return dt.datetime.now(dt.timezone.utc)


def sleep(s):
    time.sleep(s)


def iso(t):
    return t.astimezone(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def iso_us(t):
    return t.astimezone(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%S.%fZ")


def parse_time(s):
    s = s.strip()
    if s.endswith("Z"):
        s = s[:-1] + "+00:00"
    s = re.sub(r"([+-]\d\d)(\d\d)$", r"\1:\2", s)  # +0000 -> +00:00
    t = dt.datetime.fromisoformat(s)
    return t if t.tzinfo else t.replace(tzinfo=dt.timezone.utc)


# ---------------------------------------------------------------- logging (never secrets)
def scrub(s):
    s = str(s)
    for v in _secrets:
        if v and len(v) >= 6:
            s = s.replace(v, "***")
    return s


def log(*a):
    print(scrub(" ".join(str(x) for x in a)), flush=True)


# ---------------------------------------------------------------- errors
class ApiError(Exception):
    def __init__(self, status, code, message, retryable=False, ambiguous=False):
        self.status, self.code, self.message = status, code, message
        self.retryable, self.ambiguous = retryable, ambiguous
        super().__init__(scrub(f"HTTP {status} code {code}: {message}"))


class MetaAuthError(Exception):
    """Meta error 190: the token is invalid. Stop every Meta job in this run."""


class PersistError(Exception):
    """The ledger could not be saved durably: stop before any API call."""


# ---------------------------------------------------------------- HTTP layer (tests replace http_request)
def http_request(method, url, headers=None, body=None, timeout=120):
    """Return (status, headers dict, body bytes). Never raises for HTTP errors."""
    req = urllib.request.Request(url, data=body, method=method, headers=headers or {})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            return r.status, dict(r.headers), r.read()
    except urllib.error.HTTPError as e:
        return e.code, dict(e.headers), e.read()


def _error_fields(data, status):
    e = data.get("error") if isinstance(data, dict) else None
    if isinstance(e, dict):
        return e.get("code"), str(e.get("message") or e.get("error_user_msg") or "")[:300], bool(e.get("is_transient"))
    if isinstance(data, dict) and data.get("message"):
        return data.get("code"), str(data["message"])[:300], False
    return None, "", False


META_TRANSIENT = {1, 2, 4, 17, 32, 341, 368, 613}


def request_json(kind, method, url, headers=None, body=None, retry_5xx=True, timeout=120):
    """One logical call with up to TRIES tries. kind is 'meta' or 'zernio'.
    retry_5xx=False is for the step that publishes: a 5xx or a dropped connection may have worked, so it is not
    repeated blindly (ApiError.ambiguous=True; the caller checks the platform)."""
    last = None
    for attempt in range(1, TRIES + 1):
        transport = False
        try:
            status, hdrs, raw = http_request(method, url, headers, body, timeout)
        except (urllib.error.URLError, OSError, TimeoutError) as e:
            status, hdrs, raw, transport = 0, {}, b"", True
            log(f"  http {method} transport error: {type(e).__name__}")
        try:
            data = json.loads(raw.decode("utf-8")) if raw else {}
        except ValueError:
            data = {}
        if 200 <= status < 300:
            return status, hdrs, data
        code, msg, transient = _error_fields(data, status)
        if kind == "meta" and (code == 190 or status == 401):
            raise MetaAuthError(f"Meta error 190: {msg}")
        server = transport or status >= 500
        meta_transient = kind == "meta" and status != 429 and (code in META_TRANSIENT or transient)
        if not retry_5xx and meta_transient:
            server = True  # the publishing call: "transient" may still mean it went through
        retryable = server or status == 429 or meta_transient \
            or (kind == "zernio" and status == 409 and code == "idempotency_conflict")
        last = ApiError(status, code, msg, retryable=retryable, ambiguous=server)
        log(f"  http {method} -> {status} code={code} msg={msg[:160]} (try {attempt}/{TRIES})")
        if retryable and not (server and not retry_5xx) and attempt < TRIES:
            wait = BACKOFF * (2 ** (attempt - 1))
            ra = (hdrs or {}).get("Retry-After") or (hdrs or {}).get("retry-after")
            if ra and str(ra).isdigit():
                wait = min(int(ra), 60)
            sleep(wait)
            continue
        raise last
    raise last


# ---------------------------------------------------------------- queue validation (also used by tools/post_queue.py)
def validate_job(j, day=None):
    """Return a list of problems (empty = fine)."""
    p = []
    for k in ("key", "post_id", "platform", "type", "due", "media"):
        if not j.get(k):
            p.append(f"missing {k}")
    if p:
        return p
    if j["platform"] not in PLATFORMS:
        return [f"bad platform {j['platform']}"]
    if j["type"] not in TYPES[j["platform"]]:
        return [f"{j['platform']} has no type {j['type']}"]
    try:
        due = parse_time(j["due"])
        if "T" not in j["due"] or not re.search(r"(Z|[+-]\d\d:?\d\d)$", j["due"]):
            p.append("due needs an offset")
        elif day and due.astimezone(NY).strftime("%Y-%m-%d") != day:
            p.append(f"due {j['due']} is not on New York day {day}")
        elif due.astimezone(NY).utcoffset() != parse_time(j["due"]).utcoffset():
            p.append(f"due offset {j['due'][-6:]} is not New York's at that time "
                     f"({due.astimezone(NY).isoformat()[-6:]}); use America/New_York")
    except ValueError:
        p.append(f"bad due {j['due']}")
    if not isinstance(j["media"], list) or not j["media"]:
        return p + ["media must be a list of urls"]
    for u in j["media"]:
        if not isinstance(u, str) or not MEDIA_RE.match(u):
            p.append(f"media url is not a commit-pinned mishkah-media raw url: {str(u)[:90]}")
    t, pf = j["type"], j["platform"]
    exts = [u.rsplit(".", 1)[-1].lower() for u in j["media"] if isinstance(u, str)]
    if t in ("reel", "video", "short") and (len(j["media"]) != 1 or exts != ["mp4"]):
        p.append(f"{pf} {t} needs exactly one .mp4")
    if pf == "instagram" and t in ("carousel", "photo"):
        if any(e not in ("jpg", "jpeg", "png") for e in exts):
            p.append("Instagram images must be JPEG or PNG")
        if t == "photo" and len(exts) != 1:
            p.append("Instagram photo needs exactly one image")
        if t == "carousel" and not 2 <= len(exts) <= IG_CAROUSEL_MAX:
            p.append(f"Instagram carousel needs 2 to {IG_CAROUSEL_MAX} images, got {len(exts)}")
    if pf == "facebook" and t == "photo" and any(e not in ("png", "jpg", "jpeg") for e in exts):
        p.append("Facebook photo must be png/jpg")
    cap = j.get("caption") or ""
    if pf in ("instagram", "facebook", "tiktok") and not cap:
        p.append("caption is empty")
    if pf == "facebook" and len(cap) > FB_CAPTION_MAX:
        p.append(f"Facebook caption {len(cap)} > {FB_CAPTION_MAX}")
    if pf == "instagram" and len(cap) > IG_CAPTION_MAX:
        p.append(f"Instagram caption {len(cap)} > {IG_CAPTION_MAX}")
    if pf == "tiktok" and len(cap) > TIKTOK_CAPTION_MAX:
        p.append(f"TikTok caption {len(cap)} > {TIKTOK_CAPTION_MAX}")
    if pf == "youtube":
        title = j.get("title") or ""
        if not title:
            p.append("YouTube title is empty")
        if len(title) > YT_TITLE_MAX:
            p.append(f"YouTube title {len(title)} > {YT_TITLE_MAX}")
        desc = j.get("description") or ""
        if len(desc.encode("utf-8")) > YT_DESC_MAX:
            p.append(f"YouTube description is {len(desc.encode('utf-8'))} bytes > {YT_DESC_MAX}")
        if "<" in title or ">" in title or "<" in desc or ">" in desc:
            p.append("YouTube title and description cannot contain < or >")
    return p


def validate_queue(q, day=None):
    """Return a list of problems for a whole queue v2 file."""
    if not isinstance(q, dict) or q.get("v") != 2 or not isinstance(q.get("jobs"), list):
        return ["not a queue v2 file (needs v:2 and jobs[])"]
    p, seen = [], set()
    for j in q["jobs"]:
        k = j.get("key", "?")
        if k in seen:
            p.append(f"{k}: duplicate key")
        seen.add(k)
        p += [f"{k}: {x}" for x in validate_job(j, day)]
    return p


# ---------------------------------------------------------------- ledger
WEAK_STATES = ("claimed", "failed", "scheduled")
OUTCOME_STATES = ("published", "scheduled", "needs_check", "failed", "expired", "cancelled")


def _ts(rec):
    try:
        return parse_time((rec or {}).get("updated") or "1970-01-01T00:00:00Z")
    except ValueError:
        return parse_time("1970-01-01T00:00:00Z")


def prefer(mine, disk):
    """Which of two records of one job wins when the ledger is merged. `cancelled` always beats claimed/failed/scheduled
    (the owner's word), but never a published fact. Otherwise the newer `updated` wins; a tie goes to the one on disk."""
    ms, ds = mine.get("state"), disk.get("state")
    if ds == "cancelled" and ms in WEAK_STATES:
        return disk
    if ms == "cancelled" and ds in WEAK_STATES:
        return mine
    return disk if _ts(disk) >= _ts(mine) else mine


class Ledger:
    """results/<day>.json. save() merges the file as it is on disk (see prefer), writes it, then calls
    persist(message, path): commit locally FIRST, then pull --rebase and push. A step that must be durable (a claim, a stage
    marker before a publish call) raises PersistError if it could not be pushed; an outcome record (published, scheduled...)
    never loses the local commit: the failure is logged and the next save or the workflow's last step pushes again.
    refresh() = pull + merge, used right before a job is claimed."""

    def __init__(self, path, day, persist=None, sync=None):
        self.path, self.day, self.persist, self.sync = path, day, persist, sync
        self.data = {"v": 1, "day": day, "jobs": {}}
        self.unpushed = False
        self._read_disk(merge=False)

    def _read_disk(self, merge=True):
        if not os.path.exists(self.path):
            return
        with open(self.path, encoding="utf-8") as f:
            disk = json.load(f)
        disk.setdefault("jobs", {})
        if not merge:
            self.data = disk
            return
        for k, r in disk["jobs"].items():
            mine = self.data["jobs"].get(k)
            self.data["jobs"][k] = r if mine is None else prefer(mine, r)

    def refresh(self):
        if self.sync:
            self.sync()
        self._read_disk(merge=True)

    def get(self, key):
        return self.data["jobs"].get(key)

    def update(self, key, message, **fields):
        rec = self.data["jobs"].setdefault(key, {"attempts": 0, "ids": {}})
        ids = fields.pop("ids", None)
        if ids:
            rec["ids"].update(ids)
        rec.update(fields)
        stamp, prev = now(), _ts(rec) if rec.get("updated") else None
        if prev and stamp <= prev:
            stamp = prev + dt.timedelta(microseconds=1)   # always strictly newer than our own earlier copy
        rec["updated"] = iso_us(stamp)
        self.save(message, durable=rec.get("state") not in OUTCOME_STATES)
        return rec

    def save(self, message, durable=True):
        os.makedirs(os.path.dirname(self.path), exist_ok=True)
        self._read_disk(merge=True)
        tmp = self.path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(self.data, f, ensure_ascii=False, indent=1, sort_keys=True)
            f.write("\n")
        os.replace(tmp, self.path)
        if self.persist:
            try:
                self.persist(message, self.path)
                self.unpushed = False
            except PersistError as e:
                self.unpushed = True
                if durable:
                    raise
                log(f"  ledger saved and committed here but not pushed yet ({e}); it is pushed again later")
            self._read_disk(merge=True)  # the pull may have brought in the owner's edits


def _git(*a, cwd=None):
    return subprocess.run(a, capture_output=True, text=True, cwd=cwd, stdin=subprocess.DEVNULL)


def git_sync(path=None):
    """Bring in what others pushed (the owner's cancel, a daily-run queue) before the ledger is written."""
    cwd = os.path.dirname(path) if path else None
    r = _git("git", "pull", "--rebase", "--autostash", "-q", cwd=cwd)
    if r.returncode:
        _git("git", "rebase", "--abort", cwd=cwd)
        raise PersistError("git pull failed: " + r.stderr.strip()[:200])


def git_persist(message, path):
    """Commit locally first, then pull --rebase and push (3 tries). The local commit is kept whatever happens to the push;
    PersistError says it is not on GitHub yet."""
    cwd, name = os.path.dirname(path), os.path.basename(path)
    r = _git("git", "add", "--", name, cwd=cwd)
    if r.returncode:
        raise PersistError("git add failed: " + r.stderr.strip()[:200])
    if _git("git", "diff", "--cached", "--quiet", cwd=cwd).returncode != 0:
        r = _git("git", "commit", "-q", "-m", message, cwd=cwd)
        if r.returncode:
            raise PersistError("git commit failed: " + r.stderr.strip()[:200])
    last = ""
    for i in range(3):
        p = _git("git", "push", "-q", cwd=cwd)
        if p.returncode == 0:
            return
        last = p.stderr.strip()[:150]
        if _git("git", "pull", "--rebase", "--autostash", "-q", cwd=cwd).returncode:
            _git("git", "rebase", "--abort", cwd=cwd)
            raise PersistError("pull --rebase conflicted; the record is committed here only: " + last)
    raise PersistError("push failed 3 times; the record is committed here only: " + last)


# ---------------------------------------------------------------- context
class Ctx:
    def __init__(self, mode, env, root, persist=None, sync=None):
        self.mode, self.env, self.root = mode, env, root
        self.persist, self.sync = persist, sync
        self.ledgers = {}       # day -> Ledger, for the attention report
        self.graph_version = env.get("META_GRAPH_VERSION") or GRAPH_VERSION_DEFAULT
        self.meta_token = env.get("META_PAGE_TOKEN", "")
        self.fb_page = env.get("FB_PAGE_ID", "")
        self.ig_user = env.get("IG_USER_ID", "")
        self.zkey = env.get("ZERNIO_API_KEY", "")
        self.zaccount = {"instagram": env.get("ZERNIO_INSTAGRAM_ACCOUNT", ""), "tiktok": env.get("ZERNIO_TIKTOK_ACCOUNT", ""),
                         "youtube": env.get("ZERNIO_YOUTUBE_ACCOUNT", "")}
        # Instagram goes through Zernio (owner's final split). INSTAGRAM_VIA=meta switches the dormant Graph API code back on.
        self.backend = dict(BACKEND, instagram=(env.get("INSTAGRAM_VIA") or BACKEND["instagram"]).lower())
        self.meta_stopped = False
        self.bad = []   # (key, state) of jobs that failed / need a look this run
        for n in SECRET_NAMES:
            if env.get(n) and env[n] not in _secrets:
                _secrets.append(env[n])

    def is_meta(self, platform):
        """True for a platform posted through the Meta Graph API (Facebook always; Instagram only if INSTAGRAM_VIA=meta)."""
        return self.backend[platform] == "meta"

    def has_secrets(self, platform):
        if platform == "instagram" and self.is_meta(platform):
            return bool(self.meta_token and self.ig_user)
        if platform == "facebook":
            return bool(self.meta_token and self.fb_page)
        return bool(self.zkey and self.zaccount.get(platform))


def norm(s):
    return re.sub(r"\s+", " ", (s or "").replace("\r", "")).strip()


# ---------------------------------------------------------------- Meta Graph API
def graph(ctx, method, path, params=None, retry_5xx=True):
    url = f"https://graph.facebook.com/{ctx.graph_version}/{path.lstrip('/')}"
    headers = {"Authorization": "Bearer " + ctx.meta_token}
    body = None
    params = {k: v for k, v in (params or {}).items() if v is not None}
    if method == "GET":
        if params:
            url += "?" + urllib.parse.urlencode(params)
    else:
        body = urllib.parse.urlencode(params).encode()
        headers["Content-Type"] = "application/x-www-form-urlencoded"
    return request_json("meta", method, url, headers, body, retry_5xx=retry_5xx)[2]


def ig_container(ctx, params):
    return graph(ctx, "POST", f"{ctx.ig_user}/media", params)["id"]


def ig_status(ctx, cid):
    d = graph(ctx, "GET", cid, {"fields": "status_code,status"})
    return d.get("status_code", ""), d.get("status", "")


def ig_wait(ctx, cid, max_wait=None):
    """FINISHED -> True. IN_PROGRESS past POLL_MAX -> None. ERROR/EXPIRED -> raises ApiError."""
    waited = 0
    while True:
        code, status = ig_status(ctx, cid)
        if code == "FINISHED":
            return True
        if code in ("ERROR", "EXPIRED"):
            raise ApiError(400, code, f"container {code}: {status}", retryable=False)
        if waited >= (POLL_MAX if max_wait is None else max_wait):
            return None
        sleep(POLL_INTERVAL)
        waited += POLL_INTERVAL


def upload_resumable_reel(ctx, caption, url):
    """Fallback when Instagram cannot fetch the video from raw.githubusercontent (octet-stream): send the bytes."""
    status, _, blob = http_request("GET", url, {}, None, 300)
    if status != 200 or not blob:
        raise ApiError(status, "download", "could not download the video to upload it", retryable=True)
    c = graph(ctx, "POST", f"{ctx.ig_user}/media", {"media_type": "REELS", "upload_type": "resumable",
                                                    "caption": caption, "share_to_feed": "false"})
    cid, uri = c["id"], c.get("uri") or f"https://rupload.facebook.com/ig-api-upload/{ctx.graph_version}/{c['id']}"
    request_json("meta", "POST", uri, {"Authorization": "OAuth " + ctx.meta_token, "offset": "0",
                                        "file_size": str(len(blob))}, blob, timeout=600)
    return cid


def _in_window(stamp, since, until):
    """A platform timestamp must exist and fall between the claim and now (a little slack either side)."""
    if not stamp:
        return False
    t = parse_time(stamp)
    return since - dt.timedelta(minutes=2) <= t <= until + dt.timedelta(minutes=5)


def ig_find(ctx, job, since, until):
    """Caption AND media type AND time (after the claim) must all match."""
    want = {"carousel": "CAROUSEL_ALBUM", "photo": "IMAGE", "reel": "VIDEO"}[job["type"]]
    d = graph(ctx, "GET", f"{ctx.ig_user}/media",
              {"fields": "id,caption,permalink,timestamp,media_type,media_product_type", "limit": "25"})
    for m in d.get("data", []):
        if norm(m.get("caption")) == norm(job["caption"]) and m.get("media_type") == want \
                and _in_window(m.get("timestamp"), since, until):
            return m["id"], m.get("permalink")
    return None


def fb_find(ctx, job, since, until):
    caption = norm(job["caption"])
    where = ((f"{ctx.fb_page}/posts", "message"),) if job["type"] == "photo" else \
        ((f"{ctx.fb_page}/videos", "description"), (f"{ctx.fb_page}/video_reels", "description"))
    for path, text_field in where:
        try:
            d = graph(ctx, "GET", path, {"fields": f"id,{text_field},created_time,permalink_url", "limit": "15"})
        except ApiError:
            continue
        for m in d.get("data", []):
            if norm(m.get(text_field)) == caption and _in_window(m.get("created_time"), since, until):
                u = m.get("permalink_url")
                if u and u.startswith("/"):
                    u = "https://www.facebook.com" + u
                return m["id"], u
    return None


def meta_find(ctx, job, since, until=None):
    return (ig_find if job["platform"] == "instagram" else fb_find)(ctx, job, since, until or now())


def ig_wait_all(ctx, ids, max_wait=None):
    """Poll several containers together: all FINISHED -> True; still going past the cap -> None; ERROR/EXPIRED -> ApiError."""
    waited = 0
    while True:
        codes = [ig_status(ctx, c)[0] for c in ids]
        for c in codes:
            if c in ("ERROR", "EXPIRED"):
                raise ApiError(400, c, f"container {c}", retryable=False)
        if all(c == "FINISHED" for c in codes):
            return True
        if waited >= (POLL_MAX if max_wait is None else max_wait):
            return None
        sleep(POLL_INTERVAL)
        waited += POLL_INTERVAL


def ig_publish(ctx, job, led, rec):
    key, t = job["key"], job["type"]
    cap = job["caption"]
    ids = rec.get("ids", {})
    cid, method = ids.get("container_id"), ids.get("method")
    if cid and rec.get("stage") == "processing":
        try:
            code, _ = ig_status(ctx, cid)
        except ApiError:
            code = "ERROR"
        if code in ("ERROR", "EXPIRED"):
            cid = None
    else:
        cid = None
    if not cid:
        method = "url"
        if t == "carousel":
            kids = ids.get("child_ids") if rec.get("stage") == "children" else None
            ready = None
            if kids:  # resumed: the children were made by an earlier run
                try:
                    ready = ig_wait_all(ctx, kids)
                except ApiError as e:
                    if e.code != "EXPIRED":
                        raise
                    kids = None
            if not kids:
                led.update(key, f"publisher: {key} creating Instagram carousel items", stage="creating", ids={"child_ids": []})
                kids = [ig_container(ctx, {"image_url": u, "is_carousel_item": "true"}) for u in job["media"]]
                led.update(key, f"publisher: {key} carousel items made", stage="children", ids={"child_ids": kids})
                ready = ig_wait_all(ctx, kids)
            if not ready:
                log(f"  {key}: carousel items still processing; resumes next run")
                return "in_progress"
            cid = ig_container(ctx, {"media_type": "CAROUSEL", "children": ",".join(kids), "caption": cap})
        else:
            led.update(key, f"publisher: {key} creating Instagram container", stage="creating")
            if t == "photo":
                cid = ig_container(ctx, {"image_url": job["media"][0], "caption": cap})
            else:
                try:
                    cid = ig_container(ctx, {"media_type": "REELS", "video_url": job["media"][0], "caption": cap,
                                             "share_to_feed": "false"})
                except ApiError as e:
                    if e.retryable:
                        raise
                    log(f"  video_url refused ({e.code}); uploading the bytes instead")
                    cid, method = upload_resumable_reel(ctx, cap, job["media"][0]), "resumable"
        led.update(key, f"publisher: {key} Instagram container made", stage="processing",
                   ids={"container_id": cid, "method": method})
    try:
        ready = ig_wait(ctx, cid)
    except ApiError as e:
        if t != "reel" or e.retryable or method == "resumable":
            raise
        log(f"  Instagram could not fetch the video ({e.code}); uploading the bytes instead")
        cid = upload_resumable_reel(ctx, cap, job["media"][0])
        led.update(key, f"publisher: {key} Instagram container remade", stage="processing",
                   ids={"container_id": cid, "method": "resumable"})
        ready = ig_wait(ctx, cid)
    if not ready:
        log(f"  {key}: container {cid} still processing; resumes next run")
        return "in_progress"
    led.update(key, f"publisher: {key} publishing to Instagram", stage="publishing")
    media = graph(ctx, "POST", f"{ctx.ig_user}/media_publish", {"creation_id": cid}, retry_5xx=False)["id"]
    url = None
    try:
        url = graph(ctx, "GET", media, {"fields": "permalink"}).get("permalink")
    except (ApiError, MetaAuthError):
        pass
    return {"media_id": media}, url


def fb_reel_ready(ctx, vid, max_wait=None):
    """Poll the uploaded reel before finishing it: True when the upload is complete, None while still going."""
    waited = 0
    while True:
        s = graph(ctx, "GET", vid, {"fields": "status"}).get("status") or {}
        up = (s.get("uploading_phase") or {}).get("status")
        if up == "complete" or s.get("video_status") in ("upload_complete", "ready"):
            return True
        if up == "error" or s.get("video_status") == "error":
            raise ApiError(400, "fb_upload", "Facebook could not take the reel upload", retryable=True)
        if waited >= (POLL_MAX if max_wait is None else max_wait):
            return None
        sleep(POLL_INTERVAL)
        waited += POLL_INTERVAL


def fb_publish(ctx, job, led, rec):
    key, t, page = job["key"], job["type"], ctx.fb_page
    cap = job["caption"]
    ids = rec.get("ids", {})
    resumed = rec.get("stage") == "processing"
    photos = ids.get("photo_ids") if resumed else None
    vid = ids.get("video_id") if resumed else None
    if t == "photo":
        led.update(key, f"publisher: {key} creating Facebook upload", stage="creating")
        if not photos or len(photos) != len(job["media"]):
            photos = [graph(ctx, "POST", f"{page}/photos", {"url": u, "published": "false"})["id"] for u in job["media"]]
            led.update(key, f"publisher: {key} Facebook photos uploaded", stage="processing", ids={"photo_ids": photos})
        led.update(key, f"publisher: {key} publishing to Facebook", stage="publishing")
        params = {"message": cap}
        for i, pid in enumerate(photos):
            params[f"attached_media[{i}]"] = json.dumps({"media_fbid": pid})
        post = graph(ctx, "POST", f"{page}/feed", params, retry_5xx=False)["id"]
        return {"post_id": post}, f"https://www.facebook.com/{post}"
    if t == "reel":
        if not vid:
            led.update(key, f"publisher: {key} creating Facebook reel upload", stage="creating")
            try:
                s = graph(ctx, "POST", f"{page}/video_reels", {"upload_phase": "start"})
            except ApiError as e:
                if e.retryable:
                    raise
                s = None
                log(f"  video_reels refused ({e.code}); using /videos")
            if s:
                vid = s["video_id"]
                request_json("meta", "POST", s["upload_url"],
                             {"Authorization": "OAuth " + ctx.meta_token, "file_url": job["media"][0]})
                led.update(key, f"publisher: {key} Facebook reel uploaded", stage="processing", ids={"video_id": vid})
        if vid:
            try:
                ready = fb_reel_ready(ctx, vid)
            except ApiError:
                led.update(key, f"publisher: {key} Facebook reel upload failed", stage="creating", ids={"video_id": None})
                raise
            if not ready:
                log(f"  {key}: Facebook reel {vid} still uploading; resumes next run")
                return "in_progress"
            led.update(key, f"publisher: {key} publishing Facebook reel", stage="publishing")
            graph(ctx, "POST", f"{page}/video_reels", {"video_id": vid, "upload_phase": "finish",
                                                       "video_state": "PUBLISHED", "description": cap}, retry_5xx=False)
            return {"video_id": vid}, f"https://www.facebook.com/reel/{vid}"
    led.update(key, f"publisher: {key} publishing Facebook video", stage="publishing")
    v = graph(ctx, "POST", f"{page}/videos", {"file_url": job["media"][0], "description": cap,
                                              "title": (job.get("title") or "")[:100] or None}, retry_5xx=False)["id"]
    return {"video_id": v}, f"https://www.facebook.com/{v}"


# ---------------------------------------------------------------- Zernio (TikTok, YouTube)
PUBLIC_VALUES = ("public", "PUBLIC_TO_EVERYONE")


def zernio_body(ctx, job):
    p = job["platform"]
    if p == "instagram":
        # Carousel/photo: images by URL (JPEG or PNG). A single video is always a Reel. Reels are NOT also put on the grid
        # (shareToFeed false: the carousel is the grid post). No first comment is set, so there is none.
        # Field names follow Zernio's Instagram page (v1 name platformSpecificData; v2 name platformOptions): `test` mode asks
        # Zernio's validation endpoint before the first live run.
        opts = {"shareToFeed": False} if job["type"] == "reel" else {}
        content = job["caption"]
        kind = "video" if job["type"] == "reel" else "image"
        return {"content": content,
                "mediaItems": [{"type": kind, "url": u} for u in job["media"]],
                "platforms": [{"platform": p, "accountId": ctx.zaccount[p], "platformOptions": opts}],
                "timezone": "America/New_York", "scheduledFor": job["due"]}
    if p == "tiktok":
        # Owner rules: public, no music (autoAddMusic off, no sound added). Consent flags are the ones Zernio lists as required.
        opts = {"privacyLevel": "PUBLIC_TO_EVERYONE", "allowComment": True, "allowDuet": False, "allowStitch": False,
                "contentPreviewConfirmed": True, "expressConsentGiven": True, "videoMadeWithAi": False,
                "commercialContentType": "none", "autoAddMusic": False}
        content = job["caption"]
    else:
        # Field names follow Zernio's YouTube page (v1 name platformSpecificData, v2 name platformOptions); `test` mode
        # asks Zernio's validation endpoint before the first live run.
        opts = {"title": job["title"], "visibility": "public", "madeForKids": False, "containsSyntheticMedia": False,
                "categoryId": "27"}
        content = job.get("description") or ""
    return {"content": content,
            "mediaItems": [{"type": "video", "url": u} for u in job["media"]],
            "platforms": [{"platform": p, "accountId": ctx.zaccount[p], "platformOptions": opts}],
            "timezone": "America/New_York", "scheduledFor": job["due"]}


def zernio_call(ctx, method, path, body=None, key=None):
    headers = {"Authorization": "Bearer " + ctx.zkey, "Content-Type": "application/json", "Accept": "application/json"}
    if key:
        headers["Idempotency-Key"] = key
    data = json.dumps(body).encode() if body is not None else None
    return request_json("zernio", method, ZERNIO_BASE + path, headers, data)


def zernio_send(ctx, job):
    status, hdrs, d = zernio_call(ctx, "POST", "/posts", zernio_body(ctx, job), key=job["key"])
    post = d.get("post", d) if isinstance(d, dict) else {}
    pid = post.get("id") or ""
    if not pid:
        loc = (hdrs or {}).get("Location") or (hdrs or {}).get("location") or ""
        pid = loc.rsplit("/", 1)[-1]
    if not pid:
        raise ApiError(status, "no_id", "Zernio answered without a post id", ambiguous=True)
    return pid, post, status


def zernio_leg(post, platform):
    for leg in post.get("platforms") or []:
        if leg.get("platform") in (platform, None):
            return leg
    return {}


def zernio_refresh(ctx, job, led, rec):
    pid = rec.get("ids", {}).get("zernio_post_id")
    if not pid:
        return
    due = parse_time(job["due"])
    if due + dt.timedelta(minutes=2) > now():
        return
    _, _, d = zernio_call(ctx, "GET", f"/posts/{pid}")
    post = d.get("post", d) if isinstance(d, dict) else {}
    leg = zernio_leg(post, job["platform"])
    st, key = leg.get("status"), job["key"]
    if st == "published":
        seen = (leg.get("platformOptions") or {}).get("privacyLevel") or (leg.get("platformOptions") or {}).get("visibility") \
            or leg.get("visibility") or post.get("visibility")
        fields = {"state": "published", "url": leg.get("platformPostUrl"), "error": None,
                  "published_at": leg.get("publishedAt") or iso(now())}
        if seen:
            fields["visibility"] = str(seen)
        if seen and str(seen) not in PUBLIC_VALUES:
            fields["warning"] = f"published but visibility is {seen}, not public"
            bad(ctx, key, "not_public")
        led.update(key, f"publisher: {key} published", ids={"platform_post_id": leg.get("platformPostId")}, **fields)
        log(f"  {key}: published {leg.get('platformPostUrl')} visibility={seen or 'unknown'}")
    elif st in ("failed", "cancelled"):
        err = leg.get("error") or {}
        msg = err.get("message") if isinstance(err, dict) else str(err)
        led.update(key, f"publisher: {key} failed on Zernio", state="failed", retryable=False,
                   error=f"zernio {st}: {str(msg)[:250]}")
        bad(ctx, key, "failed")
        log(f"  {key}: FAILED {msg}")
    elif now() > due + dt.timedelta(minutes=LATE_MIN):
        bad(ctx, key, "late")  # sent to Zernio but still not published well after its time
        log(f"  {key}: still {st or 'unknown'} on Zernio {LATE_MIN}+ minutes after its time")


def cancel_job(root, day, key, env, persist=None, sync=None):
    """Mark one job cancelled in the ledger (the publisher then never posts it). If it was already sent to Zernio, delete
    it there first. Refuses when the post may be live (published, a publish call sent, needs_check)."""
    ctx = Ctx("live", env, root)
    led = Ledger(os.path.join(root, "results", f"{day}.json"), day, persist, sync)
    rec = led.get(key)
    st = (rec or {}).get("state")
    if st == "cancelled":
        return {"key": key, "state": "cancelled", "note": "already cancelled"}
    if st in ("published", "needs_check") or (st == "claimed" and rec.get("stage") == "publishing"):
        raise ValueError(f"{key} is {st}: it may be live. Look at the account and remove it there; nothing was changed")
    pid = ((rec or {}).get("ids") or {}).get("zernio_post_id")
    if pid:
        if not ctx.zkey:
            raise ValueError("it was already sent to Zernio: set ZERNIO_API_KEY so it can be deleted there; nothing was changed")
        try:
            _, _, d = zernio_call(ctx, "GET", f"/posts/{pid}")
        except ApiError as e:
            if e.status != 404:
                raise ValueError(f"could not look at the post on Zernio first ({e}); nothing was changed")
            d = None
        if d is not None:
            post = d.get("post", d) if isinstance(d, dict) else {}
            legs = post.get("platforms") or []
            status = (legs[0].get("status") if legs else None) or post.get("status")
            if status in ("failed", "cancelled"):
                pid = None  # nothing left to delete
            elif status not in ("pending", "scheduled"):
                raise ValueError(f"on Zernio it is '{status}': it may be live or going out now. Look at the account and "
                                 f"remove it there; nothing was changed")
            if pid:
                try:
                    zernio_call(ctx, "DELETE", f"/posts/{pid}")
                except ApiError as e:
                    if e.status != 404:
                        raise ValueError(f"Zernio would not delete it ({e}); nothing was changed")
    led.update(key, f"publisher: cancel {key}", state="cancelled", error=None, note="cancelled by the owner")
    return {"key": key, "state": "cancelled", "deleted_on_zernio": bool(pid)}


# ---------------------------------------------------------------- one job
def bad(ctx, key, state):
    if (key, state) not in ctx.bad:
        ctx.bad.append((key, state))


def due_state(job, t, meta=False):
    due = parse_time(job["due"])
    if t - due > dt.timedelta(minutes=LATE_MIN):
        return "expired"
    ahead = 0 if meta else ZERNIO_AHEAD_MIN
    if due - t > dt.timedelta(minutes=ahead):
        return "wait"
    return "go"


def recover_meta(ctx, job, led, rec, t):
    """An earlier run left a claim, or failed after a publish call: the platform decides. True = handled."""
    key = job["key"]
    found = meta_find(ctx, job, parse_time(rec.get("claimed_at") or iso(t)), t)
    if found:
        led.update(key, f"publisher: {key} found on {job['platform']} after an interrupted run", state="published",
                   ids={"media_id": found[0]}, url=found[1], published_at=iso(t), error=None,
                   note="recovered: it was already live")
        log(f"  {key}: already live ({found[0]}), recorded")
        return True
    if rec.get("stage") == "publishing":
        led.update(key, f"publisher: {key} needs a check", state="needs_check",
                   error="a publish call was sent and the post is not visible yet: look at the account, never re-post blindly")
        bad(ctx, key, "needs_check")
        log(f"  {key}: NEEDS CHECK")
        return True
    return False


def run_job(ctx, job, led):
    key, pf = job["key"], job["platform"]
    rec = led.get(key)
    st = rec["state"] if rec else None
    state_on_disk = st
    t = now()
    live = ctx.mode == "live"
    if st == "skipped_not_configured":
        if ctx.is_meta(pf) and ctx.has_secrets(pf):   # the owner has since set the secrets: it is a fresh job again
            rec, st = None, None
        else:
            return
    if st in ("published", "cancelled"):
        return
    if st in ("needs_check", "expired"):
        bad(ctx, key, st)  # loud on every run until the owner settles it
        return
    if st == "failed" and not (rec.get("retryable") and rec.get("attempts", 0) < MAX_ATTEMPTS):
        bad(ctx, key, "failed")
        return
    if st == "scheduled":
        if not ctx.is_meta(pf) and ctx.has_secrets(pf):
            try:
                zernio_refresh(ctx, job, led, rec)
            except (ApiError, PersistError) as e:
                log(f"  {key}: could not refresh from Zernio: {e}")
        return
    d = due_state(job, t, ctx.is_meta(pf))
    can = ctx.has_secrets(pf) and not (ctx.is_meta(pf) and ctx.meta_stopped)
    try:
        # a publish call that may have gone through is settled first, even past the time window
        if live and can and rec and ctx.is_meta(pf) and (st == "claimed" or rec.get("stage") == "publishing"):
            if recover_meta(ctx, job, led, rec, t):
                return
        if live and rec and not ctx.is_meta(pf) and rec.get("first_sent_at") and st in ("claimed", "failed"):
            if t - parse_time(rec["first_sent_at"]) > dt.timedelta(hours=ZERNIO_KEY_HOURS) or d == "expired":
                led.update(key, f"publisher: {key} needs a check", state="needs_check",
                           error="a send to Zernio may have gone through and the safe resend window is over: look in Zernio")
                bad(ctx, key, "needs_check")
                return
        if d == "expired":
            if live:
                led.update(key, f"publisher: {key} expired", state="expired",
                           error=f"more than {LATE_MIN} minutes late; not posted")
            bad(ctx, key, "expired")
            log(f"  {key}: EXPIRED (due {job['due']}), not posted")
            return
        if d == "wait":
            log(f"  {key}: waits until {job['due']}")
            return
        if not ctx.has_secrets(pf):
            if ctx.is_meta(pf):
                # Instagram/Facebook are normally posted by Claude Duet. A job listed here without Meta secrets is
                # reported once and then left alone (not red on every run).
                if live:
                    led.update(key, f"publisher: {key} not configured", state="skipped_not_configured",
                               error=f"no Meta secrets: {pf} is not posted by the publisher")
                log(f"  {key}: {pf} is not configured here (no Meta secrets); skipped, reported once")
            else:
                bad(ctx, key, "no_secrets")
                log(f"  {key}: DUE but secrets for {pf} are not set")
            return
        if ctx.is_meta(pf) and ctx.meta_stopped:
            bad(ctx, key, "meta_token")
            log(f"  {key}: skipped, Meta token is invalid this run")
            return
        if live and ctx.is_meta(pf) and rec and rec.get("error_code") == 190:
            graph(ctx, "GET", "me", {"fields": "id"})  # token was invalid last run: one quiet look before claiming again
    except MetaAuthError:
        ctx.meta_stopped = True
        bad(ctx, key, "meta_token")
        log(f"  {key}: Meta token still invalid (190), left as it is")
        return
    except ApiError as e:
        log(f"  {key}: could not look at the platform ({e}); tries again next run")
        bad(ctx, key, "platform_unreachable")
        return
    if ctx.mode == "dry":
        log(f"  {key}: WOULD post ({pf} {job['type']}, {len(job['media'])} file(s))"
            + (f" [{rec['state']} before]" if rec else ""))
        return
    if not live:
        return

    attempts = (rec or {}).get("attempts", 0)
    if attempts >= MAX_ATTEMPTS:
        led.update(key, f"publisher: {key} gave up", state="failed", retryable=False,
                   error=(rec or {}).get("error") or "too many attempts")
        bad(ctx, key, "failed")
        return
    led.refresh()  # pull what the owner may have changed (a cancel) and look at this job's record again
    cur = led.get(key)
    if (cur or {}).get("state") != state_on_disk:
        log(f"  {key}: its record changed to {(cur or {}).get('state')} while the run was going; left for the next run")
        return
    extra = {}
    if not ctx.is_meta(pf):
        extra["first_sent_at"] = (rec or {}).get("first_sent_at") or iso(t)  # never moves: Zernio's 24 h key window runs from here
    led.update(key, f"publisher: claim {key}", state="claimed", attempts=attempts + 1,
               claimed_at=(rec or {}).get("claimed_at") if st == "claimed" else iso(t),
               stage=(rec or {}).get("stage") or "creating", error=None, retryable=None, error_code=None, **extra)
    rec = led.get(key)
    if rec["state"] != "claimed":  # the claim's own save pulled in a cancel
        log(f"  {key}: cancelled by the owner; not posted")
        return
    log(f"  {key}: posting (attempt {rec['attempts']})")
    try:
        if pf == "instagram" and ctx.is_meta(pf):
            res = ig_publish(ctx, job, led, rec)
        elif pf == "facebook":
            res = fb_publish(ctx, job, led, rec)
        else:
            pid, post, status = zernio_send(ctx, job)
            leg = zernio_leg(post, pf)
            led.update(key, f"publisher: {key} sent to Zernio", state="scheduled", ids={"zernio_post_id": pid},
                       url=leg.get("platformPostUrl"), scheduled_for=job["due"], error=None, stage="sent")
            log(f"  {key}: scheduled on Zernio ({pid})")
            return
        if res == "in_progress":
            return
        ids, url = res
        led.update(key, f"publisher: {key} published", state="published", ids=ids, url=url, published_at=iso(now()),
                   error=None, stage="done")
        log(f"  {key}: PUBLISHED {url}")
    except MetaAuthError as e:
        ctx.meta_stopped = True
        cur = led.get(key)  # a 190 means nothing was posted: the publish step may be tried again later
        cids = cur.get("ids") or {}
        back = "children" if cids.get("child_ids") and cur.get("stage") == "children" else \
            "processing" if cids.get("container_id") or cids.get("photo_ids") or cids.get("video_id") else "creating"
        led.update(key, f"publisher: {key} Meta token invalid", state="failed", retryable=True, error=str(e), stage=back,
                   attempts=max(0, cur["attempts"] - 1), error_code=190)
        bad(ctx, key, "meta_token")
        log(f"  {key}: Meta error 190, stopping all Meta jobs this run")
    except ApiError as e:
        if e.ambiguous and ctx.is_meta(pf) and led.get(key).get("stage") == "publishing":
            found = None
            try:
                found = meta_find(ctx, job, parse_time(led.get(key)["claimed_at"]))
            except (ApiError, MetaAuthError):
                pass
            if found:
                led.update(key, f"publisher: {key} published", state="published", ids={"media_id": found[0]},
                           url=found[1], published_at=iso(now()), error=None)
                log(f"  {key}: PUBLISHED after a server error {found[1]}")
                return
            led.update(key, f"publisher: {key} needs a check", state="needs_check", error=f"{e}: publish may or may not have worked")
            bad(ctx, key, "needs_check")
            log(f"  {key}: NEEDS CHECK ({e})")
            return
        if not ctx.is_meta(pf) and e.ambiguous:
            led.update(key, f"publisher: {key} Zernio unclear", state="failed", retryable=True, error=str(e)[:250])
        elif e.status == 409 and e.code == "duplicate_content":
            led.update(key, f"publisher: {key} needs a check", state="needs_check",
                       error="Zernio says this content was already sent in the last 24 h: look in Zernio")
            bad(ctx, key, "needs_check")
            return
        else:
            led.update(key, f"publisher: {key} failed", state="failed", retryable=bool(e.retryable), error=str(e)[:250])
        bad(ctx, key, "failed")
        log(f"  {key}: FAILED {e}")


# ---------------------------------------------------------------- test mode (nothing posted, nothing in the ledger)
def run_test(ctx, jobs):
    done = set()
    for job in jobs:
        pf = job["platform"]
        if pf in done or not ctx.has_secrets(pf):
            continue
        done.add(pf)
        try:
            if pf == "facebook":
                photo = next((j for j in jobs if j["platform"] == "facebook" and j["type"] == "photo"), job)
                pid = graph(ctx, "POST", f"{ctx.fb_page}/photos", {"url": photo["media"][0], "published": "false"})["id"]
                graph(ctx, "DELETE", pid)
                log("  TEST facebook: unpublished photo created and deleted: ok")
            elif pf == "instagram" and ctx.is_meta(pf):
                # can Instagram fetch our raw.githubusercontent links? one image container and one video container, never published
                img = next((j for j in jobs if j["platform"] == "instagram" and j["type"] in ("carousel", "photo")), None)
                vid = next((j for j in jobs if j["platform"] == "instagram" and j["type"] == "reel"), None)
                if img:
                    c = ig_container(ctx, {"image_url": img["media"][0], "is_carousel_item": "true"})
                    log(f"  TEST instagram image: container {'FINISHED' if ig_wait(ctx, c, 60) else 'still processing'} (not published)")
                if vid:
                    c = ig_container(ctx, {"media_type": "REELS", "video_url": vid["media"][0], "caption": "test"})
                    log(f"  TEST instagram reel: container {'FINISHED' if ig_wait(ctx, c, 180) else 'still processing'} (not published)")
            else:
                zernio_call(ctx, "POST", "/posts/validations", zernio_body(ctx, job))
                log(f"  TEST {pf}: Zernio validation ok (nothing created)")
        except (ApiError, MetaAuthError) as e:
            log(f"  TEST {pf}: FAILED {e}")
            bad(ctx, job["key"], "test failed")


# ---------------------------------------------------------------- main
def days_to_run(root, t):
    today = t.astimezone(NY).date()
    out = []
    qdir = os.path.join(root, "queue", "v2")   # Duet's own v1 lists stay in queue/<day>.json, untouched
    for f in sorted(os.listdir(qdir)) if os.path.isdir(qdir) else []:
        m = re.match(r"^(\d{4}-\d\d-\d\d)\.json$", f)
        if m and dt.date.fromisoformat(m.group(1)) >= today - dt.timedelta(days=1):
            out.append(m.group(1))
    return out


def run(ctx):
    t = now()
    all_jobs = []
    for day in days_to_run(ctx.root, t):
        with open(os.path.join(ctx.root, "queue", "v2", f"{day}.json"), encoding="utf-8") as f:
            q = json.load(f)
        if q.get("v") != 2:
            log(f"{day}: queue/v2/{day}.json is not a v2 list, skipped")
            continue
        probs = validate_queue(q, day)
        if probs:
            log(f"{day}: INVALID queue, nothing posted from it:")
            for p in probs:
                log("   ", p)
            bad(ctx, day, "invalid queue")
            continue
        persist = ctx.persist if ctx.mode == "live" else None
        lpath = os.path.join(ctx.root, "results", f"{day}.json")
        sync = (lambda p=lpath: ctx.sync(p)) if ctx.sync and ctx.mode == "live" else None
        led = Ledger(lpath, day, persist, sync)
        ctx.ledgers[day] = led
        log(f"{day}: {len(q['jobs'])} job(s)")
        all_jobs += [(j, led) for j in q["jobs"]]
    if ctx.mode == "test":
        run_test(ctx, [j for j, _ in all_jobs])
        return
    for job, led in sorted(all_jobs, key=lambda x: x[0]["due"]):
        try:
            run_job(ctx, job, led)
        except PersistError as e:
            log(f"STOP: {e}: ledger not saved, nothing more is posted this run")
            bad(ctx, job["key"], "persist")
            return
        except Exception as e:  # leave the claim; the next run checks the platform
            log(f"  {job['key']}: unexpected {type(e).__name__}: {e}")
            bad(ctx, job["key"], "error")


def attention_md(ctx):
    """Markdown list of every job that needs the owner (empty string when none)."""
    if not ctx.bad:
        return ""
    lines = ["The publisher needs a look at these jobs. Open the account, fix or settle each one, then edit its record in "
             "`results/<day>.json` (or run `post_queue.py cancel`). This text is replaced on every run.", ""]
    for key, state in sorted(ctx.bad):
        err = url = ""
        for led in ctx.ledgers.values():
            r = led.get(key)
            if r:
                err, url = (r.get("error") or r.get("warning") or ""), (r.get("url") or "")
        lines.append(f"- `{key}`: **{state}**" + (f": {scrub(err)[:200]}" if err else "") + (f" ({url})" if url else ""))
    return "\n".join(lines) + "\n"


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["dry", "test", "live"], default="dry")
    ap.add_argument("--root", default=".")
    ap.add_argument("--now", help="override the clock (ISO, for dry runs)")
    ap.add_argument("--attention-file", help="write the list of jobs that need the owner here (markdown); empty file when none")
    a = ap.parse_args(argv)
    if a.now:
        fixed = parse_time(a.now)
        globals()["now"] = lambda: fixed
    git = os.environ.get("PUBLISH_GIT") == "1"
    ctx = Ctx(a.mode, os.environ, os.path.abspath(a.root), git_persist if git else None, git_sync if git else None)
    log(f"publisher mode={a.mode} at {iso(now())}")
    run(ctx)
    if ctx.bad:
        log("ATTENTION:", ", ".join(f"{k} ({s})" for k, s in ctx.bad))
    if a.attention_file:
        with open(a.attention_file, "w", encoding="utf-8") as f:
            f.write(attention_md(ctx))
    return 1 if ctx.bad else 0


if __name__ == "__main__":
    sys.exit(main())
