#!/usr/bin/env python3
"""Mishkah free publisher (replaces Metricool / Claude Duet). Python 3 standard library only.

Runs from GitHub Actions in the public repo mishkahdawah/mishkah-media (.github/workflows/publish.yml, every 10 minutes).
Reads queue/<New York day>.json (queue v2, written by tools/post_queue.py), posts what is due, and keeps a ledger
results/<day>.json keyed by job key. Never posts twice: a "claimed" record is committed AND pushed before any API call that
could publish; a claim left without a result is checked on the platform first and, if unclear, becomes needs_check.

  publish.py --mode dry|test|live [--root <repo checkout>] [--now 2026-12-15T15:00:00Z]

  dry   print the plan, no network writes, no ledger
  test  Facebook: upload an unpublished photo and delete it. Instagram: create a container and read its status (never
        published). Zernio: ask its validation endpoint (no post is created). Nothing is written to the ledger.
  live  post for real

Secrets (environment, never printed): META_PAGE_TOKEN, FB_PAGE_ID, IG_USER_ID, ZERNIO_API_KEY, ZERNIO_TIKTOK_ACCOUNT,
ZERNIO_YOUTUBE_ACCOUNT. Optional: META_GRAPH_VERSION (default v24.0), PUBLISH_GIT=1 (commit + push the ledger itself).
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
META = ("instagram", "facebook")
LATE_HOURS = 12            # a Meta job later than this is expired, never posted
TRIES = 3                  # HTTP tries on 5xx / 429
MAX_ATTEMPTS = 3           # runs that may claim the same job
BACKOFF = 2.0
POLL_INTERVAL = 10
POLL_MAX = 300             # seconds to wait for an Instagram container
ZERNIO_KEY_HOURS = 20      # Zernio keeps an Idempotency-Key 24 h: resend the same key only inside this window
IG_CAPTION_MAX = 2200
TIKTOK_CAPTION_MAX = 2200
YT_TITLE_MAX = 100
YT_DESC_MAX = 5000
IG_CAROUSEL_MAX = 10

SECRET_NAMES = ("META_PAGE_TOKEN", "FB_PAGE_ID", "IG_USER_ID", "ZERNIO_API_KEY", "ZERNIO_TIKTOK_ACCOUNT",
                "ZERNIO_YOUTUBE_ACCOUNT")
_secrets = []


def now():
    return dt.datetime.now(dt.timezone.utc)


def sleep(s):
    time.sleep(s)


def iso(t):
    return t.astimezone(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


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
        if any(e not in ("jpg", "jpeg") for e in exts):
            p.append("Instagram images must be JPEG (.jpg)")
        if t == "photo" and len(exts) != 1:
            p.append("Instagram photo needs exactly one image")
        if t == "carousel" and not 2 <= len(exts) <= IG_CAROUSEL_MAX:
            p.append(f"Instagram carousel needs 2 to {IG_CAROUSEL_MAX} images, got {len(exts)}")
    if pf == "facebook" and t == "photo" and any(e not in ("png", "jpg", "jpeg") for e in exts):
        p.append("Facebook photo must be png/jpg")
    cap = j.get("caption") or ""
    if pf in ("instagram", "facebook", "tiktok") and not cap:
        p.append("caption is empty")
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
        if len(j.get("description") or "") > YT_DESC_MAX:
            p.append(f"YouTube description > {YT_DESC_MAX}")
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
class Ledger:
    """results/<day>.json. save() writes the file then calls persist(message) (git commit + push in the workflow)."""

    def __init__(self, path, day, persist=None):
        self.path, self.day, self.persist = path, day, persist
        self.data = {"v": 1, "day": day, "jobs": {}}
        if os.path.exists(path):
            with open(path, encoding="utf-8") as f:
                self.data = json.load(f)
            self.data.setdefault("jobs", {})

    def get(self, key):
        return self.data["jobs"].get(key)

    def update(self, key, message, **fields):
        rec = self.data["jobs"].setdefault(key, {"attempts": 0, "ids": {}})
        ids = fields.pop("ids", None)
        if ids:
            rec["ids"].update(ids)
        rec.update(fields)
        rec["updated"] = iso(now())
        self.save(message)
        return rec

    def save(self, message):
        os.makedirs(os.path.dirname(self.path), exist_ok=True)
        tmp = self.path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(self.data, f, ensure_ascii=False, indent=1, sort_keys=True)
            f.write("\n")
        os.replace(tmp, self.path)
        if self.persist:
            self.persist(message, self.path)


def git_persist(message, path):
    """Commit and push one file; raises PersistError if it cannot be pushed (then nothing may be posted)."""
    def run(*a):
        return subprocess.run(a, capture_output=True, text=True)
    rel = os.path.relpath(path)
    run("git", "add", "--", rel)
    if run("git", "diff", "--cached", "--quiet").returncode == 0:
        return
    r = run("git", "commit", "-q", "-m", message)
    if r.returncode:
        raise PersistError("git commit failed: " + r.stderr.strip()[:200])
    for i in range(3):
        if run("git", "push", "-q").returncode == 0:
            return
        run("git", "pull", "--rebase", "--autostash", "-q")
    raise PersistError("git push failed 3 times")


# ---------------------------------------------------------------- context
class Ctx:
    def __init__(self, mode, env, root, persist=None, only_day=None):
        self.mode, self.env, self.root = mode, env, root
        self.persist = persist
        self.graph_version = env.get("META_GRAPH_VERSION") or GRAPH_VERSION_DEFAULT
        self.meta_token = env.get("META_PAGE_TOKEN", "")
        self.fb_page = env.get("FB_PAGE_ID", "")
        self.ig_user = env.get("IG_USER_ID", "")
        self.zkey = env.get("ZERNIO_API_KEY", "")
        self.zaccount = {"tiktok": env.get("ZERNIO_TIKTOK_ACCOUNT", ""), "youtube": env.get("ZERNIO_YOUTUBE_ACCOUNT", "")}
        self.meta_stopped = False
        self.bad = []   # (key, state) of jobs that failed / need a look this run
        for n in SECRET_NAMES:
            if env.get(n) and env[n] not in _secrets:
                _secrets.append(env[n])

    def has_secrets(self, platform):
        if platform == "instagram":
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


def ig_find(ctx, job, since):
    want = {"carousel": "CAROUSEL_ALBUM", "photo": "IMAGE", "reel": "VIDEO"}[job["type"]]
    d = graph(ctx, "GET", f"{ctx.ig_user}/media",
              {"fields": "id,caption,permalink,timestamp,media_type,media_product_type", "limit": "25"})
    for m in d.get("data", []):
        if norm(m.get("caption")) != norm(job["caption"]):
            continue
        if m.get("media_type") and m["media_type"] != want:
            continue
        if m.get("timestamp") and parse_time(m["timestamp"]) < since - dt.timedelta(minutes=2):
            continue
        return m["id"], m.get("permalink")
    return None


def fb_find(ctx, job, since):
    caption = norm(job["caption"])
    for path, text_field in ((f"{ctx.fb_page}/posts", "message"), (f"{ctx.fb_page}/videos", "description"),
                             (f"{ctx.fb_page}/video_reels", "description")):
        try:
            d = graph(ctx, "GET", path, {"fields": f"id,{text_field},created_time,permalink_url", "limit": "15"})
        except ApiError:
            continue
        for m in d.get("data", []):
            if norm(m.get(text_field)) == caption and (
                    not m.get("created_time") or parse_time(m["created_time"]) >= since - dt.timedelta(minutes=2)):
                u = m.get("permalink_url")
                if u and u.startswith("/"):
                    u = "https://www.facebook.com" + u
                return m["id"], u
    return None


def meta_find(ctx, job, since):
    return (ig_find if job["platform"] == "instagram" else fb_find)(ctx, job, since)


def ig_publish(ctx, job, led, rec):
    key, t = job["key"], job["type"]
    cap = job["caption"]
    cid = rec.get("ids", {}).get("container_id")
    method = rec.get("ids", {}).get("method")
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
        led.update(key, f"publisher: {key} creating Instagram container", stage="creating")
        method = "url"
        if t == "photo":
            cid = ig_container(ctx, {"image_url": job["media"][0], "caption": cap})
        elif t == "carousel":
            kids = [ig_container(ctx, {"image_url": u, "is_carousel_item": "true"}) for u in job["media"]]
            for k in kids:
                ig_wait(ctx, k)
            cid = ig_container(ctx, {"media_type": "CAROUSEL", "children": ",".join(kids), "caption": cap})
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


def fb_publish(ctx, job, led, rec):
    key, t, page = job["key"], job["type"], ctx.fb_page
    cap = job["caption"]
    photos = rec.get("ids", {}).get("photo_ids") if rec.get("stage") == "processing" else None
    led.update(key, f"publisher: {key} creating Facebook upload", stage="creating")
    if t == "photo":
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
        try:
            s = graph(ctx, "POST", f"{page}/video_reels", {"upload_phase": "start"})
        except ApiError as e:
            if e.retryable:
                raise
            s = None
            log(f"  video_reels refused ({e.code}); using /videos")
        if s:
            vid, up = s["video_id"], s["upload_url"]
            request_json("meta", "POST", up, {"Authorization": "OAuth " + ctx.meta_token, "file_url": job["media"][0]})
            led.update(key, f"publisher: {key} publishing Facebook reel", stage="publishing", ids={"video_id": vid})
            graph(ctx, "POST", f"{page}/video_reels", {"video_id": vid, "upload_phase": "finish",
                                                       "video_state": "PUBLISHED", "description": cap}, retry_5xx=False)
            return {"video_id": vid}, f"https://www.facebook.com/reel/{vid}"
    led.update(key, f"publisher: {key} publishing Facebook video", stage="publishing")
    v = graph(ctx, "POST", f"{page}/videos", {"file_url": job["media"][0], "description": cap,
                                              "title": (job.get("title") or "")[:100] or None}, retry_5xx=False)["id"]
    return {"video_id": v}, f"https://www.facebook.com/{v}"


# ---------------------------------------------------------------- Zernio (TikTok, YouTube)
def zernio_body(ctx, job):
    p = job["platform"]
    if p == "tiktok":
        opts = {"privacyLevel": "PUBLIC_TO_EVERYONE", "allowComment": True, "allowDuet": False, "allowStitch": False,
                "contentPreviewConfirmed": True, "expressConsentGiven": True, "videoMadeWithAi": False,
                "commercialContentType": "none"}
        content = job["caption"]
    else:
        # TODO(verify): the v2 field names for YouTube were read from the v1 page (platformSpecificData); v2 says platformOptions.
        # Check with: publish.py --mode test (calls POST /v2/posts/validations) before the first live run.
        opts = {"title": job["title"], "visibility": "public", "madeForKids": False, "containsSyntheticMedia": False,
                "categoryId": "27"}
        content = job.get("description") or ""
    body = {"content": content,
            "mediaItems": [{"type": "video", "url": u} for u in job["media"]],
            "platforms": [{"platform": p, "accountId": ctx.zaccount[p], "platformOptions": opts}],
            "timezone": "America/New_York"}
    body["scheduledFor"] = job["due"]
    return body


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
    if parse_time(job["due"]) + dt.timedelta(minutes=2) > now():
        return
    _, _, d = zernio_call(ctx, "GET", f"/posts/{pid}")
    post = d.get("post", d) if isinstance(d, dict) else {}
    leg = zernio_leg(post, job["platform"])
    st = leg.get("status")
    if st == "published":
        led.update(job["key"], f"publisher: {job['key']} published", state="published", url=leg.get("platformPostUrl"),
                   published_at=leg.get("publishedAt") or iso(now()), ids={"platform_post_id": leg.get("platformPostId")},
                   error=None)
        log(f"  {job['key']}: published {leg.get('platformPostUrl')}")
    elif st in ("failed", "cancelled"):
        err = leg.get("error") or {}
        msg = err.get("message") if isinstance(err, dict) else str(err)
        led.update(job["key"], f"publisher: {job['key']} failed on Zernio", state="failed", retryable=False,
                   error=f"zernio {st}: {str(msg)[:250]}")
        ctx.bad.append((job["key"], "failed"))
        log(f"  {job['key']}: FAILED {msg}")


# ---------------------------------------------------------------- one job
def due_state(job, t):
    due = parse_time(job["due"])
    if t - due > dt.timedelta(hours=LATE_HOURS):
        return "expired"
    if job["platform"] in META and due > t:
        return "wait"
    return "go"


def run_job(ctx, job, led):
    key, pf = job["key"], job["platform"]
    rec = led.get(key)
    st = rec["state"] if rec else None
    t = now()
    if st in ("published", "needs_check", "expired"):
        return
    if st == "failed" and not (rec.get("retryable") and rec.get("attempts", 0) < MAX_ATTEMPTS):
        return
    if st == "scheduled":
        if pf not in META and ctx.has_secrets(pf):
            try:
                zernio_refresh(ctx, job, led, rec)
            except (ApiError, PersistError) as e:
                log(f"  {key}: could not refresh from Zernio: {e}")
        return
    d = due_state(job, t)
    if d == "expired":
        if ctx.mode == "live":
            led.update(key, f"publisher: {key} expired", state="expired",
                       error=f"more than {LATE_HOURS} h late; not posted")
        log(f"  {key}: EXPIRED (due {job['due']}), not posted")
        return
    if d == "wait":
        log(f"  {key}: waits until {job['due']}")
        return
    if not ctx.has_secrets(pf):
        log(f"  {key}: skipped, secrets for {pf} are not set")
        return
    if pf in META and ctx.meta_stopped:
        log(f"  {key}: skipped, Meta token is invalid this run")
        return
    if ctx.mode == "live" and pf in META and rec and rec.get("error_code") == 190:
        try:  # token was invalid last run: look once, quietly, before claiming again
            graph(ctx, "GET", ctx.fb_page, {"fields": "id"})
        except MetaAuthError:
            ctx.meta_stopped = True
            log(f"  {key}: Meta token still invalid (190), left as it is")
            return
        except ApiError:
            pass
    if ctx.mode == "dry":
        log(f"  {key}: WOULD post ({pf} {job['type']}, {len(job['media'])} file(s))"
            + (f" [{rec['state']} before]" if rec else ""))
        return
    if ctx.mode != "live":
        return

    attempts = (rec or {}).get("attempts", 0)
    if rec and (st == "claimed" or (pf in META and rec.get("stage") == "publishing")):
        # a claim with no result, or a failure after a publish call was sent: look on the platform before anything else
        since = parse_time(rec.get("claimed_at") or iso(t))
        if pf in META:
            found = meta_find(ctx, job, since)
            if found:
                led.update(key, f"publisher: {key} found on {pf} after an interrupted run", state="published",
                           ids={"media_id": found[0]}, url=found[1], published_at=iso(t), error=None,
                           note="recovered: it was already live")
                log(f"  {key}: already live ({found[0]}), recorded")
                return
            if rec.get("stage") == "publishing":
                led.update(key, f"publisher: {key} needs a check", state="needs_check",
                           error="a publish call was sent and the post is not visible yet: look at the account, never re-post blindly")
                ctx.bad.append((key, "needs_check"))
                log(f"  {key}: NEEDS CHECK")
                return
        elif st == "claimed":
            claimed = parse_time(rec.get("claimed_at") or iso(t))
            if t - claimed > dt.timedelta(hours=ZERNIO_KEY_HOURS):
                led.update(key, f"publisher: {key} needs a check", state="needs_check",
                           error="Zernio idempotency window passed with no answer: look in Zernio")
                ctx.bad.append((key, "needs_check"))
                return
    if attempts >= MAX_ATTEMPTS:
        led.update(key, f"publisher: {key} gave up", state="failed", retryable=False,
                   error=(rec or {}).get("error") or "too many attempts")
        ctx.bad.append((key, "failed"))
        return

    led.update(key, f"publisher: claim {key}", state="claimed", attempts=attempts + 1,
               claimed_at=(rec or {}).get("claimed_at") if st == "claimed" else iso(t), stage=(rec or {}).get("stage") or "creating",
               error=None, retryable=None, error_code=None)
    rec = led.get(key)
    log(f"  {key}: posting (attempt {rec['attempts']})")
    try:
        if pf == "instagram":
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
        back = "processing" if (cur.get("ids") or {}).get("container_id") or (cur.get("ids") or {}).get("photo_ids") else "creating"
        led.update(key, f"publisher: {key} Meta token invalid", state="failed", retryable=True, error=str(e), stage=back,
                   attempts=max(0, led.get(key)["attempts"] - 1), error_code=190)
        ctx.bad.append((key, "failed"))
        log(f"  {key}: Meta error 190, stopping all Meta jobs this run")
    except ApiError as e:
        if e.ambiguous and pf in META and led.get(key).get("stage") == "publishing":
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
            ctx.bad.append((key, "needs_check"))
            log(f"  {key}: NEEDS CHECK ({e})")
            return
        if pf not in META and e.ambiguous:
            led.update(key, f"publisher: {key} Zernio unclear", state="failed", retryable=True, error=str(e)[:250])
        elif e.status == 409 and e.code == "duplicate_content":
            led.update(key, f"publisher: {key} needs a check", state="needs_check",
                       error="Zernio says this content was already sent in the last 24 h: look in Zernio")
            ctx.bad.append((key, "needs_check"))
            return
        else:
            led.update(key, f"publisher: {key} failed", state="failed", retryable=bool(e.retryable), error=str(e)[:250])
        ctx.bad.append((key, "failed"))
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
            elif pf == "instagram":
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
            ctx.bad.append((job["key"], "test failed"))


# ---------------------------------------------------------------- main
def days_to_run(root, t):
    today = t.astimezone(NY).date()
    out = []
    qdir = os.path.join(root, "queue")
    for f in sorted(os.listdir(qdir)) if os.path.isdir(qdir) else []:
        m = re.match(r"^(\d{4}-\d\d-\d\d)\.json$", f)
        if m and dt.date.fromisoformat(m.group(1)) >= today - dt.timedelta(days=1):
            out.append(m.group(1))
    return out


def run(ctx):
    t = now()
    all_jobs = []
    for day in days_to_run(ctx.root, t):
        with open(os.path.join(ctx.root, "queue", f"{day}.json"), encoding="utf-8") as f:
            q = json.load(f)
        if q.get("v") != 2:
            log(f"{day}: old posting list (not v2), skipped")
            continue
        probs = validate_queue(q, day)
        if probs:
            log(f"{day}: INVALID queue, nothing posted from it:")
            for p in probs:
                log("   ", p)
            ctx.bad.append((day, "invalid queue"))
            continue
        persist = ctx.persist if ctx.mode == "live" else None
        led = Ledger(os.path.join(ctx.root, "results", f"{day}.json"), day, persist)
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
            ctx.bad.append((job["key"], "persist"))
            return
        except Exception as e:  # leave the claim; the next run checks the platform
            log(f"  {job['key']}: unexpected {type(e).__name__}: {e}")
            ctx.bad.append((job["key"], "error"))


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["dry", "test", "live"], default="dry")
    ap.add_argument("--root", default=".")
    ap.add_argument("--now", help="override the clock (ISO, for dry runs)")
    a = ap.parse_args(argv)
    if a.now:
        fixed = parse_time(a.now)
        globals()["now"] = lambda: fixed
    persist = git_persist if os.environ.get("PUBLISH_GIT") == "1" else None
    ctx = Ctx(a.mode, os.environ, os.path.abspath(a.root), persist)
    log(f"publisher mode={a.mode} at {iso(now())}")
    run(ctx)
    if ctx.bad:
        log("ATTENTION:", ", ".join(f"{k} ({s})" for k, s in ctx.bad))
    return 1 if ctx.bad else 0


if __name__ == "__main__":
    sys.exit(main())
