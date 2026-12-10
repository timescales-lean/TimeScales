"""Temporary diagnostic: why does zenodo.org refuse the deposit token? Publishes nothing."""
import json, os, re, urllib.request, urllib.error

API = "https://zenodo.org/api"
UA = "AFTS-DOI-Bot/1.0 (+https://timescales.org)"
tok = os.environ.get("ZENODO_TOKEN", "").strip()
print(f"token length={len(tok)} charset_ok={bool(re.fullmatch(r'[A-Za-z0-9]+', tok))}")

def call(label, method, url, token=None, data=None, query_token=False):
    h = {"User-Agent": UA, "Accept": "application/json"}
    if token and not query_token:
        h["Authorization"] = f"Bearer {token}"
    if token and query_token:
        url += ("&" if "?" in url else "?") + "access_token=" + token
    if data is not None:
        h["Content-Type"] = "application/json"
        data = json.dumps(data).encode()
    req = urllib.request.Request(url, data=data, method=method, headers=h)
    try:
        with urllib.request.urlopen(req, timeout=60) as r:
            body = r.read().decode("utf-8", "replace")
            code = r.status
    except urllib.error.HTTPError as e:
        code, body = e.code, e.read().decode("utf-8", "replace")
    body = body.replace(tok, "<TOKEN>") if tok else body
    print(f"{label}: HTTP {code} {body[:300]!r}")
    return code, body

call("real token SANDBOX GET list", "GET", "https://sandbox.zenodo.org/api/deposit/depositions?size=1", tok)
call("no token GET user records", "GET", f"{API}/user/records?size=1")
call("real token GET user communities", "GET", f"{API}/user/communities?size=1", tok)
call("no token GET user communities", "GET", f"{API}/user/communities?size=1")
call("public GET records", "GET", f"{API}/records?size=1")
call("public GET communities", "GET", f"{API}/communities?size=1")
call("sandbox no token GET list", "GET", "https://sandbox.zenodo.org/api/deposit/depositions?size=1")
UA_SAVE = UA
UA = "python-requests/2.32.3"
call("no token GET list (requests UA)", "GET", f"{API}/deposit/depositions?size=1")
call("real token GET list (requests UA)", "GET", f"{API}/deposit/depositions?size=1", tok)
UA = UA_SAVE
call("no token  GET list", "GET", f"{API}/deposit/depositions?size=1")
call("bad token GET list", "GET", f"{API}/deposit/depositions?size=1", "x" * 60)
call("bad token POST", "POST", f"{API}/deposit/depositions", "x" * 60, {})
call("real token GET list (bearer)", "GET", f"{API}/deposit/depositions?size=1", tok)
call("real token GET list (query)", "GET", f"{API}/deposit/depositions?size=1", tok, query_token=True)
call("real token GET records (user)", "GET", f"{API}/user/records?size=1", tok)
c, b = call("real token POST (query)", "POST", f"{API}/deposit/depositions", tok, {}, query_token=True)
if c in (200, 201):
    rid = json.loads(b)["id"]
    call("cleanup DELETE draft", "DELETE", f"{API}/deposit/depositions/{rid}", tok)
