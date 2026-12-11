import urllib.request, urllib.error
def get(url):
    try:
        r = urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"}), timeout=30)
        return r.status, r.read().decode("utf-8", "replace")
    except urllib.error.HTTPError as e:
        return e.code, ""
s, body = get("https://timescales.org/archive.html")
print("CHECK archive", s, "posted:", body.count("Posted on AFTS"), "N002v2:", "10.5281/zenodo.25079934" in body, "N003:", "10.5281/zenodo.25079938" in body, "N003 card:", 'id="AFTS-N-2026-003"' in body)
print("CHECK docs", get("https://timescales.org/docs/")[0])
print("CHECK home", get("https://timescales.org/")[0])
