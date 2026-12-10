import urllib.request, urllib.error
for url in ["https://timescales.org/docs/", "https://timescales.org/", "https://timescales.org/archive.html"]:
    try:
        r = urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"}), timeout=30)
        body = r.read().decode("utf-8", "replace")
        print("CHECK", url, r.status, len(body), "DOI" if "10.5281/zenodo.25072307" in body else "")
    except urllib.error.HTTPError as e:
        print("CHECK", url, "HTTP", e.code)
