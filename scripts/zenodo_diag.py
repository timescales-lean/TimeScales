import urllib.request
for url in ["https://timescales.org/archive.html", "https://timescales.org/"]:
    body = urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"}), timeout=30).read().decode()
    print(url, "has real DOI:", "10.5281/zenodo.25072307" in body, "| sandbox DOI:", "10.5072/" in body)
