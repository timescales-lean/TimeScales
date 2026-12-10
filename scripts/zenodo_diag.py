"""Temporary diagnostic: is timescales.org serving? Publishes nothing."""
import urllib.request, urllib.error, socket
for host in ["timescales.org", "www.timescales.org", "timescales-lean.github.io"]:
    try:
        print(host, "DNS", sorted({a[4][0] for a in socket.getaddrinfo(host, 443)}))
    except Exception as e:
        print(host, "DNS FAIL", e)
for url in ["https://timescales.org/", "https://timescales.org/archive.html", "https://timescales.org/blueprint/",
            "https://timescales.org/docs/", "http://timescales.org/", "https://www.timescales.org/",
            "https://timescales-lean.github.io/TimeScales/"]:
    try:
        req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 AFTS-check"})
        with urllib.request.urlopen(req, timeout=30) as r:
            body = r.read()
            print(url, "->", r.status, r.geturl(), len(body), body[:120])
    except urllib.error.HTTPError as e:
        print(url, "-> HTTP", e.code, e.read()[:200])
    except Exception as e:
        print(url, "-> FAIL", repr(e))
