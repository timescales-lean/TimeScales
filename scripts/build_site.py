#!/usr/bin/env python3
"""Static site generator for the Archive of Formalized Time Scales (AFTS) portal.

Reads `papers.yml`, `notes.yml`, `data/community_projects.json`, and `examples/live/*.lean`,
and renders a clean, accessible, zero-framework static site into `_site/`, with dedicated
Tier 1 / Tier 2 / Tier 3 pages, client-side search and pagination, interactive playgrounds,
and agent-ready onboarding guides.
"""

from __future__ import annotations

import argparse
import datetime as dt
import html
import json
import pathlib
import re
import shutil
import urllib.parse
from typing import Any

import yaml

ORG = "timescales-lean"
REPO = "TimeScales"
SITE_BASE_URL = "https://timescales.org"
WAYBACK_URL = "https://web.archive.org/web/*/timescales.org"
GITHUB_REPO_URL = f"https://github.com/{ORG}/{REPO}"
RAW_BASE_URL = f"https://raw.githubusercontent.com/{ORG}/{REPO}/main"
ISSUE_SUBMIT_URL = f"{GITHUB_REPO_URL}/issues/new?template=submit-paper.yml"
NOTE_SUBMIT_URL = f"{GITHUB_REPO_URL}/issues/new?template=submit-note.yml"
NOTE_KIND_LABELS = {
    "gap": "Gap",
    "correction": "Correction",
    "extension": "Extension",
}

PRIMARY_NAV_ITEMS = [
    ("index.html", "Overview"),
    ("tier1.html", "Tier 1: Core"),
    ("tier2.html", "Tier 2: Papers"),
    ("tier3.html", "Tier 3: Notes"),
    ("archive.html", "Archive"),
    ("playground.html", "Playground"),
    ("contribute.html", "Contribute"),
    ("policies.html", "Policies"),
]

EXTERNAL_NAV_ITEMS = [
    ("blueprint/", "Blueprint ↗"),
    ("docs/", "Docs ↗"),
]

CHAPTER_FILTERS = [
    ("all", "All Chapters"),
    ("ch01_calculus", "Ch. 1 · Calculus"),
    ("ch02_first_order", "Ch. 2 · First-Order"),
    ("ch03_second_order", "Ch. 3 · Second-Order"),
    ("ch04_self_adjoint", "Ch. 4 · Self-Adjoint"),
    ("ch05_linear_systems", "Ch. 5 · Systems"),
    ("ch06_inequalities", "Ch. 6 · Inequalities"),
    ("ch07_symplectic", "Ch. 7 · Symplectic"),
    ("ch08_extensions", "Ch. 8 · Extensions"),
    ("advances_ch3_nabla", "Nabla"),
]

BP_MODULES = [
    (
        "TimeScales/Basic.lean",
        "§1.1",
        "TimeScale, jump operators σ / ρ, graininess μ, dense/scattered classification, 𝕋^κ, countability of scattered points",
        "ch01_calculus",
    ),
    (
        "TimeScales/Induction.lean",
        "§1.1 (Thm. 1.7)",
        "Time Scale Induction Principle (filter, ε–δ, interval [a, b], backward variants)",
        "ch01_calculus",
    ),
    (
        "TimeScales/DeltaDeriv.lean",
        "§1.2 (Thms. 1.16, 1.20)",
        "HasDeltaDerivAt in arbitrary real normed spaces, σ-shift identity, product & quotient rules, Mean Value Inequality, Constant Function Theorem",
        "ch01_calculus",
    ),
    (
        "TimeScales/Examples.lean",
        "§1.3",
        r"Concrete time scales ℝ, [a, b], ℤ, hℤ (h > 0), $q^{\mathbb{N}_0}$, and $q^{\mathbb{Z}} \cup \{0\}$ (q > 1) recovering classical, difference, and Jackson q-derivatives",
        "ch01_calculus",
    ),
    (
        "TimeScales/RdContinuous.lean",
        "§1.4 (Thms. 1.60, 1.65)",
        r"Regulated & rd-continuous functions $C_{\mathrm{rd}}$, rd-continuity of σ and μ, algebraic closure, compactness bounds, Borel measurability",
        "ch01_calculus",
    ),
    (
        "TimeScales/DeltaIntegral.lean",
        "§1.4 (Thms. 1.74–1.77)",
        r"Lebesgue Δ-measure $\mu_\Delta$, $\mu_\Delta([a, b)) = b - a$, signed Δ-integral, FTC Parts I & II, integration by parts, specializations to ℝ and ℤ",
        "ch01_calculus",
    ),
    (
        "TimeScales/PreDifferentiable.lean",
        "§1.4 (Def. 1.62, Thms. 1.67, 1.70, Cor. 1.68, Def. 1.71), Thm. 8.13",
        "Pre-differentiable functions, mean value theorem with a countable exceptional set, discontinuities and integrability of regulated functions, pre-antiderivatives, Cauchy integral, unique pre-antiderivative with an initial value",
        "ch01_calculus",
    ),
    (
        "TimeScales/ChainRule.lean",
        "§1.5 (Thms. 1.87, 1.90, 1.93, 1.97–1.98; Ex. 1.92)",
        "Mean-value and Pötzsche chain rules, jump commutation, change of time scale, inverse derivative, and Δ-integral substitution",
        "ch01_calculus",
    ),
    (
        "TimeScales/Taylor.lean",
        "§1.2, §1.6 (Def. 1.27, Thm. 1.32, Lemmas 1.108–1.110, Thms. 1.111–1.113)",
        r"Inductive truncated domains $\mathbb{T}^{\kappa^n}$, higher-order Δ-derivatives, n-th order Leibniz formula, generalized Taylor polynomials $g_k / h_k$, duality, and general-order Taylor formulas",
        "ch01_calculus",
    ),
    (
        "TimeScales/Leibniz.lean",
        "§1.7 (Thm. 1.117, Ex. 1.118)",
        "Leibniz rule for parameter-dependent delta integrals, with the printed hypotheses and a weaker form",
        "ch01_calculus",
    ),
    (
        "TimeScales/Limits.lean",
        "§1.7 (Thms. 1.115, 1.119–1.120)",
        "Intermediate Value Theorem and neighborhood-local L'Hôpital rules (including EReal liminf/limsup sandwich)",
        "ch01_calculus",
    ),
    (
        "TimeScales/HilgerPlane.lean",
        "§2.1",
        "Hilger complex plane, real and alternating axes, imaginary circle, Hilger real and imaginary parts, pointwise circle operations, generalized square, inverse cylinder transformation",
        "ch02_first_order",
    ),
    (
        "TimeScales/Regressive.lean",
        "§2.2 (Thms. 2.26, 2.46)",
        "Regressive functions ℛ, circle operations ⊕ / ⊖, bundled AddCommGroup (Regressive T 𝕂), positively regressive subgroup ℛ⁺",
        "ch02_first_order",
    ),
    (
        "TimeScales/Exponential.lean",
        "§2.2–2.3 (Thms. 2.33, 2.36, 2.48)",
        r"Hilger cylinder transformation $\xi_h$, generalized exponential $e_p(t, t_0)$, IVP existence/uniqueness, algebraic identities, positivity on ℛ⁺, examples of exponential functions",
        "ch02_first_order",
    ),
    (
        "TimeScales/LinearEquations.lean",
        "§2.4, §6.1 (Thms. 2.74, 2.77, 6.4)",
        "Variation of constants for y^Δ = py + f and adjoint y^Δ = −py^σ + f (complex & real), Gronwall's inequality on time scales",
        "ch02_first_order",
    ),
    (
        "TimeScales/TaylorMonomials.lean",
        "§1.6",
        "Taylor monomials, bounds and continuity",
        "ch03_second_order",
    ),
    (
        "TimeScales/SecondOrder/",
        "§3.1–3.9",
        "Wronskians and Abel's theorem, uniqueness for initial value problems (Thm. 3.4; existence not formalized), hyperbolic and trigonometric functions, reduction of order, factoring, nonconstant coefficients, Euler–Cauchy equations, variation of parameters, annihilator method",
        "ch03_second_order",
    ),
    (
        "TimeScales/Laplace/",
        "§3.10",
        "Laplace transform and convolution",
        "ch03_second_order",
    ),
    (
        "TimeScales/SelfAdjoint/",
        "§4.1–4.5",
        "Self-adjoint form, Lagrange identity, Cauchy function, Riccati equation, Prüfer transformation, disconjugacy and oscillation, boundary value problems and Green's functions, Sturm–Liouville eigenvalue problems",
        "ch04_self_adjoint",
    ),
    (
        "TimeScales/Systems/",
        "§5.1–5.5",
        "Regressive matrices and the matrix exponential, Liouville's formula, constant coefficients, self-adjoint matrix equations (Riccati, Picone, Jacobi, Sturm comparison, oscillation), asymptotic behavior (Levinson, Hartman–Wintner, dichotomies), higher order equations (Wronskians, Cauchy functions, generalized zeros)",
        "ch05_linear_systems",
    ),
    (
        "TimeScales/Inequalities/",
        "§6.1–6.6",
        "Gronwall, comparison, Bernoulli and Bihari inequalities; Hölder, Cauchy–Schwarz, Minkowski, Jensen, Opial and Wirtinger inequalities; Lyapunov inequalities (scalar and Thms. 6.45 and 6.48 for linear Hamiltonian systems); upper and lower solutions and uniqueness (§6.6). Not formalized: Thm. 6.47 and the Schauder-based existence results of §6.6",
        "ch06_inequalities",
    ),
    (
        "TimeScales/Symplectic/",
        "§7.1–7.3",
        "Symplectic and Hamiltonian matrices and systems, Wronskian identity, conjoined bases, Riccati equations, Moore–Penrose inverse, focal points and disconjugacy, the quadratic functional, transformations, reduction of order and trigonometric systems. Reid's roundabout Thm. 7.43 (stated without proof in the book) is formalized separately in John-M-Davis-Baylor/lean-reid-roundabout (Tier 3 note AFTS-N-2026-001)",
        "ch07_symplectic",
    ),
    (
        "TimeScales/Extensions/",
        "§8.1–8.4",
        "Measure chains and their derivative (every time scale is a measure chain; Pospíšil's lexicographic chain), pre-differentiability, the mean value theorem and Thm. 8.12 on measure chains, local existence and uniqueness by Picard iteration, maximal solutions and global existence under linear growth, alpha derivatives, nabla derivative and integral via the dual time scale, mixed Leibniz rules, Cauchy functions and variation of constants",
        "ch08_extensions",
    ),
    (
        "TimeScales/Nabla/",
        "Advances (2003) Ch. 3, §§2–11",
        r"Nabla calculus by duality with $-\mathbb{T}$: ∇-derivative, ld-continuity, ∇-integral, ν-regressive group, nabla exponential, first and second order linear equations, Abel, hyperbolic/trigonometric functions, reduction of order, Riccati, ν-regressive matrices, nabla matrix exponential, Liouville, generalized polynomials",
        "advances_ch3_nabla",
    ),
]

SANDBOX_SPECS = [
    (
        "01_JumpOperators.lean",
        "01 · Jump Operators & Graininess",
        r"Defines TimeScale, σ(t), and μ(t) = σ(t) − t on ℝ, hℤ, and $q^{\mathbb{N}_0}$, ending with a guided `sorry` exercise you can complete right in the browser.",
        "Includes 1 guided exercise",
    ),
    (
        "02_DeltaDerivative.lean",
        "02 · Delta Derivative & Product Rule",
        "Step-by-step zero-sorry proof of the σ-shift identity f(σ(t)) = f(t) + μ(t)f^Δ(t), continuity, the asymmetric product rule, and (t²)^Δ = t + σ(t).",
        "0 sorrys · Complete proof",
    ),
    (
        "03_GeneralizedExponential.lean",
        "03 · Regressivity & Generalized Exponential",
        r"Develops the Hilger regressive group (ℛ, ⊕), proves 1 + μ(p ⊕ q) = (1 + μp)(1 + μq), and verifies IVP, semigroup, product, and positivity laws of $e_p$ on hℤ.",
        "0 sorrys · Complete proof",
    ),
]


def esc(value: Any) -> str:
    return html.escape(str(value), quote=True)


def render_copyable_code(code_id: str, code: str, label: str) -> str:
    return f"""
<div class="code-block-wrap">
  <span class="copy-wrap">
    <button type="button" class="copy-button" command="--copy" commandfor="{esc(code_id)}" aria-label="Copy {esc(label)}">Copy</button>
    <span class="copy-tip" role="status"></span>
  </span>
  <pre tabindex="0"><code id="{esc(code_id)}">{esc(code.rstrip())}</code></pre>
</div>"""


def parse_posted_iso(entry: dict[str, Any]) -> str:
    raw = entry.get("posted")
    if not raw:
        return ""
    if isinstance(raw, dt.date):
        return raw.isoformat()
    try:
        return dt.date.fromisoformat(str(raw)).isoformat()
    except ValueError:
        return ""


def format_posted_short(entry: dict[str, Any]) -> str:
    iso = parse_posted_iso(entry)
    if not iso:
        return ""
    d = dt.date.fromisoformat(iso)
    return f"Posted {d.strftime('%b')} {d.day}, {d.year}"


def render_layout(
    *,
    title: str,
    description: str,
    current_page: str,
    body_html: str,
    extra_scripts: str = "",
) -> str:
    nav_links = []
    for href, label in PRIMARY_NAV_ITEMS:
        curr = ' aria-current="page"' if href == current_page else ""
        nav_links.append(f'<li><a href="{esc(href)}"{curr}>{esc(label)}</a></li>')
    nav_links.append('<li class="nav-sep" aria-hidden="true"></li>')
    for href, label in EXTERNAL_NAV_ITEMS:
        nav_links.append(f'<li><a href="{esc(href)}">{esc(label)}</a></li>')
    nav_html = "\n            ".join(nav_links)

    canonical_url = (
        f"{SITE_BASE_URL}/"
        if current_page == "index.html"
        else f"{SITE_BASE_URL}/{current_page}"
    )
    full_title = f"{title} — Archive of Formalized Time Scales (AFTS)"

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <meta name="color-scheme" content="light dark">
  <meta name="description" content="{esc(description)}">
  <link rel="canonical" href="{esc(canonical_url)}">
  <meta property="og:type" content="website">
  <meta property="og:title" content="{esc(full_title)}">
  <meta property="og:description" content="{esc(description)}">
  <meta property="og:url" content="{esc(canonical_url)}">
  <title>{esc(full_title)}</title>
  <script>
    try {{
      var t = localStorage.getItem("afts-theme");
      if (t === "light" || t === "dark") document.documentElement.dataset.theme = t;
    }} catch (e) {{}}
  </script>
  <link rel="stylesheet" href="assets/css/style.css">
  <link
    rel="stylesheet"
    href="https://cdn.jsdelivr.net/npm/katex@0.19.1/dist/katex.min.css"
    integrity="sha384-WwGtaC6ywCHxA5cstpj/3+xIZvTez8dq2IcBQaXRkenHZ7FVVq1ZROtURwfbtTlG"
    crossorigin="anonymous"
  >
  <script
    defer
    src="https://cdn.jsdelivr.net/npm/katex@0.19.1/dist/katex.min.js"
    integrity="sha384-a1WQdjRj162i159OYq041X6I4K8NenkrI09LlPmiHg0YOb7CR+wJOraXwK9abpnE"
    crossorigin="anonymous"
  ></script>
  <script
    defer
    src="https://cdn.jsdelivr.net/npm/katex@0.19.1/dist/contrib/auto-render.min.js"
    integrity="sha384-bjyGPfbij8/NDKJhSGZNP/khQVgtHUE5exjm4Ydllo42FwIgYsdLO2lXGmRBf5Mz"
    crossorigin="anonymous"
  ></script>
</head>
<body>
  <a class="skip-link" href="#main-content">Skip to main content</a>
  <header class="site-header">
    <div class="container header-inner">
      <a class="site-logo" href="index.html" aria-label="Archive of Formalized Time Scales — Home">
        <span class="site-logo-badge" aria-hidden="true">𝕋</span>
        <span>AFTS</span>
      </a>
      <div class="header-right">
        <nav class="site-nav" aria-label="Primary">
          <button
            class="menu-button"
            type="button"
            popovertarget="site-menu"
            popovertargetaction="toggle"
            aria-controls="site-menu"
          >
            <span aria-hidden="true">☰</span>
            <span>Menu</span>
          </button>
          <ul id="site-menu" class="site-menu" popover="auto">
            {nav_html}
          </ul>
        </nav>
        <button type="button" class="theme-toggle" data-theme-toggle aria-label="Toggle color theme" title="Toggle color theme">☾</button>
      </div>
    </div>
  </header>

  <main id="main-content" class="container">
{body_html}
  </main>

  <footer class="site-footer">
    <div class="container">
      <div class="footer-inner">
        <div>
          <strong>Archive of Formalized Time Scales (AFTS)</strong> · Lean 4 &amp; Mathlib ·
          <a href="{esc(GITHUB_REPO_URL)}">GitHub ({esc(ORG)}/{esc(REPO)})</a>
        </div>
        <div class="footer-links">
          <a href="tier1.html">Tier 1 Core</a>
          <a href="tier2.html">Tier 2 Papers</a>
          <a href="tier3.html">Tier 3 Notes</a>
          <a href="contribute.html">Contribute</a>
          <a href="policies.html">Policies</a>
        </div>
      </div>
      <div class="footer-stewardship">
        Code: <code>Apache-2.0</code> · Blueprints: <code>CC-BY-4.0</code> ·
        <code>timescales.org</code> was originally established in 2003 and stewarded for over two decades
        by Robert J. Marks II and the Baylor University Time Scales Research Group
        (<a href="{esc(WAYBACK_URL)}" target="_blank" rel="noopener">historical Wayback Machine archive ↗</a>).
      </div>
    </div>
  </footer>
  <script type="module" src="assets/js/ui.js"></script>
  {extra_scripts}
</body>
</html>
"""


def render_tier_nav(current_page: str, num_modules: int, num_papers: int, num_notes: int) -> str:
    items = [
        ("archive.html", "All Archive", str(num_papers + num_notes)),
        ("tier1.html", "Tier 1 · Core Library", f"{num_modules} modules"),
        ("tier2.html", "Tier 2 · Papers", str(num_papers)),
        ("tier3.html", "Tier 3 · Verified Notes", str(num_notes)),
    ]
    pills = []
    for href, label, count in items:
        curr = ' aria-current="page"' if href == current_page else ""
        pills.append(
            f'<a class="tier-pill" href="{esc(href)}"{curr}>'
            f'<span>{esc(label)}</span>'
            f'<span class="pill-count">{esc(count)}</span>'
            f"</a>"
        )
    return f'<nav class="tier-nav" aria-label="Archive tiers">{"".join(pills)}</nav>'


def count_core_lines(root: pathlib.Path) -> tuple[int, int]:
    files = sorted((root / "TimeScales").rglob("*.lean"))
    total = sum(len(f.read_text(encoding="utf-8").splitlines()) for f in files)
    root_file = root / "TimeScales.lean"
    if root_file.exists():
        total += len(root_file.read_text(encoding="utf-8").splitlines())
    return len(files), total


def normalize_arxiv(raw: Any) -> tuple[str, str] | None:
    """Return `(arXiv_id, https://arxiv.org/abs/...)` if `raw` is non-empty, else None."""
    val = str(raw or "").strip()
    if not val:
        return None
    m = re.match(r"^https?://arxiv\.org/abs/(.+?)/?$", val, re.IGNORECASE)
    if m:
        aid = m.group(1).strip()
    elif val.lower().startswith("arxiv:"):
        aid = val[6:].strip()
    else:
        aid = val
    if not aid:
        return None
    return aid, f"https://arxiv.org/abs/{aid}"


def note_bibtex(n: dict[str, Any]) -> str:
    authors = " and ".join(
        a if "," in a else f"{a.split()[-1]}, {' '.join(a.split()[:-1])}" for a in n.get("authors", [])
    )
    key = str(n["id"]).lower()
    lines = [
        f"@misc{{{key},",
        f"  author       = {{{authors}}},",
        f"  title        = {{{n['title']}}},",
        f"  year         = {{{n.get('year', '')}}},",
        f"  howpublished = {{Archive of Formalized Time Scales, {n['id']}}},",
    ]
    doi = str(n.get("doi") or "").strip()
    arxiv_info = normalize_arxiv(n.get("arxiv"))
    if doi and doi.lower() != "pending":
        lines.append(f"  doi          = {{{doi}}},")
        lines.append(f"  url          = {{https://doi.org/{doi}}},")
    if arxiv_info:
        aid, aurl = arxiv_info
        lines.append(f"  eprint       = {{{aid}}},")
        lines.append("  archivePrefix = {arXiv},")
        if not (doi and doi.lower() != "pending"):
            lines.append(f"  url          = {{{aurl}}},")
    lines.append(f"  note         = {{Lean 4 formalization: {n['repo_url']}}}")
    lines.append("}")
    return "\n".join(lines)


def render_paper_entry(
    p: dict[str, Any],
    order_idx: int,
    code_prefix: str,
    *,
    show_tier_badge: bool = False,
) -> str:
    pid = str(p["id"])
    authors = ", ".join(p.get("authors", []))
    venue = str(p.get("venue", ""))
    year = str(p.get("year", ""))
    posted_iso = parse_posted_iso(p)
    posted_short = format_posted_short(p)
    commit_raw = str(p.get("commit", ""))
    commit_short = commit_raw[:10] if len(commit_raw) > 12 else commit_raw
    bib = str(p.get("bibtex", "")).strip()
    docs_btn = (
        f'<a class="btn btn-sm" href="{esc(p["docs_url"])}">API Docs ↗</a>'
        if p.get("docs_url")
        else ""
    )
    repo_url = str(p["repo_url"]).rstrip("/")
    corrected_url_btn = (
        f'<a class="btn btn-sm" href="{esc(p["corrected_paper_url"])}">Blue-Text Edition ↗</a>'
        if p.get("corrected_paper_url")
        else ""
    )
    corrected_pdf_btn = (
        f'<a class="btn btn-sm" href="{esc(repo_url)}/blob/{esc(commit_raw)}/{esc(str(p["corrected_pdf_path"]).lstrip("/"))}">Blue-Text PDF ↗</a>'
        if p.get("corrected_pdf_path")
        else ""
    )
    tier_badge = '<span class="badge">Tier 2 · Paper</span>' if show_tier_badge else ""
    posted_meta = f'<span class="meta-sep" aria-hidden="true">·</span><span>{esc(posted_short)}</span>' if posted_short else ""
    doi_raw = str(p.get("doi") or "").strip()
    is_placeholder_doi = doi_raw.lower() in {"", "pending", "tbd", "10.5281/zenodo.pending"}
    if not is_placeholder_doi:
        doi_meta = f'<a class="badge badge-mono" href="https://doi.org/{esc(doi_raw)}">DOI {esc(doi_raw)}</a>'
        doi_drawer = f'<a href="https://doi.org/{esc(doi_raw)}"><code>{esc(doi_raw)}</code></a>'
    elif p.get("zenodo_opt_in") is True or doi_raw.lower() in {"pending", "tbd", "10.5281/zenodo.pending"}:
        doi_meta = '<span class="badge">Zenodo DOI requested</span>'
        doi_drawer = "<code>requested</code>"
    else:
        doi_meta = ""
        doi_drawer = "none"
    arxiv_info = normalize_arxiv(p.get("arxiv"))
    arxiv_meta = (
        f'<a class="badge badge-mono" href="{esc(arxiv_info[1])}">arXiv:{esc(arxiv_info[0])}</a>'
        if arxiv_info
        else ""
    )
    arxiv_btn = (
        f'<a class="btn btn-sm" href="{esc(arxiv_info[1])}">arXiv ↗</a>'
        if arxiv_info
        else ""
    )
    ai_disc = str(p.get("ai_disclosure") or "").strip()
    ai_disc_html = (
        f"<p><strong>AI assistance disclosure:</strong> {esc(ai_disc)}</p>"
        if ai_disc
        else ""
    )
    search_blob = " ".join(
        [
            pid,
            str(p.get("title", "")),
            authors,
            venue,
            year,
            doi_raw,
            arxiv_info[0] if arxiv_info else "",
            str(p.get("summary", "")),
            str(p.get("notes", "")),
            "tier 2 paper",
        ]
    ).lower()

    bib_drawer = ""
    if bib:
        bib_drawer = f"""
    <details class="entry-drawer">
      <summary>Cite (BibTeX)</summary>
      <div class="drawer-body">
        {render_copyable_code(f"{code_prefix}-bib-{order_idx}", bib, f"BibTeX for {pid}")}
      </div>
    </details>"""

    return f"""
<article
  class="catalog-entry"
  id="{esc(pid)}"
  data-catalog-item
  data-id="{esc(pid)}"
  data-tier="tier2"
  data-kind="paper"
  data-posted="{esc(posted_iso)}"
  data-year="{esc(year)}"
  data-order="{order_idx}"
  data-search="{esc(search_blob)}"
>
  <div class="entry-meta-line">
    {tier_badge}
    <span class="badge badge-brand badge-mono">{esc(pid)}</span>
    <span class="badge badge-ok"><span class="status-dot" aria-hidden="true"></span>{esc(str(p.get('status', 'verified')).title())}</span>
    {posted_meta}
    <span class="meta-sep" aria-hidden="true">·</span>
    <span>Lean {esc(p.get('lean_version', 'v4.36.0'))}</span>
    <span class="meta-sep" aria-hidden="true">·</span>
    <span>TimeScales v{esc(p.get('timescales_version', '0.1.0'))}</span>
    {doi_meta}
    {arxiv_meta}
  </div>
  <h3 class="entry-title">{esc(p['title'])}</h3>
  <p class="entry-authors"><strong>{esc(authors)}</strong>{f' · {esc(venue)}' if venue else ''}</p>
  <p class="entry-abstract">{esc(p.get('summary', ''))}</p>
  <div class="entry-actions">
    <a class="btn btn-primary btn-sm" href="{esc(p['blueprint_url'])}">Interactive Blueprint ↗</a>
    {docs_btn}
    {corrected_url_btn}
    {corrected_pdf_btn}
    {arxiv_btn}
    <a class="btn btn-sm" href="{esc(p['repo_url'])}">Repository ↗</a>
    <a class="btn btn-sm" href="{esc(p['paper_url'])}">Published Paper ↗</a>
  </div>
  <div class="entry-drawers">
    <details class="entry-drawer">
      <summary>Verification &amp; Formalization Notes</summary>
      <div class="drawer-body">
        <p>{esc(p.get('notes', ''))}</p>
        {ai_disc_html}
        <p class="drawer-meta">
          Pinned commit: <code>{esc(commit_short)}</code> · DOI: {doi_drawer} ·
          Code: <code>{esc(p.get('code_license', 'Apache-2.0'))}</code> ·
          Text: <code>{esc(p.get('text_license', 'CC-BY-4.0'))}</code>
        </p>
      </div>
    </details>{bib_drawer}
  </div>
</article>"""


def render_note_entry(
    n: dict[str, Any],
    order_idx: int,
    code_prefix: str,
    *,
    show_tier_badge: bool = False,
) -> str:
    nid = str(n["id"])
    authors = ", ".join(n.get("authors", []))
    year = str(n.get("year", ""))
    kind = str(n.get("kind", "extension"))
    kind_label = NOTE_KIND_LABELS.get(kind, kind.title())
    kind_badge_cls = "badge-warn" if kind == "correction" else "badge-accent"
    bp_ref = str(n.get("bp_reference", ""))
    posted_iso = parse_posted_iso(n)
    posted_short = format_posted_short(n)
    repo_url = str(n["repo_url"]).rstrip("/")
    commit = str(n.get("commit", ""))
    pdf_url = f"{repo_url}/blob/{commit}/{n['pdf_path']}"
    doi = str(n.get("doi") or "").strip()
    has_doi = bool(doi) and doi.lower() != "pending"

    if has_doi:
        doi_meta = f'<a class="badge badge-mono" href="https://doi.org/{esc(doi)}">DOI {esc(doi)}</a>'
        doi_btn = f'<a class="btn btn-primary btn-sm" href="https://doi.org/{esc(doi)}">Read PDF (DOI) ↗</a>'
        pdf_btn = f'<a class="btn btn-sm" href="{esc(pdf_url)}">PDF on GitHub ↗</a>'
    else:
        doi_meta = (
            '<span class="badge">Zenodo DOI requested</span>'
            if (n.get("zenodo_opt_in") is True or doi.lower() == "pending")
            else ""
        )
        doi_btn = ""
        pdf_btn = f'<a class="btn btn-primary btn-sm" href="{esc(pdf_url)}">Read PDF ↗</a>'

    arxiv_info = normalize_arxiv(n.get("arxiv"))
    arxiv_meta = (
        f'<a class="badge badge-mono" href="{esc(arxiv_info[1])}">arXiv:{esc(arxiv_info[0])}</a>'
        if arxiv_info
        else ""
    )
    arxiv_btn = (
        f'<a class="btn btn-sm" href="{esc(arxiv_info[1])}">arXiv ↗</a>'
        if arxiv_info
        else ""
    )
    ai_disc = str(n.get("ai_disclosure") or "").strip()
    ai_disc_html = (
        f"<p><strong>AI assistance disclosure:</strong> {esc(ai_disc)}</p>"
        if ai_disc
        else ""
    )

    bp_btn = (
        f'<a class="btn btn-sm" href="{esc(n["blueprint_url"])}">Blueprint ↗</a>'
        if n.get("blueprint_url")
        else ""
    )
    tier_badge = '<span class="badge">Tier 3 · Note</span>' if show_tier_badge else ""
    posted_meta = f'<span class="meta-sep" aria-hidden="true">·</span><span>{esc(posted_short)}</span>' if posted_short else ""
    search_blob = " ".join(
        [
            nid,
            str(n.get("title", "")),
            authors,
            kind,
            kind_label,
            bp_ref,
            year,
            doi,
            arxiv_info[0] if arxiv_info else "",
            str(n.get("abstract", "")),
            str(n.get("notes", "")),
            " ".join(str(k) for k in (n.get("keywords") or [])),
            "tier 3 note",
        ]
    ).lower()

    return f"""
<article
  class="catalog-entry"
  id="{esc(nid)}"
  data-catalog-item
  data-id="{esc(nid)}"
  data-tier="tier3"
  data-kind="{esc(kind)}"
  data-posted="{esc(posted_iso)}"
  data-year="{esc(year)}"
  data-order="{order_idx}"
  data-search="{esc(search_blob)}"
>
  <div class="entry-meta-line">
    {tier_badge}
    <span class="badge badge-brand badge-mono">{esc(nid)}</span>
    <span class="badge badge-ok"><span class="status-dot" aria-hidden="true"></span>{esc(str(n.get('status', 'verified')).title())}</span>
    <span class="badge {kind_badge_cls}">{esc(kind_label)}</span>
    <span>B&amp;P {esc(bp_ref)}</span>
    {posted_meta}
    {doi_meta}
    {arxiv_meta}
  </div>
  <h3 class="entry-title">{esc(n['title'])}</h3>
  <p class="entry-authors"><strong>{esc(authors)}</strong> · {esc(year)}</p>
  <p class="entry-abstract">{esc(n.get('abstract', ''))}</p>
  <div class="entry-actions">
    {doi_btn}
    {pdf_btn}
    {arxiv_btn}
    <a class="btn btn-sm" href="{esc(repo_url)}/tree/{esc(commit)}">Lean Repository ↗</a>
    {bp_btn}
  </div>
  <div class="entry-drawers">
    <details class="entry-drawer">
      <summary>Formalization Notes</summary>
      <div class="drawer-body">
        <p>{esc(n.get('notes', ''))}</p>
        {ai_disc_html}
        <p class="drawer-meta">
          Pinned commit: <code>{esc(commit[:10])}</code> ·
          Lean {esc(n.get('lean_version', 'v4.36.0'))} ·
          TimeScales v{esc(n.get('timescales_version', '0.4.0'))} ·
          Code: <code>{esc(n.get('code_license', 'Apache-2.0'))}</code> ·
          Text: <code>{esc(n.get('text_license', 'CC-BY-4.0'))}</code>
        </p>
      </div>
    </details>
    <details class="entry-drawer">
      <summary>Cite (BibTeX)</summary>
      <div class="drawer-body">
        {render_copyable_code(f"{code_prefix}-bib-{order_idx}", note_bibtex(n), f"BibTeX for {nid}")}
      </div>
    </details>
  </div>
</article>"""


def render_pagination_bar() -> str:
    return """
<nav class="pagination-bar" data-catalog-pagination aria-label="Pagination">
  <span class="muted" style="font-size: 0.85rem;" data-catalog-pagination-summary></span>
  <div class="pagination-controls" data-catalog-pagination-controls></div>
</nav>"""


def build_index(
    papers: list[dict[str, Any]],
    notes: list[dict[str, Any]],
    community: list[dict[str, Any]],
    num_modules: int,
    core_lines: int,
) -> str:
    # Build recent additions stream across Tier 2 + Tier 3 sorted by posted date descending
    combined: list[tuple[str, str, dict[str, Any]]] = []
    for p in papers:
        combined.append((parse_posted_iso(p), "tier2", p))
    for n in notes:
        combined.append((parse_posted_iso(n), "tier3", n))
    combined.sort(key=lambda x: (x[0], str(x[2].get("id", ""))), reverse=True)

    recent_rows = []
    for _, tier, item in combined[:4]:
        eid = str(item["id"])
        authors = ", ".join(item.get("authors", []))
        posted_short = format_posted_short(item)
        if tier == "tier2":
            href = f"tier2.html#{eid}"
            tier_tag = '<span class="badge">Tier 2 · Paper</span>'
            subtitle = f"<strong>{esc(authors)}</strong> · {esc(item.get('venue', ''))}"
            blurb = str(item.get("summary", ""))
            primary_link = f'<a class="btn btn-sm" href="{esc(item["blueprint_url"])}">Blueprint ↗</a>'
        else:
            href = f"tier3.html#{eid}"
            kind = str(item.get("kind", "extension"))
            tier_tag = f'<span class="badge">Tier 3 · {esc(NOTE_KIND_LABELS.get(kind, kind.title()))}</span>'
            subtitle = f"<strong>{esc(authors)}</strong> · B&amp;P {esc(item.get('bp_reference', ''))}"
            blurb = str(item.get("abstract", ""))
            doi = str(item.get("doi") or "").strip()
            arxiv_info = normalize_arxiv(item.get("arxiv"))
            if doi and doi.lower() != "pending":
                primary_link = f'<a class="btn btn-sm" href="https://doi.org/{esc(doi)}">PDF (DOI) ↗</a>'
            elif arxiv_info:
                primary_link = f'<a class="btn btn-sm" href="{esc(arxiv_info[1])}">arXiv ↗</a>'
            else:
                primary_link = f'<a class="btn btn-sm" href="{esc(href)}">View Note</a>'

        if len(blurb) > 260:
            blurb = blurb[:257].rsplit(" ", 1)[0] + "…"

        recent_rows.append(
            f"""
<article class="catalog-entry">
  <div class="entry-meta-line">
    {tier_tag}
    <span class="badge badge-brand badge-mono">{esc(eid)}</span>
    <span class="badge badge-ok"><span class="status-dot" aria-hidden="true"></span>Verified</span>
    {f'<span class="meta-sep" aria-hidden="true">·</span><span>{esc(posted_short)}</span>' if posted_short else ''}
  </div>
  <h3 class="entry-title"><a href="{esc(href)}" style="color: inherit; text-decoration: none;">{esc(item['title'])}</a></h3>
  <p class="entry-authors">{subtitle}</p>
  <p class="entry-abstract">{esc(blurb)}</p>
  <div class="entry-actions">
    <a class="btn btn-primary btn-sm" href="{esc(href)}">Full Entry &amp; Notes</a>
    {primary_link}
    <a class="btn btn-sm" href="{esc(item['repo_url'])}">Repository ↗</a>
  </div>
</article>"""
        )

    body = f"""
<header class="page-header">
  <span class="eyebrow">Lean 4 + Mathlib · Machine-Verified Dynamic Equations</span>
  <h1>Archive of Formalized Time Scales</h1>
  <p class="lead">
    A canonical Lean 4 formalization of Bohner &amp; Peterson's <em>Dynamic Equations on Time Scales</em>
    (Chapters 1–8 and Nabla calculus), paired with an open, machine-verified archive of research papers
    and short notes (with optional citable Zenodo DOIs).
  </p>
  <div class="cta-row">
    <a class="btn btn-primary" href="archive.html">Browse Archive</a>
    <a class="btn" href="tier1.html">Explore Tier 1 Core</a>
    <a class="btn" href="playground.html">Try Interactive Playground</a>
    <a class="btn" href="contribute.html">Contribute</a>
  </div>
</header>

<section class="metrics-strip" aria-label="Archive metrics">
  <div class="metric-cell">
    <div class="stat-value">{core_lines:,}</div>
    <div class="stat-label">Verified lines in core <code>TimeScales</code> ({num_modules} modules, 0 <code>sorry</code>s)</div>
  </div>
  <div class="metric-cell">
    <div class="stat-value">{len(papers)}</div>
    <div class="stat-label">Tier 2 formalized research papers (<code>papers.yml</code>)</div>
  </div>
  <div class="metric-cell">
    <div class="stat-value">{len(notes)}</div>
    <div class="stat-label">Tier 3 verified notes (<code>notes.yml</code>)</div>
  </div>
  <div class="metric-cell">
    <div class="stat-value">{len(community)}</div>
    <div class="stat-label">Opt-in community repos tagged <code>timescales-lean</code></div>
  </div>
</section>

<div class="section-head">
  <h2>Three-Tier Architecture</h2>
  <a class="section-link" href="contribute.html">Which tier fits my work? →</a>
</div>
<div class="grid-3">
  <a class="tier-card" href="tier1.html">
    <div>
      <div class="tier-card-top">
        <span class="badge badge-brand">Tier 1</span>
        <span class="badge badge-ok">{num_modules} modules</span>
      </div>
      <h3>Core Foundation (<code>TimeScales</code>)</h3>
      <p>
        Canonical versioned Lake package covering Bohner &amp; Peterson Chapters 1–8 and Nabla calculus,
        with interactive dependency blueprints and searchable API documentation.
      </p>
    </div>
    <div class="tier-card-footer">
      <span>Browse core modules</span>
      <span aria-hidden="true">→</span>
    </div>
  </a>
  <a class="tier-card" href="tier2.html">
    <div>
      <div class="tier-card-top">
        <span class="badge badge-brand">Tier 2</span>
        <span class="badge badge-ok">{len(papers)} verified</span>
      </div>
      <h3>Formalized Research Papers</h3>
      <p>
        Independent, author-owned Lean 4 repositories importing <code>TimeScales</code>, verified by CI
        at a pinned commit with interactive <code>leanblueprint</code> graphs, optional Zenodo archival
        DOIs, and zero embargo.
      </p>
    </div>
    <div class="tier-card-footer">
      <span>Browse formalized papers</span>
      <span aria-hidden="true">→</span>
    </div>
  </a>
  <a class="tier-card" href="tier3.html">
    <div>
      <div class="tier-card-top">
        <span class="badge badge-brand">Tier 3</span>
        <span class="badge badge-ok">{len(notes)} verified</span>
      </div>
      <h3>Verified Notes &amp; Errata</h3>
      <p>
        Short Lean-verified notes filling gaps, correcting hypotheses, or extending Bohner &amp; Peterson,
        each paired with a human-readable PDF and optional maintainer-triggered Zenodo DOI.
      </p>
    </div>
    <div class="tier-card-footer">
      <span>Browse verified notes</span>
      <span aria-hidden="true">→</span>
    </div>
  </a>
</div>

<div class="section-head">
  <h2>Recent Archive Additions</h2>
  <a class="section-link" href="archive.html">View all {len(papers) + len(notes)} submissions →</a>
</div>
<div class="catalog-list">
  {"".join(recent_rows)}
</div>

<div class="section-head">
  <h2>Governance &amp; Verification Principles</h2>
  <a class="section-link" href="policies.html">Read full policies →</a>
</div>
<div class="grid-2">
  <div class="callout callout-warn" style="margin: 0;">
    <h3>Verification Scope &amp; Non-Endorsement</h3>
    <p>
      AFTS certifies solely clean Lean 4 compilation (<code>0 sorry</code>s, standard axioms only) at the
      recorded Git commit. It is <strong>not</strong> peer review or mathematical endorsement; always compare
      each submission's blueprint or formal statements against its prose claims.
    </p>
  </div>
  <div class="callout callout-ok" style="margin: 0;">
    <h3>Zero Copyright Claim &amp; Zero Embargo</h3>
    <p>
      Authors retain 100% copyright over code, blueprints, and manuscripts and face zero restrictions on
      preprinting or publishing in journals before, during, or after archiving in AFTS.
    </p>
  </div>
</div>
"""
    return render_layout(
        title="Overview",
        description="Core Lean 4 library for Bohner & Peterson's Dynamic Equations on Time Scales and the Archive of Formalized Time Scales (AFTS).",
        current_page="index.html",
        body_html=body,
    )


def build_tier1(num_modules: int, core_lines: int, num_papers: int, num_notes: int) -> str:
    lake_snippet = """[[require]]
name = "TimeScales"
git = "https://github.com/timescales-lean/TimeScales.git"
rev = "main"
"""
    chapter_counts: dict[str, int] = {"all": len(BP_MODULES)}
    for _, _, _, ch in BP_MODULES:
        chapter_counts[ch] = chapter_counts.get(ch, 0) + 1

    filter_pills = []
    for key, label in CHAPTER_FILTERS:
        cnt = chapter_counts.get(key, 0)
        if key != "all" and cnt == 0:
            continue
        pressed = "true" if key == "all" else "false"
        filter_pills.append(
            f'<button type="button" class="filter-pill" data-filter-group="chapter" '
            f'data-filter-value="{esc(key)}" aria-pressed="{pressed}">'
            f'{esc(label)} <span class="pill-count">{cnt}</span></button>'
        )

    rows = []
    for idx, (mod, sec, desc, ch) in enumerate(BP_MODULES):
        kind = "tree" if mod.endswith("/") else "blob"
        mod_url = f"{GITHUB_REPO_URL}/{kind}/main/{mod.rstrip('/')}"
        search_blob = f"{mod} {sec} {desc} {ch}".lower()
        rows.append(
            f"""<tr
          data-catalog-item
          data-id="{esc(mod)}"
          data-chapter="{esc(ch)}"
          data-order="{idx}"
          data-search="{esc(search_blob)}"
        >
          <th><a href="{esc(mod_url)}"><code>{esc(mod)}</code></a></th>
          <td data-label="Bohner &amp; Peterson">{esc(sec)}</td>
          <td data-label="Verified Contents">{esc(desc)}</td>
          <td data-label="Status"><span class="badge badge-ok"><span class="status-dot" aria-hidden="true"></span>0 sorrys</span></td>
        </tr>"""
        )

    body = f"""
{render_tier_nav("tier1.html", num_modules, num_papers, num_notes)}

<header class="page-header page-header-compact">
  <span class="eyebrow">Tier 1 · Core Foundation</span>
  <h1>Core <code>TimeScales</code> Library</h1>
  <p class="lead">
    The canonical, versioned Lean 4 / Mathlib formalization of Martin Bohner and Allan Peterson's
    <em>Dynamic Equations on Time Scales</em> (Chapters 1–8) and Nabla calculus
    (<em>Advances in Dynamic Equations on Time Scales</em>, Ch. 3). Compiled with zero <code>sorry</code>s
    and audited against <code>[propext, Classical.choice, Quot.sound]</code>.
  </p>
  <div class="cta-row">
    <a class="btn btn-primary" href="blueprint/">Interactive Blueprint ↗</a>
    <a class="btn" href="docs/">Search API Docs ↗</a>
    <a class="btn" href="{esc(GITHUB_REPO_URL)}">GitHub Repository ↗</a>
    <a class="btn" href="{esc(GITHUB_REPO_URL)}/blob/main/FORMALIZATION_NOTES.md">Formalization Notes ↗</a>
    <a class="btn" href="contribute.html#tier-1">Contribute to Tier 1</a>
  </div>
</header>

<section class="metrics-strip" aria-label="Core library metrics">
  <div class="metric-cell">
    <div class="stat-value">{core_lines:,}</div>
    <div class="stat-label">Verified lines of Lean 4 across core <code>TimeScales</code></div>
  </div>
  <div class="metric-cell">
    <div class="stat-value">{num_modules}</div>
    <div class="stat-label">Lean source files in <code>TimeScales/</code></div>
  </div>
  <div class="metric-cell">
    <div class="stat-value">Ch. 1–8 + ∇</div>
    <div class="stat-label">Bohner &amp; Peterson + Advances Ch. 3 Nabla coverage</div>
  </div>
  <div class="metric-cell">
    <div class="stat-value">0 sorrys</div>
    <div class="stat-label">Standard axioms only · Lean <code>v4.36.0</code></div>
  </div>
</section>

<section class="card card-subtle" style="margin-block-end: 2rem;">
  <h2 style="margin-block-start: 0; font-size: 1.15rem;">Use <code>TimeScales</code> as a Lake Dependency</h2>
  <p class="muted" style="margin-block: 0 0.65rem;">
    Add this block to your project's <code>lakefile.toml</code> (or start from
    <a href="{esc(GITHUB_REPO_URL)}/tree/main/template"><code>template/</code></a> /
    <a href="{esc(GITHUB_REPO_URL)}/tree/main/template-note"><code>template-note/</code></a>),
    then run <code>lake exe cache get &amp;&amp; lake build</code>.
  </p>
  {render_copyable_code("tier1-lake", lake_snippet, "lakefile.toml TimeScales dependency")}
</section>

<h2 id="bp-table-heading" style="margin-block-start: 0;">Bohner &amp; Peterson Module Cross-Reference</h2>
<p class="lead">
  All eight chapters are covered. Remaining documented gaps are the existence half of Theorem 3.4,
  Theorem 6.47 and the Schauder-based existence results of §6.6, and Reid's roundabout Theorem 7.43
  (stated without proof in the book and formalized in Tier 3 note
  <a href="tier3.html#AFTS-N-2026-001">AFTS-N-2026-001</a>). See
  <a href="{esc(GITHUB_REPO_URL)}/blob/main/FORMALIZATION_NOTES.md"><code>FORMALIZATION_NOTES.md</code></a>
  for every erratum, assumption, and omission.
</p>

<section
  data-catalog
  data-item-noun="modules"
  data-item-singular="module"
  data-default-page-size="10"
  data-default-sort="default"
>
  <div class="catalog-toolbar">
    <div class="catalog-toolbar-row">
      <div class="search-wrap">
        <span class="search-icon" aria-hidden="true">⌕</span>
        <input
          type="search"
          class="search-input"
          data-catalog-search
          aria-label="Filter core modules"
          placeholder="Search modules, theorems, sections (e.g., Gronwall, Riccati, §2.2, Nabla)…"
        >
      </div>
      <label class="muted" style="font-size: 0.84rem; display: inline-flex; align-items: center; gap: 0.4rem;">
        <span>Per page</span>
        <select class="toolbar-select" data-catalog-page-size aria-label="Modules per page">
          <option value="10" selected>10</option>
          <option value="25">25</option>
          <option value="all">All</option>
        </select>
      </label>
    </div>
    <div class="filter-pills" role="group" aria-label="Filter by chapter">
      {"".join(filter_pills)}
    </div>
  </div>

  <div class="catalog-status-bar">
    <span data-catalog-status aria-live="polite">Showing {len(BP_MODULES)} modules</span>
    <button type="button" class="btn btn-ghost btn-sm" data-catalog-reset hidden>Clear filters</button>
  </div>

  <div tabindex="0" role="region" aria-labelledby="bp-table-heading" class="table-wrapper">
    <table>
      <thead>
        <tr>
          <th scope="col">Module</th>
          <th scope="col">Bohner &amp; Peterson</th>
          <th scope="col">Verified Contents</th>
          <th scope="col">Status</th>
        </tr>
      </thead>
      <tbody data-catalog-list>
        {"".join(rows)}
      </tbody>
    </table>
  </div>

  <div class="empty-state" data-catalog-empty hidden>
    No core modules match your current search or chapter filter.
  </div>

  {render_pagination_bar()}
</section>
"""
    return render_layout(
        title="Tier 1: Core Library",
        description="Tier 1 canonical Lean 4 formalization of Bohner & Peterson Chapters 1–8 and Nabla calculus.",
        current_page="tier1.html",
        body_html=body,
        extra_scripts='<script type="module" src="assets/js/catalog.js"></script>',
    )


def build_tier2(
    papers: list[dict[str, Any]],
    community_data: dict[str, Any],
    num_modules: int,
    num_notes: int,
) -> str:
    sorted_papers = sorted(
        papers,
        key=lambda p: (parse_posted_iso(p), str(p.get("id", ""))),
        reverse=True,
    )
    cards = [render_paper_entry(p, idx, "t2") for idx, p in enumerate(sorted_papers)]

    projects = community_data.get("projects", [])
    updated = community_data.get("updated_at", "")
    if projects:
        proj_cards = []
        for proj in projects:
            proj_cards.append(
                f"""
<article class="card">
  <div class="badge-row" style="margin-block-end: 0.5rem;">
    <span class="badge">★ {esc(proj.get('stars', 0))}</span>
    <span class="badge">{esc(proj.get('license', 'Unspecified'))}</span>
  </div>
  <h3 style="margin-block-start: 0.1rem;"><a href="{esc(proj['html_url'])}">{esc(proj['full_name'])}</a></h3>
  <p class="muted" style="font-size: 0.92rem;">{esc(proj.get('description', ''))}</p>
  <p class="muted" style="font-size: 0.82rem; margin-block-end: 0;">Last updated: <code>{esc(str(proj.get('updated_at', ''))[:10])}</code></p>
</article>"""
            )
        community_html = f'<div class="grid-2">{"".join(proj_cards)}</div>'
    else:
        community_html = """
<div class="card card-subtle">
  <h3 style="margin-block-start: 0;">No unarchived opt-in projects yet — be the first!</h3>
  <p class="muted" style="margin-block-end: 0.85rem;">
    Our daily GitHub Action automatically discovers public repositories tagged with the GitHub topic
    <code>timescales-lean</code> (excluding entries already archived above). Add the topic to your
    work-in-progress Lean 4 time-scales repository to appear here automatically — no PR required.
  </p>
  <a class="btn btn-sm" href="contribute.html#tier-2">See how to start a Tier 2 project →</a>
</div>"""

    body = f"""
{render_tier_nav("tier2.html", num_modules, len(papers), num_notes)}

<header class="page-header page-header-compact">
  <span class="eyebrow">Tier 2 · Research Paper Formalizations</span>
  <h1>Archived Paper Formalizations</h1>
  <p class="lead">
    Standalone, author-owned Lean 4 repositories importing canonical <code>timescales-lean/TimeScales</code>
    and verified by CI at a pinned Git commit (<code>lake build</code>, 0 <code>sorry</code>s, standard axioms,
    live <code>leanblueprint</code>). AFTS listing is independent of Zenodo archival: authors may link an existing
    DOI or arXiv preprint, list without a DOI, or opt into a maintainer-triggered Zenodo DOI.
    Authors retain 100% copyright with zero publication embargo.
  </p>
  <div class="cta-row">
    <a class="btn btn-primary" href="{esc(ISSUE_SUBMIT_URL)}">Submit a Formalized Paper</a>
    <a class="btn" href="contribute.html#tier-2">Tier 2 Onboarding Guide</a>
    <a class="btn" href="{esc(GITHUB_REPO_URL)}/tree/main/template">Starter Template ↗</a>
  </div>
</header>

<section
  data-catalog
  data-item-noun="papers"
  data-item-singular="paper"
  data-default-page-size="5"
  data-default-sort="posted-desc"
>
  <div class="catalog-toolbar">
    <div class="catalog-toolbar-row">
      <div class="search-wrap">
        <span class="search-icon" aria-hidden="true">⌕</span>
        <input
          type="search"
          class="search-input"
          data-catalog-search
          aria-label="Search Tier 2 formalized papers"
          placeholder="Search by title, author, ID, venue, or formalization notes…"
        >
      </div>
      <select class="toolbar-select" data-catalog-sort aria-label="Sort papers">
        <option value="posted-desc" selected>Sort: Newest posted</option>
        <option value="posted-asc">Sort: Oldest posted</option>
        <option value="year-desc">Sort: Publication year</option>
        <option value="id-asc">Sort: ID (A–Z)</option>
        <option value="id-desc">Sort: ID (Z–A)</option>
      </select>
      <select class="toolbar-select" data-catalog-page-size aria-label="Papers per page">
        <option value="5" selected>5 / page</option>
        <option value="10">10 / page</option>
        <option value="25">25 / page</option>
        <option value="all">All</option>
      </select>
    </div>
  </div>

  <div class="catalog-status-bar">
    <span data-catalog-status aria-live="polite">Showing {len(papers)} papers</span>
    <button type="button" class="btn btn-ghost btn-sm" data-catalog-reset hidden>Clear filters</button>
  </div>

  <div class="catalog-list" data-catalog-list>
    {"".join(cards)}
  </div>

  <div class="empty-state" data-catalog-empty hidden>
    No Tier 2 papers match your search query.
  </div>

  {render_pagination_bar()}
</section>

<h2 id="community">Active Community Projects (Opt-In Feed)</h2>
<p class="lead">
  Refreshed daily from public GitHub repositories carrying the opt-in topic
  <code>timescales-lean</code> (last synced: <code>{esc(updated)}</code>).
  Community projects are listed for discovery and have not necessarily completed the AFTS verification gate.
</p>
{community_html}
"""
    return render_layout(
        title="Tier 2: Formalized Papers",
        description="Browse machine-verified Tier 2 research paper formalizations in the Archive of Formalized Time Scales.",
        current_page="tier2.html",
        body_html=body,
        extra_scripts='<script type="module" src="assets/js/catalog.js"></script>',
    )


def build_tier3(
    notes: list[dict[str, Any]],
    num_modules: int,
    num_papers: int,
) -> str:
    sorted_notes = sorted(
        notes,
        key=lambda n: (parse_posted_iso(n), str(n.get("id", ""))),
        reverse=True,
    )
    cards = [render_note_entry(n, idx, "t3") for idx, n in enumerate(sorted_notes)]

    kind_counts = {"all": len(notes), "correction": 0, "extension": 0, "gap": 0}
    for n in notes:
        k = str(n.get("kind", ""))
        if k in kind_counts:
            kind_counts[k] += 1

    kind_pills = [
        f'<button type="button" class="filter-pill" data-filter-group="kind" data-filter-value="all" aria-pressed="true">'
        f'All Notes <span class="pill-count">{kind_counts["all"]}</span></button>',
        f'<button type="button" class="filter-pill" data-filter-group="kind" data-filter-value="correction" aria-pressed="false">'
        f'Correction <span class="pill-count">{kind_counts["correction"]}</span></button>',
        f'<button type="button" class="filter-pill" data-filter-group="kind" data-filter-value="extension" aria-pressed="false">'
        f'Extension <span class="pill-count">{kind_counts["extension"]}</span></button>',
        f'<button type="button" class="filter-pill" data-filter-group="kind" data-filter-value="gap" aria-pressed="false">'
        f'Gap <span class="pill-count">{kind_counts["gap"]}</span></button>',
    ]

    body = f"""
{render_tier_nav("tier3.html", num_modules, num_papers, len(notes))}

<header class="page-header page-header-compact">
  <span class="eyebrow">Tier 3 · Verified Notes</span>
  <h1>Verified Notes</h1>
  <p class="lead">
    Short, Lean-verified notes that prove a result Bohner &amp; Peterson state without proof, correct a
    hypothesis or counterexample, or record a focused extension. Each note lives in its own repository with
    a human-readable PDF; authors may link an existing DOI or arXiv preprint, list without a DOI, or opt into
    maintainer-triggered Zenodo archival for a permanent DOI.
  </p>
  <div class="cta-row">
    <a class="btn btn-primary" href="{esc(NOTE_SUBMIT_URL)}">Submit a Verified Note</a>
    <a class="btn" href="contribute.html#tier-3">Tier 3 Onboarding Guide</a>
    <a class="btn" href="{esc(GITHUB_REPO_URL)}/tree/main/template-note">Note Template ↗</a>
  </div>
</header>

<section
  data-catalog
  data-item-noun="notes"
  data-item-singular="note"
  data-default-page-size="5"
  data-default-sort="posted-desc"
>
  <div class="catalog-toolbar">
    <div class="catalog-toolbar-row">
      <div class="search-wrap">
        <span class="search-icon" aria-hidden="true">⌕</span>
        <input
          type="search"
          class="search-input"
          data-catalog-search
          aria-label="Search Tier 3 verified notes"
          placeholder="Search by title, author, B&amp;P theorem, DOI, or abstract…"
        >
      </div>
      <select class="toolbar-select" data-catalog-sort aria-label="Sort verified notes">
        <option value="posted-desc" selected>Sort: Newest posted</option>
        <option value="posted-asc">Sort: Oldest posted</option>
        <option value="id-desc">Sort: ID (Z–A)</option>
        <option value="id-asc">Sort: ID (A–Z)</option>
      </select>
      <select class="toolbar-select" data-catalog-page-size aria-label="Notes per page">
        <option value="5" selected>5 / page</option>
        <option value="10">10 / page</option>
        <option value="25">25 / page</option>
        <option value="all">All</option>
      </select>
    </div>
    <div class="filter-pills" role="group" aria-label="Filter by note kind">
      {"".join(kind_pills)}
    </div>
  </div>

  <div class="catalog-status-bar">
    <span data-catalog-status aria-live="polite">Showing {len(notes)} notes</span>
    <button type="button" class="btn btn-ghost btn-sm" data-catalog-reset hidden>Clear filters</button>
  </div>

  <div class="catalog-list" data-catalog-list>
    {"".join(cards) if cards else '<div class="empty-state">No verified notes archived yet.</div>'}
  </div>

  <div class="empty-state" data-catalog-empty hidden>
    No Tier 3 notes match your current search or filter.
  </div>

  {render_pagination_bar()}
</section>
"""
    return render_layout(
        title="Tier 3: Verified Notes",
        description="Browse Lean-verified Tier 3 notes with optional permanent Zenodo DOIs in the Archive of Formalized Time Scales.",
        current_page="tier3.html",
        body_html=body,
        extra_scripts='<script type="module" src="assets/js/catalog.js"></script>',
    )


def build_archive(
    papers: list[dict[str, Any]],
    notes: list[dict[str, Any]],
    community_data: dict[str, Any],
    num_modules: int,
) -> str:
    # Unified paginated index combining all Tier 2 papers and Tier 3 notes.
    # Preserves permanent deep links like archive.html#AFTS-2026-001 and archive.html#AFTS-N-2026-001.
    combined: list[tuple[str, str, str, dict[str, Any]]] = []
    for p in papers:
        combined.append((parse_posted_iso(p), str(p.get("id", "")), "tier2", p))
    for n in notes:
        combined.append((parse_posted_iso(n), str(n.get("id", "")), "tier3", n))
    combined.sort(key=lambda x: (x[0], x[1]), reverse=True)

    entries_html = []
    for idx, (_, _, tier, item) in enumerate(combined):
        if tier == "tier2":
            entries_html.append(render_paper_entry(item, idx, "arch", show_tier_badge=True))
        else:
            entries_html.append(render_note_entry(item, idx, "arch", show_tier_badge=True))

    total = len(combined)
    num_comm = len(community_data.get("projects", []))

    body = f"""
{render_tier_nav("archive.html", num_modules, len(papers), len(notes))}

<header class="page-header page-header-compact">
  <span class="eyebrow">Unified Paginated Catalog</span>
  <h1>Archive of Formalized Time Scales</h1>
  <p class="lead">
    Search and browse all verified Tier 2 research papers and Tier 3 notes in one place, or jump straight
    to the dedicated <a href="tier1.html">Tier 1 Core Library</a>, <a href="tier2.html">Tier 2 Papers</a>,
    or <a href="tier3.html">Tier 3 Notes</a> pages. Every submission passed automated CI verification
    (<code>lake build</code>, 0 <code>sorry</code>s, standard axioms only).
  </p>
  <div class="cta-row">
    <a class="btn btn-primary" href="{esc(ISSUE_SUBMIT_URL)}">Submit a Paper</a>
    <a class="btn" href="{esc(NOTE_SUBMIT_URL)}">Submit a Note</a>
    <a class="btn" href="contribute.html">Onboarding Guide</a>
    <a class="btn" href="policies.html">Policies</a>
  </div>
</header>

<section
  data-catalog
  data-item-noun="submissions"
  data-item-singular="submission"
  data-default-page-size="6"
  data-default-sort="posted-desc"
>
  <div class="catalog-toolbar">
    <div class="catalog-toolbar-row">
      <div class="search-wrap">
        <span class="search-icon" aria-hidden="true">⌕</span>
        <input
          type="search"
          class="search-input"
          data-catalog-search
          aria-label="Search all archived papers and notes"
          placeholder="Search all papers and notes by title, author, ID, theorem, DOI, or keyword…"
        >
      </div>
      <select class="toolbar-select" data-catalog-sort aria-label="Sort archive submissions">
        <option value="posted-desc" selected>Sort: Newest posted</option>
        <option value="posted-asc">Sort: Oldest posted</option>
        <option value="year-desc">Sort: Publication year</option>
        <option value="id-desc">Sort: ID (Z–A)</option>
        <option value="id-asc">Sort: ID (A–Z)</option>
      </select>
      <select class="toolbar-select" data-catalog-page-size aria-label="Submissions per page">
        <option value="6" selected>6 / page</option>
        <option value="12">12 / page</option>
        <option value="25">25 / page</option>
        <option value="all">All</option>
      </select>
    </div>
    <div class="filter-pills" role="group" aria-label="Filter by tier">
      <button type="button" class="filter-pill" data-filter-group="tier" data-filter-value="all" aria-pressed="true">
        All Submissions <span class="pill-count">{total}</span>
      </button>
      <button type="button" class="filter-pill" data-filter-group="tier" data-filter-value="tier2" aria-pressed="false">
        Tier 2 · Papers <span class="pill-count">{len(papers)}</span>
      </button>
      <button type="button" class="filter-pill" data-filter-group="tier" data-filter-value="tier3" aria-pressed="false">
        Tier 3 · Notes <span class="pill-count">{len(notes)}</span>
      </button>
    </div>
  </div>

  <div class="catalog-status-bar">
    <span data-catalog-status aria-live="polite">Showing {total} submissions</span>
    <button type="button" class="btn btn-ghost btn-sm" data-catalog-reset hidden>Clear filters</button>
  </div>

  <div class="catalog-list" data-catalog-list>
    {"".join(entries_html)}
  </div>

  <div class="empty-state" data-catalog-empty hidden>
    No archived entries match your search or filter.
  </div>

  {render_pagination_bar()}
</section>

<div class="grid-2" style="margin-block-start: 2.25rem;">
  <div class="card card-subtle">
    <h3 style="margin-block-start: 0;">Looking for Core Library Theorems?</h3>
    <p class="muted" style="font-size: 0.92rem;">
      Browse all {num_modules} verified modules covering Bohner &amp; Peterson Chapters 1–8 and Nabla calculus.
    </p>
    <a class="btn btn-sm" href="tier1.html">Open Tier 1 Core Library →</a>
  </div>
  <div class="card card-subtle">
    <h3 style="margin-block-start: 0;">Work-in-Progress Community Feed ({num_comm})</h3>
    <p class="muted" style="font-size: 0.92rem;">
      Discover opt-in public repositories tagged <code>timescales-lean</code> on the Tier 2 page.
    </p>
    <a class="btn btn-sm" href="tier2.html#community">View Community Projects →</a>
  </div>
</div>
"""
    return render_layout(
        title="Archive",
        description="Searchable, paginated archive of all machine-verified Lean 4 papers and notes in AFTS.",
        current_page="archive.html",
        body_html=body,
        extra_scripts='<script type="module" src="assets/js/catalog.js"></script>',
    )


def build_playground(root: pathlib.Path) -> str:
    sandbox_cards = []
    for idx, (fname, title, desc, tag) in enumerate(SANDBOX_SPECS):
        fpath = root / "examples" / "live" / fname
        code = fpath.read_text(encoding="utf-8")
        raw_url = f"{RAW_BASE_URL}/examples/live/{fname}"
        live_url = f"https://live.lean-lang.org/#url={urllib.parse.quote(raw_url, safe='')}"
        code_url = f"https://live.lean-lang.org/#code={urllib.parse.quote(code, safe='')}"
        preview_lines = "\n".join(code.splitlines()[:28]) + "\n-- … (open in Lean 4 Web to explore full file)"
        sandbox_cards.append(
            f"""
<article class="catalog-entry">
  <div class="entry-meta-line">
    <span class="badge badge-brand badge-mono">examples/live/{esc(fname)}</span>
    <span class="badge badge-ok">{esc(tag)}</span>
  </div>
  <h3 class="entry-title">{esc(title)}</h3>
  <p class="entry-abstract">{esc(desc)}</p>
  <div class="entry-actions">
    <a class="btn btn-primary btn-sm" href="{esc(live_url)}" target="_blank" rel="noopener">Try in Lean 4 Web ↗</a>
    <a class="btn btn-sm" href="{esc(code_url)}" target="_blank" rel="noopener">Open Inline Snapshot ↗</a>
    <a class="btn btn-sm" href="{esc(GITHUB_REPO_URL)}/blob/main/examples/live/{esc(fname)}">View Source ↗</a>
  </div>
  <div class="entry-drawers">
    <details class="entry-drawer">
      <summary>Preview Lean 4 Source</summary>
      <div class="drawer-body">
        {render_copyable_code(f"sandbox-{idx}", preview_lines, title)}
      </div>
    </details>
  </div>
</article>"""
        )

    body = f"""
<header class="page-header page-header-compact">
  <span class="eyebrow">Zero Local Install Required</span>
  <h1>Interactive Time Scales Playground</h1>
  <p class="lead">
    Explore jump operators, graininess, regressivity boundaries, and generalized exponentials
    interactively in the browser, or launch self-contained Lean 4 proofs on <code>live.lean-lang.org</code>
    in seconds.
  </p>
</header>

<h2 style="margin-block-start: 0;">1. Jump Operator &amp; Graininess Explorer</h2>
<section class="widget-card" id="jump-explorer" aria-labelledby="jump-explorer-title">
  <h3 id="jump-explorer-title" style="margin-block-start: 0;">Scrub or click any point <em>t</em> ∈ 𝕋</h3>
  <p data-role="subtitle" style="margin-block: 0; color: var(--muted);"></p>
  <div class="widget-controls">
    <div class="control-group">
      <label for="jump-scale">Time scale 𝕋</label>
      <select id="jump-scale" data-role="scale">
        <option value="hybrid" selected>Hybrid: [0,1] ∪ [2,3] ∪ {{4, 4.5, 5}}</option>
        <option value="reals">Continuous: ℝ</option>
        <option value="hZ">Uniform lattice: hℤ (adjustable h)</option>
        <option value="qN">Quantum scale: q^ℕ₀ (adjustable q)</option>
        <option value="cantor">Finite Cantor set: C₃</option>
      </select>
    </div>
    <div class="control-group" data-role="param-wrap" hidden>
      <label for="jump-param"><span data-role="param-label">Step size h</span>: <output data-role="param-out">0.75</output></label>
      <input id="jump-param" type="range" data-role="param" min="0.25" max="2.0" step="0.05" value="0.75" disabled>
    </div>
    <div class="control-group" style="flex: 1;">
      <label for="jump-t">Inspect point t ∈ 𝕋 (or drag directly on number line)</label>
      <input id="jump-t" type="range" data-role="t-slider" min="0" max="6" step="0.025" value="1">
    </div>
  </div>
  <svg class="viz-svg" data-role="svg" role="img" aria-label="Interactive time scale number line showing forward jump sigma(t) and backward jump rho(t)"></svg>
  <div class="readout-grid" aria-live="polite">
    <div class="readout-cell"><div class="readout-key">Point t</div><div class="readout-val" data-out="t">1</div></div>
    <div class="readout-cell"><div class="readout-key">Forward σ(t)</div><div class="readout-val" data-out="sigma">2</div></div>
    <div class="readout-cell"><div class="readout-key">Backward ρ(t)</div><div class="readout-val" data-out="rho">1</div></div>
    <div class="readout-cell"><div class="readout-key">Graininess μ(t)</div><div class="readout-val" data-out="mu">1</div></div>
    <div class="readout-cell"><div class="readout-key">Left type</div><div class="readout-val" data-out="left">left-dense</div></div>
    <div class="readout-cell"><div class="readout-key">Right type</div><div class="readout-val" data-out="right">right-scattered</div></div>
    <div class="readout-cell"><div class="readout-key">Truncated 𝕋^κ</div><div class="readout-val" data-out="kappa">t ∈ 𝕋^κ</div></div>
  </div>
</section>

<h2>2. Generalized Exponential <em>e<sub>p</sub></em>(<em>t</em>, <em>t</em><sub>0</sub>) Plotter</h2>
<section class="widget-card" id="exp-plotter" aria-labelledby="exp-plotter-title">
  <h3 id="exp-plotter-title" style="margin-block-start: 0;">Solution of <em>y</em><sup>Δ</sup> = <em>py</em>, <em>y</em>(<em>t</em><sub>0</sub>) = 1</h3>
  <p data-role="formula" style="margin-block: 0; color: var(--muted); font-family: ui-monospace, monospace; font-size: 0.88rem;"></p>
  <div class="widget-controls">
    <div class="control-group">
      <label for="exp-scale">Time scale 𝕋</label>
      <select id="exp-scale" data-role="scale">
        <option value="hZ" selected>Uniform lattice: hℤ (adjustable h)</option>
        <option value="reals">Continuous: ℝ</option>
        <option value="qN">Quantum scale: q^ℕ₀ (adjustable q)</option>
        <option value="P11">Hybrid periodic: ℙ₁,₁</option>
        <option value="T12">Discrete periodic: 𝕋₁,₂</option>
      </select>
    </div>
    <div class="control-group" data-role="param-wrap">
      <label for="exp-param"><span data-role="param-label">Step size h</span>: <output data-role="param-out">1</output></label>
      <input id="exp-param" type="range" data-role="param" min="0.5" max="2.0" step="0.1" value="1.0">
    </div>
    <div class="control-group" style="flex: 1;">
      <label for="exp-p">Parameter p ∈ [−2, 2]: <output data-role="p-out">−0.6</output></label>
      <input id="exp-p" type="range" data-role="p-slider" min="-2" max="2" step="0.02" value="-0.6">
    </div>
    <div class="cta-row">
      <button type="button" class="btn btn-sm" data-preset-p="0.4">Growth (p = 0.4)</button>
      <button type="button" class="btn btn-sm" data-preset-p="pole">Pole (1 + μp = 0)</button>
      <button type="button" class="btn btn-sm" data-preset-p="alt">Alternating (1 + μp &lt; 0)</button>
    </div>
  </div>
  <div class="regime-banner" data-role="status" role="status" aria-live="polite"></div>
  <svg class="viz-svg" data-role="svg" role="img" aria-label="Plot of the generalized time-scale exponential function eₚ(t, t₀)"></svg>
</section>

<h2>3. Lean 4 Browser Sandboxes (<code>live.lean-lang.org</code>)</h2>
<p class="lead">
  Each file below is completely self-contained (importing only <code>Mathlib</code>) so it compiles
  in ~5 seconds on the public Lean 4 Web server with zero installation.
</p>
<div class="catalog-list">
  {"".join(sandbox_cards)}
</div>
"""
    scripts = """<script type="module">
  import { initJumpExplorer } from "./assets/js/jump-explorer.js";
  import { initExpPlotter } from "./assets/js/exp-plotter.js";
  initJumpExplorer(document.getElementById("jump-explorer"));
  initExpPlotter(document.getElementById("exp-plotter"));
</script>"""
    return render_layout(
        title="Playground",
        description="Interactive SVG time-scale jump explorer, generalized exponential plotter, and live Lean 4 browser sandboxes.",
        current_page="playground.html",
        body_html=body,
        extra_scripts=scripts,
    )


def build_contribute() -> str:
    elan_install = """# 1. Install elan (Lean 4 toolchain manager) — macOS / Linux
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh

# 2. Verify toolchain manager and git are available
elan --version && lake --version && git --version"""

    tier2_scaffold = f"""# Create a new repo from the Tier 2 paper starter template (or template-note/ for Tier 3)
git clone {GITHUB_REPO_URL}.git /tmp/TimeScales-ref
mkdir my-timescales-paper && cd my-timescales-paper
cp -R /tmp/TimeScales-ref/template/. .
git init

# Download prebuilt Mathlib + TimeScales caches BEFORE building (saves ~45 min)
lake exe cache get
lake build
lake env lean scripts/audit_axioms.lean"""

    lake_snippet = f"""[[require]]
name = "TimeScales"
git = "{GITHUB_REPO_URL}.git"
rev = "main"
"""

    agents_md_snippet = """# Agent Instructions (AFTS Submission)

- Toolchain: keep `lean-toolchain` aligned with `timescales-lean/TimeScales` (`v4.36.0`).
- Reuse `TimeScales` definitions directly (`TimeScale`, `T.σ`, `T.ρ`, `T.μ`, `T.kappa`,
  `T.HasDeltaDerivAt`, `T.IsRdContinuous`, `T.deltaIntegral`, `T.deltaExp`, etc.);
  do NOT redefine them.
- Workflow: first scaffold exact theorem statements from the paper/note and confirm
  mathematical fidelity before filling proofs. Never silently weaken hypotheses.
  Document any textbook/paper errata or added assumptions explicitly.
- Mandatory verification before finishing:
  1. `lake exe cache get && lake build` (exit 0)
  2. `lake env lean scripts/audit_axioms.lean` (only `[propext, Classical.choice, Quot.sound]`)
  3. Confirm zero `sorry`, zero `admit`, and zero custom `axiom` declarations.
"""

    antigravity_prompt = """Read AGENTS.md (and .claude/skills/contribute-timescales-core/SKILL.md if working on Tier 1)
and inspect lakefile.toml plus the imported TimeScales modules before writing Lean code.

Goal: Formalize [Theorem X.Y / Paper Section Z] from [path/to/paper.pdf].
1. First propose the Lean module layout and exact theorem statements matching the paper,
   reusing existing `TimeScales` definitions (`TimeScale`, `σ`, `μ`, `HasDeltaDerivAt`, `deltaExp`, ...).
2. Flag any missing hypotheses or printed errata instead of silently weakening statements.
3. Prove all theorems with 0 `sorry`s, 0 `admit`s, and standard axioms only.
4. Update `scripts/audit_axioms.lean` (and `blueprint/src/` or `paper/note.tex` as applicable),
   then verify with `lake build` and `lake env lean scripts/audit_axioms.lean`."""

    claude_setup = f"""# Tier 1 (core library) — Claude Code auto-loads .claude/skills/contribute-timescales-core/SKILL.md
git clone https://github.com/YOUR_GITHUB_USER/TimeScales.git
cd TimeScales
lake exe cache get && lake build
claude

# Tier 2 / Tier 3 — scaffold from template/ or template-note/ (includes AGENTS.md)
# Optionally symlink AGENTS.md -> CLAUDE.md so Claude Code reads it automatically:
ln -s AGENTS.md CLAUDE.md
claude"""

    claude_prompt = """Using the repo instructions (AGENTS.md / contribute-timescales-core skill), formalize
[Theorem X.Y / Section Z] from [path/to/paper.pdf].
- Reuse existing `TimeScales` APIs; check `TimeScales.lean` before introducing new definitions.
- Scaffold statements first and verify fidelity against the text.
- Keep zero sorrys and standard axioms only, add main theorems to `scripts/audit_axioms.lean`,
  and run `lake build` + `lake env lean scripts/audit_axioms.lean` before finishing."""

    codex_setup = """# OpenAI Codex automatically reads AGENTS.md at the repository root.
# 1. Prepare cache and baseline build in your repository:
lake exe cache get && lake build

# 2. Launch Codex CLI in the repository root (or open the folder in the Codex App):
codex"""

    codex_prompt = """Follow AGENTS.md strictly. Formalize [Theorem X.Y / Section Z] from [path/to/paper.pdf]
on top of `TimeScales`.
1. Inspect existing `TimeScales` declarations first so we reuse canonical definitions.
2. Scaffold theorem statements and note any missing hypotheses or errata in the source text.
3. Complete all proofs with 0 `sorry`s, update `scripts/audit_axioms.lean`, and verify with
   `lake build` and `lake env lean scripts/audit_axioms.lean`."""

    dry_run_cmds = """# Run AFTS's exact CI verification gate locally before opening a PR:
# (From a clone of timescales-lean/TimeScales, with PyYAML installed)

# For a Tier 2 paper:
python3 scripts/verify_submission.py \\
  --registry papers \\
  --paper-id AFTS-2026-XXX \\
  --local-repo /path/to/my-timescales-paper \\
  --skip-http

# For a Tier 3 verified note:
python3 scripts/verify_submission.py \\
  --registry notes \\
  --paper-id AFTS-N-2026-XXX \\
  --local-repo /path/to/my-timescales-note"""

    body = f"""
<header class="page-header page-header-compact">
  <span class="eyebrow">Contributor Onboarding</span>
  <h1>Contribute &amp; Archive Your Work</h1>
  <p class="lead">
    A step-by-step guide to choosing the right tier, setting up Lean 4 locally, configuring an AI coding
    agent (<strong>Antigravity</strong>, <strong>Claude Code</strong>, or <strong>OpenAI Codex</strong>),
    and passing the automated AFTS verification gate.
  </p>
  <div class="cta-row">
    <a class="btn btn-primary" href="{esc(ISSUE_SUBMIT_URL)}">Submit Tier 2 Paper</a>
    <a class="btn" href="{esc(NOTE_SUBMIT_URL)}">Submit Tier 3 Note</a>
    <a class="btn" href="#agent-setup">AI Agent Setup</a>
    <a class="btn" href="{esc(GITHUB_REPO_URL)}/tree/main/template">Paper Template ↗</a>
    <a class="btn" href="{esc(GITHUB_REPO_URL)}/tree/main/template-note">Note Template ↗</a>
  </div>
</header>

<h2 id="choose-tier" style="margin-block-start: 0;">1. Choose the Right Tier</h2>
<div class="table-wrapper" tabindex="0" role="region" aria-label="Comparison of AFTS Tiers 1, 2, and 3">
  <table>
    <thead>
      <tr>
        <th scope="col">Tier</th>
        <th scope="col">Best For</th>
        <th scope="col">Repository Location</th>
        <th scope="col">Required Artifacts</th>
        <th scope="col">Published Output</th>
      </tr>
    </thead>
    <tbody>
      <tr>
        <th><a href="tier1.html">Tier 1 · Core Library</a></th>
        <td data-label="Best For">Filling remaining Bohner &amp; Peterson textbook gaps (e.g., Thm. 3.4 existence, §6.6 Schauder) or reusable core infrastructure</td>
        <td data-label="Repository Location">PR directly to <code>{esc(ORG)}/{esc(REPO)}</code></td>
        <td data-label="Required Artifacts">Lean modules under <code>TimeScales/</code>, blueprint <code>.tex</code> &amp; <code>lean_decls</code>, axiom audit, <code>FORMALIZATION_NOTES.md</code></td>
        <td data-label="Published Output">Core Lake library, <a href="blueprint/">Blueprint</a>, <a href="docs/">API Docs</a></td>
      </tr>
      <tr>
        <th><a href="tier2.html">Tier 2 · Formalized Paper</a></th>
        <td data-label="Best For">Full research papers, preprints, or dissertation chapters building on <code>TimeScales</code></td>
        <td data-label="Repository Location">Your own public GitHub repo (copied from <code>template/</code>)</td>
        <td data-label="Required Artifacts"><code>lake build</code> (0 <code>sorry</code>s), <code>scripts/audit_axioms.lean</code>, live <code>blueprint_url</code> (HTTP 200), <code>papers.yml</code> entry</td>
        <td data-label="Published Output">Verified listing on <a href="tier2.html">Tier 2 Papers</a> &amp; <a href="archive.html">Archive</a> + optional <strong>Zenodo DOI</strong></td>
      </tr>
      <tr>
        <th><a href="tier3.html">Tier 3 · Verified Note</a></th>
        <td data-label="Best For">Short 2–8 page proofs of omitted textbook theorems, errata/counterexamples, or focused extensions</td>
        <td data-label="Repository Location">Your own public GitHub repo (copied from <code>template-note/</code>)</td>
        <td data-label="Required Artifacts"><code>lake build</code> (0 <code>sorry</code>s), <code>scripts/audit_axioms.lean</code>, committed compiled PDF (<code>paper/note.pdf</code>), <code>notes.yml</code> entry</td>
        <td data-label="Published Output">Verified listing on <a href="tier3.html">Tier 3 Notes</a> + optional <strong>Zenodo DOI</strong></td>
      </tr>
    </tbody>
  </table>
</div>

<h2 id="local-setup">2. One-Time Local Lean 4 Setup</h2>
<div class="card">
  <ol class="step-list">
    <li>
      <strong>Install Lean 4 via <code>elan</code>.</strong>
      <code>elan</code> automatically selects the exact Lean version pinned in each repository's
      <code>lean-toolchain</code> file (currently <code>leanprover/lean4:v4.36.0</code>).
      {render_copyable_code("setup-elan", elan_install, "elan installation commands")}
    </li>
    <li>
      <strong>Scaffold your workspace and pull the Mathlib cache first.</strong>
      Always run <code>lake exe cache get</code> before your first <code>lake build</code> — this downloads
      prebuilt Mathlib binaries in ~30 seconds instead of compiling Mathlib from source.
      {render_copyable_code("setup-scaffold", tier2_scaffold, "template scaffold and build commands")}
    </li>
    <li>
      <strong>Check your <code>lakefile.toml</code> dependency.</strong>
      Tier 2 and Tier 3 repositories must point at the canonical <code>{esc(ORG)}/{esc(REPO)}</code>
      repository before submission (you can develop against a local checkout, then switch back to Git before
      pinning your commit SHA):
      {render_copyable_code("contrib-lake", lake_snippet, "lakefile.toml TimeScales dependency")}
    </li>
  </ol>
</div>

<h2 id="agent-setup">3. Set Up a Contribution with Antigravity, Claude Code, or Codex</h2>
<p class="lead">
  Lean 4's typechecker provides an exact verification loop for AI coding agents. Both core
  <code>TimeScales</code> and our starter templates (<code>template/</code> and <code>template-note/</code>)
  ship an <code>AGENTS.md</code> file (plus <code>.claude/skills/contribute-timescales-core/SKILL.md</code>
  in core) so agents automatically follow AFTS conventions and verify zero-<code>sorry</code> builds.
</p>

<div class="tabs-container" data-tabs>
  <div class="tab-list" role="tablist" aria-label="Coding agent setup guides">
    <button type="button" class="tab-btn" role="tab" id="tab-antigravity" aria-controls="panel-antigravity" aria-selected="true">
      Google Antigravity
    </button>
    <button type="button" class="tab-btn" role="tab" id="tab-claude" aria-controls="panel-claude" aria-selected="false">
      Claude Code
    </button>
    <button type="button" class="tab-btn" role="tab" id="tab-codex" aria-controls="panel-codex" aria-selected="false">
      OpenAI Codex
    </button>
  </div>

  <div class="tab-panel" role="tabpanel" id="panel-antigravity" aria-labelledby="tab-antigravity">
    <h3>Contributing with Google Antigravity</h3>
    <ol class="step-list">
      <li>
        <strong>Open the target repository directly as your Antigravity workspace.</strong>
        For Tier 1, open your fork of <code>TimeScales</code>; for Tier 2 or Tier 3, open your new repository
        copied from <code>template/</code> or <code>template-note/</code> so Antigravity's sandboxed terminal
        can run <code>lake build</code> cleanly inside that folder without extra prompts.
      </li>
      <li>
        <strong>Keep your source PDF or notes inside the workspace</strong> (e.g., <code>notes/paper.pdf</code>
        or <code>paper/note.tex</code>) so Antigravity can read theorem statements directly alongside the
        existing <code>TimeScales/</code> modules and <code>AGENTS.md</code>.
      </li>
      <li>
        <strong>Run <code>lake exe cache get</code> once</strong> (or let Antigravity run it with network access
        the first time), then keep iterative <code>lake build</code> loops completely local and fast.
      </li>
      <li>
        <strong>Paste a structured kickoff prompt</strong> (adapt the bracketed target):
        {render_copyable_code("prompt-antigravity", antigravity_prompt, "Antigravity kickoff prompt")}
      </li>
    </ol>
  </div>

  <div class="tab-panel" role="tabpanel" id="panel-claude" aria-labelledby="tab-claude" hidden>
    <h3>Contributing with Claude Code</h3>
    <ol class="step-list">
      <li>
        <strong>Prepare the repo and instruction file.</strong>
        In core <code>TimeScales</code> (Tier 1), Claude Code automatically discovers
        <code>.claude/skills/contribute-timescales-core/SKILL.md</code>. In Tier 2 / Tier 3 repos scaffolded
        from <code>template/</code> or <code>template-note/</code>, symlink <code>AGENTS.md</code> to
        <code>CLAUDE.md</code> (or reference <code>AGENTS.md</code> in your first message):
        {render_copyable_code("setup-claude", claude_setup, "Claude Code setup commands")}
      </li>
      <li>
        <strong>Use a statement-first kickoff prompt</strong> so you can review mathematical fidelity before
        Claude spends tokens proving a misstated lemma:
        {render_copyable_code("prompt-claude", claude_prompt, "Claude Code kickoff prompt")}
      </li>
      <li>
        <strong>Finish with the verification loop:</strong> ask Claude to run <code>lake build</code>,
        <code>lake env lean scripts/audit_axioms.lean</code>, and (for Tier 1)
        <code>python3 scripts/audit_repo.py</code> before creating a commit.
      </li>
    </ol>
  </div>

  <div class="tab-panel" role="tabpanel" id="panel-codex" aria-labelledby="tab-codex" hidden>
    <h3>Contributing with OpenAI Codex</h3>
    <ol class="step-list">
      <li>
        <strong>Rely on root <code>AGENTS.md</code>.</strong>
        OpenAI Codex (both <code>codex</code> CLI and the Codex App) automatically loads
        <code>AGENTS.md</code> from the repository root. Both <code>TimeScales</code> and the starter
        templates include a ready-to-use <code>AGENTS.md</code>.
        {render_copyable_code("setup-codex", codex_setup, "OpenAI Codex setup commands")}
      </li>
      <li>
        <strong>Warm the Mathlib cache locally first</strong> (<code>lake exe cache get</code>) so Codex's
        sandboxed turns do not need network access during iterative <code>lake build</code> runs.
      </li>
      <li>
        <strong>Start with a focused, verifiable task prompt</strong> (one section or cluster of related
        theorems per session):
        {render_copyable_code("prompt-codex", codex_prompt, "OpenAI Codex kickoff prompt")}
      </li>
    </ol>
  </div>
</div>

<details class="entry-drawer" style="margin-block-end: 1.75rem;">
  <summary>View / Copy Recommended <code>AGENTS.md</code> for Existing Tier 2 &amp; Tier 3 Repositories</summary>
  <div class="drawer-body">
    <p class="muted" style="margin-block-start: 0;">
      New repositories copied from <code>template/</code> or <code>template-note/</code> already include this file.
      If you started from scratch, drop this <code>AGENTS.md</code> in your repository root so Antigravity,
      Claude Code, and Codex all enforce AFTS standards automatically:
    </p>
    {render_copyable_code("agents-md-starter", agents_md_snippet, "starter AGENTS.md")}
  </div>
</details>

<h2 id="walkthroughs">4. Submission Walkthroughs by Tier</h2>

<div class="card" id="tier-1" style="margin-block-end: 1.15rem;">
  <div class="badge-row" style="margin-block-end: 0.45rem;">
    <span class="badge badge-brand">Tier 1</span>
    <span class="badge">PR to <code>{esc(ORG)}/{esc(REPO)}</code></span>
  </div>
  <h3 style="margin-block-start: 0.15rem;">Extending the Core <code>TimeScales</code> Library</h3>
  <ol class="step-list">
    <li>Check <a href="tier1.html">Tier 1 Core</a>, the <a href="blueprint/">Interactive Blueprint</a>, and <a href="{esc(GITHUB_REPO_URL)}/blob/main/FORMALIZATION_NOTES.md"><code>FORMALIZATION_NOTES.md</code></a> for open textbook gaps (e.g., Theorem 3.4 existence, §6.6 Schauder existence) or reusable enhancements.</li>
    <li>Read <a href="{esc(GITHUB_REPO_URL)}/blob/main/.claude/skills/contribute-timescales-core/SKILL.md"><code>.claude/skills/contribute-timescales-core/SKILL.md</code></a> and follow Lean 4's module conventions (<code>module</code>, <code>public import</code>, <code>@[expose] public section</code>, topical <code>TimeScale.*</code> namespaces).</li>
    <li>Export new modules in <code>TimeScales.lean</code>, add main theorems to <code>scripts/audit_axioms.lean</code>, update <code>blueprint/src/</code> and <code>blueprint/lean_decls</code>, and document any book errata in <code>FORMALIZATION_NOTES.md</code>.</li>
    <li>Verify locally with <code>lake build &amp;&amp; lake env lean scripts/audit_axioms.lean &amp;&amp; python3 scripts/audit_repo.py &amp;&amp; python3 scripts/build_site.py</code>, then open a PR.</li>
  </ol>
</div>

<div class="card" id="tier-2" style="margin-block-end: 1.15rem;">
  <div class="badge-row" style="margin-block-end: 0.45rem;">
    <span class="badge badge-brand">Tier 2</span>
    <span class="badge">Author-owned repo + <code>papers.yml</code></span>
  </div>
  <h3 style="margin-block-start: 0.15rem;">Formalizing &amp; Archiving a Research Paper</h3>
  <ol class="step-list">
    <li>Copy <a href="{esc(GITHUB_REPO_URL)}/tree/main/template"><code>template/</code></a> into a new public GitHub repository under your personal or lab account and customize <code>lakefile.toml</code>, <code>docbuild/lakefile.toml</code>, and <code>blueprint/src/web.tex</code>.</li>
    <li><strong>Optional opt-in discovery while in progress:</strong> add the GitHub topic <code>timescales-lean</code> to appear automatically in the <a href="tier2.html#community">Active Community Projects</a> feed.</li>
    <li>Enable <strong>Settings → Pages → Source: GitHub Actions</strong> so pushes publish your live <code>/blueprint/</code> (required for HTTP 200 verification) and <code>/docs/</code>.</li>
    <li>Commit and push your final verified revision, record its full 40-character Git commit SHA (<code>git rev-parse HEAD</code>), and open a <a href="{esc(ISSUE_SUBMIT_URL)}">Paper Submission Issue</a> (or PR adding an entry to <code>papers.yml</code>; <code>doi</code> and <code>arxiv</code> are optional).</li>
    <li>After verification passes and a maintainer merges the PR, AFTS publishes your verified listing and records its <code>posted</code> date. Zenodo archival is <strong>opt-in and maintainer-triggered</strong>: to request a Zenodo DOI, set <code>zenodo_opt_in: true</code> and provide <code>ai_disclosure</code> (including <code>"None"</code> if no AI tools were used) and complete the PR checklist. After a brief maintainer review, a maintainer triggers the manual Zenodo deposit workflow and records the minted DOI back in <code>papers.yml</code>.</li>
  </ol>
  <div class="callout" style="margin-block: 1.15rem 0;">
    <h4 style="margin-block: 0 0.35rem; font-size: 0.96rem;">Recommended: Provide a "Blue-Text" Corrected Edition</h4>
    <p style="margin-block: 0 0.5rem; font-size: 0.92rem;">
      When formalization reveals missing hypotheses, sign/index slips, or edge-case fixes, we encourage
      providing an <strong>unformatted</strong> (plain <code>amsart</code>/<code>article</code>, not the
      journal's typeset PDF) minimally edited companion with formalization-driven changes highlighted in
      <strong>blue</strong> and a front-page link to the published DOI. Choose the hosting option that
      matches your publisher agreement:
    </p>
    <ul style="margin: 0; padding-inline-start: 1.25rem; font-size: 0.91rem;">
      <li><strong>Author-hosted (recommended for subscription / embargoed journals):</strong> host the blue-text PDF on your own website or arXiv and set <code>corrected_paper_url</code> in <code>papers.yml</code>. AFTS links to it on the portal and in Zenodo metadata without redistributing the file. (Keep publisher-restricted PDFs out of your public Lean repo so they are not swept into the Zenodo tarball.)</li>
      <li><strong>Archived on Zenodo (for open-access papers, author-retained copyright, preprints, or standalone blue-text errata companions):</strong> commit the unformatted PDF in your repo and set <code>corrected_pdf_path</code>. AFTS uploads it directly as a previewable PDF in the Zenodo record alongside the code snapshot.</li>
    </ul>
  </div>
</div>

<div class="card" id="tier-3" style="margin-block-end: 1.15rem;">
  <div class="badge-row" style="margin-block-end: 0.45rem;">
    <span class="badge badge-brand">Tier 3</span>
    <span class="badge">Author-owned repo + PDF + optional Zenodo DOI</span>
  </div>
  <h3 style="margin-block-start: 0.15rem;">Publishing a Verified Note (with Optional Zenodo DOI)</h3>
  <ol class="step-list">
    <li>Copy <a href="{esc(GITHUB_REPO_URL)}/tree/main/template-note"><code>template-note/</code></a> into a new public GitHub repository containing your Lean files, <code>scripts/audit_axioms.lean</code>, and your compiled human-readable PDF (e.g., <code>paper/note.pdf</code> alongside its LaTeX source).</li>
    <li>Push the exact commit you want verified, copy its 40-character commit SHA (<code>git rev-parse HEAD</code>), and open a <a href="{esc(NOTE_SUBMIT_URL)}">Note Submission Issue</a> (or PR adding an entry to <code>notes.yml</code>). You may supply an existing <code>doi</code> or <code>arxiv</code> identifier, omit both for AFTS listing only, or set <code>zenodo_opt_in: true</code> with an explicit <code>ai_disclosure</code> (state <code>"None"</code> if no AI tools were used) to request a Zenodo DOI.</li>
    <li>After the verification gate passes and a maintainer merges the PR, AFTS publishes your verified listing on <a href="tier3.html">Tier 3 Notes</a> and stamps its <code>posted</code> date.</li>
    <li>If you opted into a Zenodo DOI and completed the PR checklist, a maintainer performs a brief check (author license consent, human semantic alignment, references, and Zenodo policy compliance) and manually triggers the Zenodo deposit workflow, which deposits the PDF under your name and chosen license and writes the permanent DOI back to <code>notes.yml</code>.</li>
  </ol>
</div>

<h2 id="verification-gate">5. Pre-Flight Dry Run &amp; Automated CI Gate</h2>
<p class="lead">
  Before opening a submission PR, you can run the exact same verification script that CI runs on
  <code>.github/workflows/verify-submission.yml</code>:
</p>
{render_copyable_code("verify-dry-run", dry_run_cmds, "local verification gate dry-run commands")}

<div class="table-wrapper" tabindex="0" role="region" aria-label="Automated CI verification checks" style="margin-block-start: 1rem;">
  <table>
    <thead>
      <tr>
        <th scope="col">CI Check</th>
        <th scope="col">What Is Verified</th>
      </tr>
    </thead>
    <tbody>
      <tr>
        <th>Metadata &amp; Schema</th>
        <td data-label="What Is Verified">Valid entry in <code>papers.yml</code> or <code>notes.yml</code> (ID format, pinned commit SHA, open licenses, URLs, note kind).</td>
      </tr>
      <tr>
        <th>Canonical Dependency</th>
        <td data-label="What Is Verified">Clean checkout at exact <code>commit</code> depending on <code>{esc(ORG)}/{esc(REPO)}</code>.</td>
      </tr>
      <tr>
        <th>Clean Lean Build</th>
        <td data-label="What Is Verified"><code>lake exe cache get &amp;&amp; lake build</code> exits with status 0.</td>
      </tr>
      <tr>
        <th>Zero-Sorry &amp; Standard Axioms</th>
        <td data-label="What Is Verified">Zero <code>sorry</code>, zero <code>admit</code>, zero custom <code>axiom</code> declarations, and only <code>[propext, Classical.choice, Quot.sound]</code>.</td>
      </tr>
      <tr>
        <th>Published Exposition</th>
        <td data-label="What Is Verified"><strong>Tier 2 papers:</strong> <code>blueprint_url</code> responds HTTP 200. <strong>Tier 3 notes:</strong> valid PDF file at <code>pdf_path</code> in the pinned commit.</td>
      </tr>
    </tbody>
  </table>
</div>
"""
    return render_layout(
        title="Contribute",
        description="Step-by-step AFTS onboarding guide: choosing Tier 1/2/3, Lean 4 setup, Antigravity / Claude Code / Codex agent workflows, and CI verification.",
        current_page="contribute.html",
        body_html=body,
    )


def build_policies() -> str:
    body = f"""
<header class="page-header page-header-compact">
  <span class="eyebrow">Transparent Governance</span>
  <h1>Policies, Scope &amp; Author Rights</h1>
  <p class="lead">
    AFTS is designed to make formal verification frictionless for working mathematicians — with clear
    boundaries on what automated verification guarantees and absolute protection of authors' rights.
  </p>
</header>

<section class="callout callout-warn" id="verification-scope" aria-labelledby="h-scope">
  <h2 id="h-scope">1. Verification Scope &amp; Non-Endorsement Disclaimer</h2>
  <p>
    Listing a paper or note as <strong>Verified</strong> in the Archive of Formalized Time Scales certifies
    <strong>solely</strong> that, at the pinned Git commit recorded in <code>papers.yml</code> or <code>notes.yml</code>:
  </p>
  <ul>
    <li>The repository compiles cleanly under Lean 4 (<code>lake build</code> exits with status 0) against the canonical <code>{esc(ORG)}/{esc(REPO)}</code> foundation;</li>
    <li>The Lean source files contain zero <code>sorry</code>, zero <code>admit</code>, and zero custom <code>axiom</code> declarations; and</li>
    <li>All audited theorems depend exclusively on Lean's standard logical foundations (<code>propext</code>, <code>Classical.choice</code>, <code>Quot.sound</code>).</li>
  </ul>
  <p>
    <strong>Explicit Non-Endorsement:</strong> Automated compilation verification does <strong>not</strong>
    constitute mathematical peer review, priority adjudication, referee endorsement, or a guarantee that
    formalized definitions match every nuance of an author's prose manuscript. Subtle discrepancies
    (such as extra hypotheses, weakened domains, or altered definitions) cannot be caught by typechecking
    alone. Readers and referees are strongly encouraged to inspect each submission's linked
    <strong><code>leanblueprint</code></strong> and API documentation to audit correspondence between the
    Lean statements and the prose paper.
  </p>
</section>

<section class="callout callout-ok" id="copyright-policy" aria-labelledby="h-copyright">
  <h2 id="h-copyright">2. Zero Copyright Claim &amp; Zero Publication Embargo Policy</h2>
  <ul>
    <li><strong>100% Author Copyright:</strong> AFTS is a lightweight metadata overlay archive (<code>papers.yml</code>, <code>notes.yml</code>) linking to author-controlled repositories. AFTS claims <strong>zero copyright</strong> and requests no copyright transfer or exclusive license over your code, blueprint, or manuscript.</li>
    <li><strong>Zero Embargo:</strong> Archiving a Lean formalization in AFTS imposes <strong>zero restrictions</strong> on submitting, revising, preprinting (e.g., arXiv), or publishing prose versions in traditional peer-reviewed journals before, during, or after archiving here.</li>
    <li><strong>Recommended Licenses:</strong> To maximize reuse across the Lean / Mathlib ecosystem, we recommend <code>Apache-2.0</code> for Lean source code and <code>CC-BY-4.0</code> for blueprint LaTeX exposition (other OSI-approved / Creative Commons licenses are welcome).</li>
  </ul>
</section>

<section class="callout" id="notes-doi-policy" aria-labelledby="h-notes">
  <h2 id="h-notes">3. Optional Zenodo Archival, DOIs &amp; AI-Use Policy (Tier 2 &amp; Tier 3)</h2>
  <ul>
    <li><strong>AFTS listing is separate from Zenodo archival:</strong> merging a verified PR lists your Tier 2 paper or Tier 3 note on AFTS and records its <code>posted</code> date; it does <strong>not</strong> automatically deposit files on Zenodo or mint a DOI. Authors who already have a DOI or arXiv preprint — or who prefer not to archive on Zenodo — can be listed cleanly with optional <code>doi</code> or <code>arxiv</code> metadata.</li>
    <li><strong>Opt-in, maintainer-triggered DOI minting:</strong> authors who want AFTS to mint a Zenodo DOI explicitly opt in by setting <code>zenodo_opt_in: true</code> and providing <code>ai_disclosure</code> in <code>papers.yml</code> or <code>notes.yml</code> (with no pre-existing <code>doi</code>) and completing the Optional Zenodo DOI Request checklist in the PR template. After a brief check of author consent, human semantic alignment between Lean declarations and prose statements, bibliographic references, and Zenodo policy compliance, a maintainer manually triggers the <code>workflow_dispatch</code> deposit workflow (starting with a dry-run metadata check) and records the minted DOI back in the registry.</li>
    <li><strong>Respecting Zenodo's Generative AI &amp; Content Policies:</strong> in accordance with <a href="https://about.zenodo.org/policies/" target="_blank" rel="noopener">Zenodo's Policies &amp; Terms of Use ↗</a>, all Zenodo deposits must be grounded in genuine scholarly research conducted by human authors — raw or unreviewed AI-generated papers or surveys are not eligible for Zenodo archival. AI/LLM tools may be used as research, coding, or editing assistance, <strong>cannot</strong> be listed as authors or contributors, and must be transparently disclosed in <code>ai_disclosure</code> (which is appended directly to the Zenodo record description). Authors who used <strong>no</strong> AI/LLM tools may simply state <code>"None"</code> (or confirm that no AI tools were used). Human authors retain full scholarly and legal responsibility for all deposited content.</li>
    <li><strong>Tier 2 formalized papers (opt-in):</strong> when triggered for an opted-in entry, AFTS deposits the pinned GitHub commit source tarball (plus <code>blueprint.pdf</code> when published at <code>blueprint_url</code>, and any author-owned <code>corrected_pdf_path</code>) as a Zenodo software record under the human authors' names and chosen code license. Author-supplied DOIs are never overwritten.</li>
    <li><strong>Blue-text corrected editions:</strong> authors are encouraged to provide unformatted, minimally edited "blue-text" companions marking fixes revealed by formalization. For subscription or embargoed venues, host the PDF on your personal site or arXiv and link it via <code>corrected_paper_url</code> (AFTS links without redistributing). Use <code>corrected_pdf_path</code> to include a blue-text PDF directly in a Zenodo deposit only for unformatted manuscripts or standalone errata companions you have the rights to archive openly—never publisher-typeset Versions of Record.</li>
    <li><strong>Tier 3 verified notes (opt-in):</strong> when triggered for an opted-in entry, AFTS deposits the committed PDF at <code>pdf_path</code> on Zenodo under the human authors' names and chosen open license (we recommend <code>CC-BY-4.0</code>), linking back to the Lean repository at the pinned commit.</li>
    <li><strong>Copyright, permanence &amp; scope:</strong> authors keep 100% copyright; AFTS acquires no rights beyond executing the author-requested open-license deposit. Published Zenodo DOIs are permanent and cannot be deleted. A DOI makes an artifact permanently citable; it is not peer review, and the verification scope and non-endorsement disclaimer above apply in full.</li>
  </ul>
</section>

<section class="callout" id="optin-policy" aria-labelledby="h-optin">
  <h2 id="h-optin">4. Opt-In Community Discovery Policy</h2>
  <p>
    The <strong>Active Community Projects</strong> feed on the <a href="tier2.html#community">Tier 2 Papers</a> page
    is strictly opt-in. Our daily workflow only queries public GitHub repositories whose owners have
    explicitly added the topic <code>timescales-lean</code>. Removing that topic from your GitHub
    repository removes your project from the feed automatically on the next daily sync.
  </p>
</section>

<section class="callout" id="domain-stewardship" aria-labelledby="h-stewardship">
  <h2 id="h-stewardship">5. Domain Stewardship &amp; History</h2>
  <p>
    The <code>timescales.org</code> domain was originally registered in December 2003 and stewarded for
    over two decades by <strong>Robert J. Marks II</strong> and the <strong>Baylor University Time Scales
    Research Group</strong> before being generously transferred to host the Archive of Formalized Time Scales
    (AFTS). Historical snapshots of the original Baylor Time Scales portal remain accessible via the
    <a href="{esc(WAYBACK_URL)}" target="_blank" rel="noopener">Internet Archive Wayback Machine ↗</a>.
  </p>
</section>
"""
    return render_layout(
        title="Policies",
        description="Verification scope, non-endorsement disclaimer, zero copyright claim, and zero embargo policy for AFTS.",
        current_page="policies.html",
        body_html=body,
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=pathlib.Path, default=pathlib.Path("."))
    parser.add_argument("--out", type=pathlib.Path, default=pathlib.Path("_site"))
    args = parser.parse_args()

    root = args.root.resolve()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)

    papers_doc = yaml.safe_load((root / "papers.yml").read_text(encoding="utf-8")) or {}
    papers = papers_doc.get("papers", [])
    notes_path = root / "notes.yml"
    notes_doc = (
        yaml.safe_load(notes_path.read_text(encoding="utf-8")) or {} if notes_path.exists() else {}
    )
    notes = notes_doc.get("notes", [])

    comm_path = root / "data" / "community_projects.json"
    community_data = (
        json.loads(comm_path.read_text(encoding="utf-8"))
        if comm_path.exists()
        else {"topic": "timescales-lean", "updated_at": "", "projects": []}
    )
    community = community_data.get("projects", [])

    num_modules, core_lines = count_core_lines(root)

    # Copy static assets
    assets_src = root / "site" / "assets"
    assets_dst = out / "assets"
    if assets_dst.exists():
        shutil.rmtree(assets_dst)
    shutil.copytree(assets_src, assets_dst)

    # Emit HTML pages
    pages = {
        "index.html": build_index(papers, notes, community, num_modules, core_lines),
        "tier1.html": build_tier1(num_modules, core_lines, len(papers), len(notes)),
        "tier2.html": build_tier2(papers, community_data, num_modules, len(notes)),
        "tier3.html": build_tier3(notes, num_modules, len(papers)),
        "archive.html": build_archive(papers, notes, community_data, num_modules),
        "playground.html": build_playground(root),
        "contribute.html": build_contribute(),
        "policies.html": build_policies(),
    }
    for name, content in pages.items():
        (out / name).write_text(content, encoding="utf-8")

    # Add .nojekyll so GitHub Pages serves directories like `_site/docs` cleanly
    (out / ".nojekyll").write_text("", encoding="utf-8")
    print(f"Built {len(pages)} AFTS portal pages into {out}.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
