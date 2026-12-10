#!/usr/bin/env python3
"""Static site generator for the Archive of Formalized Time Scales (AFTS) portal.

Reads `papers.yml`, `data/community_projects.json`, and `examples/live/*.lean`,
and renders a clean, accessible, zero-framework static site into `_site/`.
"""

from __future__ import annotations

import argparse
import html
import json
import pathlib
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
    "gap": "Fills a gap",
    "correction": "Correction",
    "extension": "Extension",
}

NAV_ITEMS = [
    ("index.html", "Overview"),
    ("archive.html", "Archive"),
    ("playground.html", "Playground"),
    ("contribute.html", "Contribute"),
    ("policies.html", "Policies"),
    ("blueprint/", "Blueprint ↗"),
    ("docs/", "API Docs ↗"),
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
        r"Concrete time scales ℝ, [a, b], ℤ, hℤ (h > 0), $q^{\mathbb{N}_0}$, and q^ℤ ∪ {0} (q > 1) recovering classical, difference, and Jackson q-derivatives",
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
        "Symplectic and Hamiltonian matrices and systems, Wronskian identity, conjoined bases, Riccati equations, Moore–Penrose inverse, focal points and disconjugacy, the quadratic functional, transformations, reduction of order and trigonometric systems. Reid's roundabout Thm. 7.43 (stated without proof in the book) is formalized separately in texasautiger/lean-reid-roundabout",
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


def render_layout(
    *,
    title: str,
    description: str,
    current_page: str,
    body_html: str,
    extra_scripts: str = "",
) -> str:
    nav_links = []
    for href, label in NAV_ITEMS:
        curr = ' aria-current="page"' if href == current_page else ""
        nav_links.append(f'<li><a href="{esc(href)}"{curr}>{esc(label)}</a></li>')
    nav_html = "\n          ".join(nav_links)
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
      <a class="site-logo" href="index.html">
        <span class="site-logo-badge" aria-hidden="true">𝕋</span>
        <span>Archive of Formalized Time Scales</span>
      </a>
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
    </div>
  </header>

  <main id="main-content" class="container">
{body_html}
  </main>

  <footer class="site-footer">
    <div class="container">
      <div class="footer-inner">
        <div>
          <strong>Archive of Formalized Time Scales (AFTS)</strong> · Built on Lean 4 &amp; Mathlib ·
          <a href="{esc(GITHUB_REPO_URL)}">GitHub ({esc(ORG)}/{esc(REPO)})</a>
        </div>
        <div>
          Code: <code>Apache-2.0</code> · Blueprints: <code>CC-BY-4.0</code> ·
          <a href="policies.html">Verification Scope &amp; Zero-Embargo Policy</a>
        </div>
      </div>
      <div class="footer-stewardship">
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


def count_core_lines(root: pathlib.Path) -> tuple[int, int]:
    files = sorted((root / "TimeScales").rglob("*.lean"))
    total = sum(len(f.read_text(encoding="utf-8").splitlines()) for f in files)
    root_file = root / "TimeScales.lean"
    if root_file.exists():
        total += len(root_file.read_text(encoding="utf-8").splitlines())
    return len(files), total


def build_index(
    papers: list[dict[str, Any]],
    notes: list[dict[str, Any]],
    community: list[dict[str, Any]],
    num_modules: int,
    core_lines: int,
) -> str:
    rows = []
    for mod, sec, desc, _ in BP_MODULES:
        kind = "tree" if mod.endswith("/") else "blob"
        mod_url = f"{GITHUB_REPO_URL}/{kind}/main/{mod.rstrip('/')}"
        rows.append(
            f"""<tr>
          <th><a href="{esc(mod_url)}"><code>{esc(mod)}</code></a></th>
          <td data-label="Bohner &amp; Peterson">{esc(sec)}</td>
          <td data-label="Verified Contents">{esc(desc)}</td>
          <td data-label="Status"><span class="badge badge-ok">0 sorrys</span></td>
        </tr>"""
        )
    table_rows = "\n        ".join(rows)

    featured_note = ""
    if papers:
        p0 = papers[0]
        featured_note = f"""
<section class="callout callout-ok" aria-labelledby="featured-paper-heading">
  <span class="eyebrow">Flagship Formalized Paper · {esc(p0['id'])}</span>
  <h2 id="featured-paper-heading" style="margin-block-start: 0.25rem;">{esc(p0['title'])}</h2>
  <p><strong>{esc(', '.join(p0['authors']))}</strong> · {esc(p0.get('venue', ''))}</p>
  <p>{esc(p0.get('summary', ''))}</p>
  <p><strong>Formalization highlight:</strong> Machine verification in Lean 4 confirmed every main theorem with zero <code>sorry</code>s and caught a subtle modular-arithmetic oversight in Proposition 4.2 (a self-contained motivational aside) on nonuniform scales like $\\mathbb{{T}}_{{1,4,4}}$, while verifying that all downstream results (Definitions 4.3 &amp; 4.7, Propositions 4.4–4.8) hold intact.</p>
  <div class="cta-row">
    <a class="btn btn-primary btn-sm" href="archive.html#{esc(p0['id'])}">Read Full Entry &amp; BibTeX</a>
    <a class="btn btn-sm" href="{esc(p0['blueprint_url'])}">Paper Blueprint ↗</a>
    <a class="btn btn-sm" href="{esc(p0['repo_url'])}">GitHub Repository ↗</a>
  </div>
</section>"""

    body = f"""
<section class="hero">
  <span class="eyebrow">Lean 4 + Mathlib · Machine-Verified Dynamic Equations</span>
  <h1>Dynamic Equations on Time Scales, Verified from First Principles</h1>
  <p class="lead">
    The <strong>Archive of Formalized Time Scales (AFTS)</strong> pairs a canonical, versioned Lean 4
    formalization of Bohner &amp; Peterson's <em>Dynamic Equations on Time Scales</em> (Chapters 1–8)
    with a community overlay archive of machine-verified research papers, short verified notes with citable
    DOIs, interactive dependency blueprints, and zero-install browser sandboxes.
  </p>
  <div class="cta-row">
    <a class="btn btn-primary" href="blueprint/">Explore Interactive Blueprint</a>
    <a class="btn" href="docs/">Search API Docs</a>
    <a class="btn" href="archive.html">Browse Paper Archive</a>
    <a class="btn" href="playground.html">Try in Browser</a>
  </div>
</section>

<section class="grid-3" aria-label="Project metrics">
  <div class="card">
    <div class="stat-value">{core_lines:,}</div>
    <div class="stat-label">Verified lines in core <code>TimeScales</code> ({num_modules} modules, 0 <code>sorry</code>s)</div>
  </div>
  <div class="card">
    <div class="stat-value">{len(papers) + len(notes)}</div>
    <div class="stat-label">Machine-verified entries archived in AFTS: {len(papers)} paper(s) (<code>papers.yml</code>) and {len(notes)} note(s) (<code>notes.yml</code>)</div>
  </div>
  <div class="card">
    <div class="stat-value">{len(community)}</div>
    <div class="stat-label">Active opt-in community project(s) tagged <code>timescales-lean</code></div>
  </div>
</section>

<h2>Why Formalize Time Scales in Lean 4?</h2>
<div class="grid-2">
  <article class="card">
    <h3>Eliminating Case-Explosion &amp; Boundary Pitfalls</h3>
    <p>
      Time scales unify continuous differential equations (ℝ), discrete difference equations (ℤ, hℤ),
      quantum calculus (q<sup>ℕ₀</sup>), and hybrid domains under a single theory. In hand-written proofs,
      subtle edge cases — left-scattered maxima (𝕋<sup>κ</sup>), right-dense vs. right-scattered jumps,
      regressivity poles 1 + μ(t)p(t) = 0, and branch-cut wrapping — are notoriously easy to miss.
      Lean 4's kernel checks every case exhaustively down to standard axioms.
    </p>
  </article>
  <article class="card">
    <h3>Three-Tier Ecosystem Built for Researchers</h3>
    <p>
      <strong>Tier 1 (<code>timescales-lean/TimeScales</code>)</strong> packages Chapters 1–8 of Bohner &amp; Peterson
      as a clean Lake dependency. <strong>Tier 2</strong> lets individual research papers live in their own
      author-owned repositories importing <code>TimeScales</code>, with interactive <code>leanblueprint</code>
      dependency graphs and automated CI verification. <strong>Tier 3</strong> archives short verified notes
      that fill a gap in, or correct, the book, each with a human-readable PDF and a citable Zenodo DOI —
      all with zero copyright transfer and zero journal embargo.
    </p>
  </article>
</div>

{featured_note}

<h2 id="bp-table-heading">Bohner &amp; Peterson Cross-Reference (Chapters 1–8)</h2>
<p class="lead">
  Every definition and theorem below is compiled with 0 <code>sorry</code>s and audited against
  <code>[propext, Classical.choice, Quot.sound]</code>. All eight chapters are covered. The
  remaining gaps are the existence half of Theorem 3.4, Theorem 6.47 and the Schauder-based
  existence results of §6.6, and Reid's roundabout Theorem 7.43, which the book states without proof
  and which is formalized in the Tier 3 note <a href="archive.html#AFTS-N-2026-001">AFTS-N-2026-001</a>. Routine numerical examples and exercises are
  omitted; <code>FORMALIZATION_NOTES.md</code> lists every gap and every deviation from the printed
  text, and the <a href="blueprint/">interactive blueprint</a> links each result to its Lean proof.
</p>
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
    <tbody>
      {table_rows}
    </tbody>
  </table>
</div>

<h2>Governance at a Glance</h2>
<div class="grid-2">
  <div class="callout callout-warn">
    <h3>Verification Scope &amp; Non-Endorsement</h3>
    <p>
      AFTS certifies only clean Lean 4 compilation (<code>0 sorry</code>s, standard axioms) at the
      recorded Git commit. It is <strong>not</strong> peer review or mathematical endorsement; readers
      should always inspect each paper's <code>leanblueprint</code> to compare formal statements against prose.
    </p>
    <a href="policies.html#verification-scope">Read full disclaimer →</a>
  </div>
  <div class="callout">
    <h3>Zero Copyright Claim &amp; Zero Embargo</h3>
    <p>
      Authors keep 100% copyright over code and exposition and face zero restrictions on publishing
      prose papers in traditional journals or on arXiv before, during, or after archiving in AFTS.
    </p>
    <a href="policies.html#copyright-policy">Read full open-archiving policy →</a>
  </div>
</div>
"""
    return render_layout(
        title="Home",
        description="Core Lean 4 library for Bohner & Peterson's Dynamic Equations on Time Scales and the Archive of Formalized Time Scales (AFTS).",
        current_page="index.html",
        body_html=body,
    )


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
    doi = str(n.get("doi", ""))
    if doi and doi != "pending" and not doi.startswith("10.5072/"):
        lines.append(f"  doi          = {{{doi}}},")
        lines.append(f"  url          = {{https://doi.org/{doi}}},")
    lines.append(f"  note         = {{Lean 4 formalization: {n['repo_url']}}}")
    lines.append("}")
    return "\n".join(lines)


def build_note_cards(notes: list[dict[str, Any]]) -> str:
    cards = []
    for idx, n in enumerate(notes):
        nid = n["id"]
        repo_url = str(n["repo_url"]).rstrip("/")
        commit = str(n.get("commit", ""))
        pdf_url = f"{repo_url}/blob/{commit}/{n['pdf_path']}"
        doi = str(n.get("doi", "pending"))
        if doi.startswith("10.5072/"):
            # Test DOI from sandbox.zenodo.org: it does not resolve at doi.org.
            sandbox_url = f"https://sandbox.zenodo.org/records/{n.get('zenodo_id', '')}"
            doi_badge = f'<a class="badge" href="{esc(sandbox_url)}">Test DOI (Zenodo sandbox)</a>'
            doi_btn = f'<a class="btn btn-primary btn-sm" href="{esc(sandbox_url)}">Read PDF (Zenodo sandbox) ↗</a>'
            pdf_btn = f'<a class="btn btn-sm" href="{esc(pdf_url)}">PDF on GitHub ↗</a>'
        elif doi and doi != "pending":
            doi_badge = f'<a class="badge badge-ok" href="https://doi.org/{esc(doi)}">DOI {esc(doi)}</a>'
            doi_btn = f'<a class="btn btn-primary btn-sm" href="https://doi.org/{esc(doi)}">Read PDF (DOI) ↗</a>'
            pdf_btn = f'<a class="btn btn-sm" href="{esc(pdf_url)}">PDF on GitHub ↗</a>'
        else:
            doi_badge = '<span class="badge">DOI pending</span>'
            doi_btn = ""
            pdf_btn = f'<a class="btn btn-primary btn-sm" href="{esc(pdf_url)}">Read PDF ↗</a>'
        bp_btn = (
            f'<a class="btn btn-sm" href="{esc(n["blueprint_url"])}">Blueprint ↗</a>'
            if n.get("blueprint_url")
            else ""
        )
        cards.append(
            f"""
<article class="card" id="{esc(nid)}" style="margin-block-end: 1.5rem;">
  <div class="badge-row">
    <span class="badge badge-brand">{esc(nid)}</span>
    <span class="badge badge-ok">{esc(n.get('status', 'verified')).upper()}</span>
    <span class="badge">{esc(NOTE_KIND_LABELS.get(str(n.get('kind')), str(n.get('kind', ''))))}: B&amp;P {esc(n.get('bp_reference', ''))}</span>
    {doi_badge}
    <span class="badge">Lean {esc(n.get('lean_version', 'v4.36.0'))}</span>
    <span class="badge">Code: {esc(n.get('code_license', 'Apache-2.0'))}</span>
    <span class="badge">Text: {esc(n.get('text_license', 'CC-BY-4.0'))}</span>
  </div>
  <h3 style="margin-block: 0.25rem 0.35rem;">{esc(n['title'])}</h3>
  <p style="margin-block: 0 0.75rem; color: var(--muted);"><strong>{esc(', '.join(n.get('authors', [])))}</strong> · {esc(n.get('year', ''))}</p>
  <p>{esc(n.get('abstract', ''))}</p>
  <div class="callout callout-ok" style="margin-block: 0.9rem;">
    <strong>Formalization Notes:</strong> {esc(n.get('notes', ''))}
  </div>
  <p style="font-size: 0.9rem; color: var(--muted);">Pinned commit: <code>{esc(commit[:10])}</code></p>
  <div class="cta-row" style="margin-block-end: 0.9rem;">
    {doi_btn}
    {pdf_btn}
    <a class="btn btn-sm" href="{esc(repo_url)}/tree/{esc(commit)}">Lean Repository ↗</a>
    {bp_btn}
  </div>
  {render_copyable_code(f"note-bib-{idx}", note_bibtex(n), f"BibTeX for {nid}")}
</article>"""
        )
    return "".join(cards)


def build_archive(
    papers: list[dict[str, Any]], notes: list[dict[str, Any]], community_data: dict[str, Any]
) -> str:
    paper_cards = []
    for idx, p in enumerate(papers):
        pid = p["id"]
        authors = ", ".join(p.get("authors", []))
        commit_raw = str(p.get("commit", ""))
        commit_short = commit_raw[:10] if len(commit_raw) > 12 else commit_raw
        bib = p.get("bibtex", "").strip()
        bib_html = render_copyable_code(f"bib-{idx}", bib, f"BibTeX for {pid}") if bib else ""
        docs_btn = (
            f'<a class="btn btn-sm" href="{esc(p["docs_url"])}">API Docs ↗</a>'
            if p.get("docs_url")
            else ""
        )
        paper_cards.append(
            f"""
<article class="card" id="{esc(pid)}" style="margin-block-end: 1.5rem;">
  <div class="badge-row">
    <span class="badge badge-brand">{esc(pid)}</span>
    <span class="badge badge-ok">{esc(p.get('status', 'verified')).upper()}</span>
    <span class="badge">Lean {esc(p.get('lean_version', 'v4.36.0'))}</span>
    <span class="badge">TimeScales v{esc(p.get('timescales_version', '0.1.0'))}</span>
    <span class="badge">Code: {esc(p.get('code_license', 'Apache-2.0'))}</span>
    <span class="badge">Text: {esc(p.get('text_license', 'CC-BY-4.0'))}</span>
  </div>
  <h2 style="margin-block: 0.25rem 0.35rem;">{esc(p['title'])}</h2>
  <p style="margin-block: 0 0.75rem; color: var(--muted);">
    <strong>{esc(authors)}</strong> · {esc(p.get('venue', ''))}
  </p>
  <p>{esc(p.get('summary', ''))}</p>
  <div class="callout callout-ok" style="margin-block: 0.9rem;">
    <strong>Verification &amp; Formalization Notes:</strong> {esc(p.get('notes', ''))}
  </div>
  <p style="font-size: 0.9rem; color: var(--muted);">
    Pinned commit: <code>{esc(commit_short)}</code> · DOI: <code>{esc(p.get('doi', 'TBD'))}</code>
  </p>
  <div class="cta-row" style="margin-block-end: 0.9rem;">
    <a class="btn btn-primary btn-sm" href="{esc(p['blueprint_url'])}">Interactive Blueprint ↗</a>
    {docs_btn}
    <a class="btn btn-sm" href="{esc(p['repo_url'])}">Formalization Repo ↗</a>
    <a class="btn btn-sm" href="{esc(p['paper_url'])}">Published Paper ↗</a>
  </div>
  {bib_html}
</article>"""
        )

    projects = community_data.get("projects", [])
    updated = community_data.get("updated_at", "")
    if projects:
        proj_cards = []
        for proj in projects:
            proj_cards.append(
                f"""
<article class="card">
  <div class="badge-row">
    <span class="badge">★ {esc(proj.get('stars', 0))}</span>
    <span class="badge">{esc(proj.get('license', 'Unspecified'))}</span>
  </div>
  <h3 style="margin-block-start: 0.2rem;"><a href="{esc(proj['html_url'])}">{esc(proj['full_name'])}</a></h3>
  <p>{esc(proj.get('description', ''))}</p>
  <p style="font-size: 0.85rem; color: var(--muted);">Last updated: <code>{esc(str(proj.get('updated_at', ''))[:10])}</code></p>
</article>"""
            )
        community_html = f'<div class="grid-2">{"".join(proj_cards)}</div>'
    else:
        community_html = """
<div class="card card-muted">
  <h3>No unarchived opt-in projects yet — be the first!</h3>
  <p>
    Our daily GitHub Action automatically discovers public repositories tagged with the GitHub topic
    <code>timescales-lean</code> (excluding entries already archived above). Add the topic to your
    work-in-progress Lean 4 time-scales repository to appear here automatically — no PR required.
  </p>
  <a class="btn btn-sm" href="contribute.html">See how to start a project →</a>
</div>"""

    body = f"""
<section class="hero">
  <span class="eyebrow">Machine-Refereed Overlay Archive</span>
  <h1>Archive of Formalized Time Scales</h1>
  <p class="lead">
    Every archived paper and note below imports the canonical <code>timescales-lean/TimeScales</code>
    library and passed our automated CI gate (<code>lake build</code>, 0 <code>sorry</code>s, standard
    axioms only). Authors retain 100% copyright and face zero publication embargo.
  </p>
  <div class="cta-row">
    <a class="btn btn-primary" href="{esc(ISSUE_SUBMIT_URL)}">Submit a Formalized Paper</a>
    <a class="btn" href="{esc(NOTE_SUBMIT_URL)}">Submit a Verified Note</a>
    <a class="btn" href="policies.html">Verification Scope &amp; Policies</a>
  </div>
</section>

<h2>Tier 2: Archived Paper Formalizations ({len(papers)})</h2>
{"".join(paper_cards)}

<h2 id="notes">Tier 3: Verified Notes ({len(notes)})</h2>
<p class="lead">
  Short, Lean-verified notes that fill a gap in Bohner &amp; Peterson, correct existing material, or
  record a small new result. Each note lives in its own repository with a human-readable PDF, which
  AFTS deposits on Zenodo with a citable DOI once the note passes verification.
</p>
{build_note_cards(notes) if notes else '<div class="card card-muted"><p>No notes yet.</p></div>'}

<h2>Active Community Projects (Opt-In Feed)</h2>
<p class="lead">
  Automatically refreshed daily from public GitHub repositories carrying the opt-in topic
  <code>timescales-lean</code> (last synced: <code>{esc(updated)}</code>).
  Community projects are listed for discovery and have not necessarily completed the AFTS verification gate.
</p>
{community_html}
"""
    return render_layout(
        title="Archive",
        description="Browse machine-verified Lean 4 papers in the Archive of Formalized Time Scales and active community projects.",
        current_page="archive.html",
        body_html=body,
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
<article class="card" style="margin-block-end: 1.25rem;">
  <div class="badge-row">
    <span class="badge badge-brand"><code>examples/live/{esc(fname)}</code></span>
    <span class="badge badge-ok">{esc(tag)}</span>
  </div>
  <h3 style="margin-block-start: 0.25rem;">{esc(title)}</h3>
  <p>{esc(desc)}</p>
  <div class="cta-row" style="margin-block-end: 0.85rem;">
    <a class="btn btn-primary btn-sm" href="{esc(live_url)}" target="_blank" rel="noopener">Try in Lean 4 Web ↗</a>
    <a class="btn btn-sm" href="{esc(code_url)}" target="_blank" rel="noopener">Open Inline Snapshot ↗</a>
    <a class="btn btn-sm" href="{esc(GITHUB_REPO_URL)}/blob/main/examples/live/{esc(fname)}">View Source ↗</a>
  </div>
  {render_copyable_code(f"sandbox-{idx}", preview_lines, title)}
</article>"""
        )

    body = f"""
<section class="hero">
  <span class="eyebrow">Zero Local Install Required</span>
  <h1>Interactive Time Scales Playground</h1>
  <p class="lead">
    Explore jump operators, graininess, regressivity boundaries, and generalized exponentials
    interactively in the browser, or launch self-contained Lean 4 proofs on <code>live.lean-lang.org</code>
    in seconds.
  </p>
</section>

<h2>1. Jump Operator &amp; Graininess Explorer</h2>
<section class="widget-card" id="jump-explorer" aria-labelledby="jump-explorer-title">
  <h3 id="jump-explorer-title" style="margin-block-start: 0;">Scrub or click any point <em>t</em> ∈ 𝕋</h3>
  <p data-role="subtitle" style="margin-block: 0; color: var(--muted);"></p>
  <div class="widget-controls">
    <div class="control-group">
      <label for="jump-scale">Time scale 𝕋</label>
      <select id="jump-scale" data-role="scale">
        <option value="hybrid" selected>Hybrid: [0,1] ∪ [2,3] ∪ {{4, 4.5, 5}}</option>
        <option value="reals">Continuous: ℝ</option>
        <option value="hZ">Uniform lattice: hℤ</option>
        <option value="qN">Quantum scale: q^ℕ₀</option>
        <option value="cantor">Finite Cantor set: C₃</option>
      </select>
    </div>
    <div class="control-group" data-role="param-wrap" hidden>
      <label for="jump-param"><span data-role="param-label">Step h</span>: <output data-role="param-out">0.75</output></label>
      <input id="jump-param" type="range" data-role="param" min="0.25" max="2.0" step="0.05" value="0.75">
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
  <p data-role="formula" style="margin-block: 0; color: var(--muted); font-family: ui-monospace, monospace; font-size: 0.9rem;"></p>
  <div class="widget-controls">
    <div class="control-group">
      <label for="exp-scale">Time scale 𝕋</label>
      <select id="exp-scale" data-role="scale">
        <option value="hZ" selected>Uniform lattice: hℤ</option>
        <option value="reals">Continuous: ℝ</option>
        <option value="qN">Quantum scale: q^ℕ₀</option>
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
{"".join(sandbox_cards)}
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
    lake_snippet = """[[require]]
name = "TimeScales"
git = "https://github.com/timescales-lean/TimeScales.git"
rev = "main"
"""
    body = f"""
<section class="hero">
  <span class="eyebrow">Join the Community</span>
  <h1>Contribute &amp; Archive Your Work</h1>
  <p class="lead">
    Whether you want to extend the core library, archive a newly formalized research paper with an
    interactive dependency graph, or publish a short verified note with a citable DOI, getting started
    takes minutes.
  </p>
  <div class="cta-row">
    <a class="btn btn-primary" href="{esc(ISSUE_SUBMIT_URL)}">Submit a Paper via Issue Form</a>
    <a class="btn" href="{esc(NOTE_SUBMIT_URL)}">Submit a Verified Note</a>
    <a class="btn" href="{esc(GITHUB_REPO_URL)}/tree/main/template">Browse Starter Template ↗</a>
    <a class="btn" href="blueprint/">Inspect Open Roadmap Nodes</a>
  </div>
</section>

<h2>Tier 1: Extending the Core <code>TimeScales</code> Library</h2>
<div class="card">
  <ol>
    <li>Open the <a href="blueprint/">Interactive Blueprint</a> and look for unproved (non-green) Chapter 3–8 roadmap nodes (Wronskian, Abel's formula, Sturm–Liouville, matrix exponential, nabla calculus, Laplace transform).</li>
    <li>Fork <a href="{esc(GITHUB_REPO_URL)}"><code>{esc(ORG)}/{esc(REPO)}</code></a> and run <code>lake exe cache get &amp;&amp; lake build</code>.</li>
    <li>Add your formalization following Mathlib style (<code>weak.linter.mathlibStandardSet = true</code>, 0 <code>sorry</code>s, standard axioms only), mark the node with <code>\\lean{{...}}\\leanok</code> in <code>blueprint/src/</code>, and open a PR.</li>
  </ol>
</div>

<h2>Tier 2: Formalizing &amp; Archiving an Individual Research Paper</h2>
<div class="card">
  <ol>
    <li>Copy <a href="{esc(GITHUB_REPO_URL)}/tree/main/template"><code>template/</code></a> into a new public GitHub repository under your own account or lab organization.</li>
    <li>Depend on the canonical <code>TimeScales</code> library in your <code>lakefile.toml</code>:
      {render_copyable_code("contrib-lake", lake_snippet, "lakefile.toml TimeScales dependency")}
    </li>
    <li><strong>Opt-in discovery while in progress:</strong> add the GitHub repository topic <code>timescales-lean</code> to appear automatically in the <a href="archive.html">Active Community Projects</a> feed.</li>
    <li>Enable <strong>Settings → Pages → GitHub Actions</strong> so pushes publish your <code>/blueprint/</code> and <code>/docs/</code>.</li>
    <li>When ready to archive, open a <a href="{esc(ISSUE_SUBMIT_URL)}">Submission Issue</a> (or PR adding an entry to <code>papers.yml</code>) with your pinned Git commit SHA.</li>
  </ol>
</div>

<h2>Tier 3: Publishing a Verified Note with a DOI</h2>
<div class="card">
  <p>
    A Tier 3 note is a short contribution that does not warrant a standalone research paper: it proves
    a result Bohner &amp; Peterson state without proof, corrects a statement or hypothesis in Chapters 1–8,
    or records a small extension. Notes are verified like papers but are never merged into the core
    library.
  </p>
  <ol>
    <li>Create a public GitHub repository that depends on <code>TimeScales</code> (the same <code>lakefile.toml</code> snippet as above) and holds your Lean files, a <code>scripts/audit_axioms.lean</code>, and the note as a PDF with its LaTeX source (for example <code>paper/note.pdf</code>). <a href="{esc(GITHUB_REPO_URL)}/tree/main/template-note"><code>template-note/</code></a> has a starter layout.</li>
    <li>Open a <a href="{esc(NOTE_SUBMIT_URL)}">Note Submission Issue</a>, or a PR adding an entry with <code>doi: pending</code> to <code>notes.yml</code>, with the full commit SHA whose PDF should be deposited.</li>
    <li>The verification gate builds the repository at that commit and checks the PDF. Once a maintainer merges the PR, a workflow deposits the PDF on Zenodo under your name and license, publishes it, and writes the DOI back to <code>notes.yml</code>; the note then appears with its DOI on the <a href="archive.html#notes">Archive</a>.</li>
    <li>To revise a note, open a PR changing its <code>commit</code>. The new PDF becomes a new version of the same Zenodo record, and earlier versions stay citable.</li>
  </ol>
</div>

<h2>What Our Automated CI Verification Gate Checks</h2>
<div class="card">
  <p>On every pull request modifying <code>papers.yml</code> or <code>notes.yml</code>, <code>.github/workflows/verify-submission.yml</code> runs automatically and posts a public verification summary verifying:</p>
  <ul>
    <li>Valid metadata schema in <code>papers.yml</code> / <code>notes.yml</code> (pinned commit SHA, open licenses, URLs).</li>
    <li>Clean checkout of <code>repo_url</code> at exact <code>commit</code>.</li>
    <li>Explicit dependency on canonical <code>{esc(ORG)}/{esc(REPO)}</code>.</li>
    <li>Clean <code>lake exe cache get &amp;&amp; lake build</code> with exit code 0.</li>
    <li>Zero <code>sorry</code>, zero <code>admit</code>, zero custom <code>axiom</code> declarations, and standard axioms only (<code>[propext, Classical.choice, Quot.sound]</code>).</li>
    <li>Papers: reachable <code>blueprint_url</code> returning HTTP 200. Notes: a PDF file at <code>pdf_path</code> in the pinned commit.</li>
  </ul>
</div>
"""
    return render_layout(
        title="Contribute",
        description="Starter template, opt-in topic discovery, and automated CI submission instructions for AFTS.",
        current_page="contribute.html",
        body_html=body,
    )


def build_policies() -> str:
    body = f"""
<section class="hero">
  <span class="eyebrow">Transparent Governance</span>
  <h1>Policies, Scope &amp; Author Rights</h1>
  <p class="lead">
    AFTS is designed to make formal verification frictionless for working mathematicians — with clear
    boundaries on what automated verification guarantees and absolute protection of authors' rights.
  </p>
</section>

<section class="callout callout-warn" id="verification-scope" aria-labelledby="h-scope">
  <h2 id="h-scope" style="margin-block-start: 0.2rem;">1. Verification Scope &amp; Non-Endorsement Disclaimer</h2>
  <p>
    Listing a paper as <strong>Verified</strong> in the Archive of Formalized Time Scales certifies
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
  <h2 id="h-copyright" style="margin-block-start: 0.2rem;">2. Zero Copyright Claim &amp; Zero Publication Embargo Policy</h2>
  <ul>
    <li><strong>100% Author Copyright:</strong> AFTS is a lightweight metadata overlay archive (<code>papers.yml</code>, <code>notes.yml</code>) linking to author-controlled repositories. AFTS claims <strong>zero copyright</strong> and requests no copyright transfer or exclusive license over your code, blueprint, or manuscript.</li>
    <li><strong>Zero Embargo:</strong> Archiving a Lean formalization in AFTS imposes <strong>zero restrictions</strong> on submitting, revising, preprinting (e.g., arXiv), or publishing prose versions in traditional peer-reviewed journals before, during, or after archiving here.</li>
    <li><strong>Recommended Licenses:</strong> To maximize reuse across the Lean / Mathlib ecosystem, we recommend <code>Apache-2.0</code> for Lean source code and <code>CC-BY-4.0</code> for blueprint LaTeX exposition (other OSI-approved / Creative Commons licenses are welcome).</li>
  </ul>
</section>

<section class="callout" id="notes-doi-policy" aria-labelledby="h-notes">
  <h2 id="h-notes" style="margin-block-start: 0.2rem;">3. Tier 3 Notes &amp; DOIs</h2>
  <ul>
    <li><strong>What is deposited:</strong> after a note passes verification and its PR is merged, AFTS deposits the PDF at the pinned commit on Zenodo, listing the note's authors as creators and recording the license chosen by the authors (we recommend <code>CC-BY-4.0</code>). The Zenodo record links back to the Lean repository at that commit.</li>
    <li><strong>Copyright:</strong> as for papers, authors keep 100% copyright. The deposit is made under the open license the authors choose; AFTS acquires no other rights.</li>
    <li><strong>Permanence:</strong> DOIs are permanent and published Zenodo records cannot be deleted. Revisions are published as new versions of the same record, and every version stays citable.</li>
    <li><strong>Scope:</strong> a DOI makes a note citable; it is not peer review. The verification scope and non-endorsement disclaimer above apply to notes in full.</li>
  </ul>
</section>

<section class="callout" id="optin-policy" aria-labelledby="h-optin">
  <h2 id="h-optin" style="margin-block-start: 0.2rem;">4. Opt-In Community Discovery Policy</h2>
  <p>
    The <strong>Active Community Projects</strong> feed on the <a href="archive.html">Archive</a> page
    is strictly opt-in. Our daily workflow only queries public GitHub repositories whose owners have
    explicitly added the topic <code>timescales-lean</code>. Removing that topic from your GitHub
    repository removes your project from the feed automatically on the next daily sync.
  </p>
</section>

<section class="callout" id="domain-stewardship" aria-labelledby="h-stewardship">
  <h2 id="h-stewardship" style="margin-block-start: 0.2rem;">5. Domain Stewardship &amp; History</h2>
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
        "archive.html": build_archive(papers, notes, community_data),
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
