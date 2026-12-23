/**
 * Interactive Generalized Exponential e_p(t, t₀) Plotter
 * Visualizes y^Δ = p y, y(t₀) = 1 across ℝ, hℤ, q^{ℕ₀}, ℙ_{1,1}, and 𝕋_{1,2},
 * highlighting the regressivity boundary 1 + μ(t)p = 0 and sign-alternating regime 1 + μ(t)p < 0.
 */

const SVG_NS = "http://www.w3.org/2000/svg";

function svgEl(tag, attrs = {}, text = "") {
  const el = document.createElementNS(SVG_NS, tag);
  for (const [k, v] of Object.entries(attrs)) {
    el.setAttribute(k, String(v));
  }
  if (text) el.textContent = text;
  return el;
}

function fmt(x) {
  if (Math.abs(x) < 1e-9) return "0";
  return Number(x.toFixed(3)).toString();
}

/**
 * Compute exact segments & discrete points of e_p(t, t₀) on [tMin, tMax].
 * Returns:
 *   domain: [tMin, tMax]
 *   t0: number
 *   curves: Array<Array<[t, y]>> (continuous smooth arcs)
 *   jumps: Array<{ t1, y1, t2, y2, factor, mu }> (right-scattered jump transitions)
 *   points: Array<[t, y]> (markers on T)
 *   mus: Array<number> (positive graininesses encountered on the plotted domain)
 *   formula: string
 */
function computeExponential(kind, p, param) {
  if (kind === "reals") {
    const pts = [];
    for (let i = 0; i <= 120; i++) {
      const t = (i / 120) * 5;
      pts.push([t, Math.exp(p * t)]);
    }
    return {
      domain: [0, 5],
      t0: 0,
      curves: [pts],
      jumps: [],
      points: [[0, 1]],
      mus: [],
      formula: "eₚ(t, 0) = exp(p · t)  (always positively regressive, μ ≡ 0)",
    };
  }

  if (kind === "hZ") {
    const h = param;
    const factor = 1 + h * p;
    const points = [];
    const jumps = [];
    let y = 1;
    let k = 0;
    while (k * h <= 5 + 1e-9 && k < 50) {
      const t = k * h;
      points.push([t, y]);
      const tNext = (k + 1) * h;
      const yNext = y * factor;
      if (tNext <= 5 + 1e-9) {
        jumps.push({ t1: t, y1: y, t2: tNext, y2: yNext, factor, mu: h });
      }
      y = yNext;
      k += 1;
    }
    return {
      domain: [0, 5],
      t0: 0,
      curves: [],
      jumps,
      points,
      mus: [h],
      formula: `eₚ(k·h, 0) = (1 + ${fmt(h)}·p)^k   [pole at p = ${fmt(-1 / h)}]`,
    };
  }

  if (kind === "qN") {
    const q = param;
    const points = [];
    const jumps = [];
    const mus = [];
    let t = 1;
    let y = 1;
    while (t <= 5.5 + 1e-9 && points.length < 30) {
      points.push([t, y]);
      const tNext = t * q;
      const mu = tNext - t;
      const factor = 1 + mu * p;
      if (tNext <= 5.5 + 1e-9) {
        mus.push(mu);
        const yNext = y * factor;
        jumps.push({ t1: t, y1: y, t2: tNext, y2: yNext, factor, mu });
        y = yNext;
      }
      t = tNext;
    }
    return {
      domain: [0.8, 5.5],
      t0: 1,
      curves: [],
      jumps,
      points,
      mus,
      formula: `eₚ(qⁿ⁺¹, 1) = (1 + (q−1)qⁿ p)·eₚ(qⁿ, 1)  with q = ${fmt(q)}`,
    };
  }

  if (kind === "P11") {
    // ℙ_{1,1} = [0,1] ∪ [2,3] ∪ [4,5]: continuous length 1, jump length 1
    const curves = [];
    const jumps = [];
    const points = [];
    const factor = 1 + p;
    let yStart = 1;
    for (let k = 0; k < 3; k++) {
      const a = 2 * k;
      const b = 2 * k + 1;
      const arc = [];
      for (let i = 0; i <= 30; i++) {
        const s = i / 30;
        arc.push([a + s, yStart * Math.exp(p * s)]);
      }
      curves.push(arc);
      const yEnd = yStart * Math.exp(p);
      points.push([a, yStart], [b, yEnd]);
      if (k < 2) {
        const yNext = yEnd * factor;
        jumps.push({ t1: b, y1: yEnd, t2: b + 1, y2: yNext, factor, mu: 1 });
        yStart = yNext;
      }
    }
    return {
      domain: [0, 5],
      t0: 0,
      curves,
      jumps,
      points,
      mus: [1],
      formula: "ℙ₁,₁ = [0,1] ∪ [2,3] ∪ [4,5]: exp(p·Δt) on intervals, ×(1 + p) across jumps",
    };
  }

  // Discrete periodic 𝕋_{1,2}: graininesses alternating 1, 2
  const steps = [1, 2, 1, 2];
  const points = [[0, 1]];
  const jumps = [];
  const mus = [1, 2];
  let t = 0;
  let y = 1;
  for (const mu of steps) {
    const factor = 1 + mu * p;
    const tNext = t + mu;
    const yNext = y * factor;
    jumps.push({ t1: t, y1: y, t2: tNext, y2: yNext, factor, mu });
    points.push([tNext, yNext]);
    t = tNext;
    y = yNext;
  }
  return {
    domain: [0, 6],
    t0: 0,
    curves: [],
    jumps,
    points,
    mus,
    formula: "𝕋₁,₂: alternating ×(1 + p) and ×(1 + 2p)  [poles at p = −0.5, −1]",
  };
}

export function initExpPlotter(container) {
  if (!container) return;

  const scaleSelect = container.querySelector('[data-role="scale"]');
  const paramWrap = container.querySelector('[data-role="param-wrap"]');
  const paramLabel = container.querySelector('[data-role="param-label"]');
  const paramInput = container.querySelector('[data-role="param"]');
  const paramOut = container.querySelector('[data-role="param-out"]');
  const pSlider = container.querySelector('[data-role="p-slider"]');
  const pOut = container.querySelector('[data-role="p-out"]');
  const statusBanner = container.querySelector('[data-role="status"]');
  const formulaEl = container.querySelector('[data-role="formula"]');
  const svg = container.querySelector('[data-role="svg"]');
  const presetBtns = container.querySelectorAll("[data-preset-p]");

  const state = {
    kind: scaleSelect.value || "hZ",
    h: 1.0,
    q: 1.35,
    p: -0.6,
  };

  function currentParam() {
    return state.kind === "hZ" ? state.h : state.kind === "qN" ? state.q : 1;
  }

  function syncParamControl() {
    if (state.kind === "hZ") {
      paramWrap.hidden = false;
      paramInput.disabled = false;
      paramLabel.textContent = "Step size h";
      paramInput.min = "0.5";
      paramInput.max = "2.0";
      paramInput.step = "0.1";
      paramInput.value = String(state.h);
      paramOut.textContent = fmt(state.h);
    } else if (state.kind === "qN") {
      paramWrap.hidden = false;
      paramInput.disabled = false;
      paramLabel.textContent = "Ratio q";
      paramInput.min = "1.2";
      paramInput.max = "1.8";
      paramInput.step = "0.05";
      paramInput.value = String(state.q);
      paramOut.textContent = fmt(state.q);
    } else {
      paramWrap.hidden = true;
      paramInput.disabled = true;
    }

    for (const btn of presetBtns) {
      const raw = btn.getAttribute("data-preset-p");
      if (raw === "pole" || raw === "alt") {
        const noPoles = state.kind === "reals";
        btn.disabled = noPoles;
        btn.title = noPoles ? "ℝ has μ ≡ 0 and no regressivity pole" : "";
      }
    }
  }

  function render() {
    const data = computeExponential(state.kind, state.p, currentParam());
    pOut.textContent = fmt(state.p);
    formulaEl.textContent = data.formula;

    // Classify regressivity regime
    const factors = data.mus.map((mu) => ({ mu, val: 1 + mu * state.p }));
    const nearZero = factors.find((f) => Math.abs(f.val) < 0.025);
    const negFactors = factors.filter((f) => f.val < -0.025);

    if (nearZero) {
      statusBanner.dataset.regime = "singular";
      statusBanner.textContent =
        `Regressivity boundary! 1 + μ(t)p ≈ 0 at μ = ${fmt(nearZero.mu)} (p ≈ ${fmt(-1 / nearZero.mu)}): ` +
        `p ∉ ℛ, e_p collapses to 0 and loses invertibility.`;
    } else if (negFactors.length > 0) {
      statusBanner.dataset.regime = "alternating";
      const minF = Math.min(...negFactors.map((f) => f.val));
      statusBanner.textContent =
        `Sign-alternating regressive (p ∈ ℛ \\ ℛ⁺): min(1 + μ(t)p) = ${fmt(minF)} < 0 — ` +
        `dashed magenta jumps invert the sign of e_p(t, t₀).`;
    } else {
      statusBanner.dataset.regime = "positive";
      const minF = factors.length ? Math.min(...factors.map((f) => f.val)) : 1;
      statusBanner.textContent =
        `Positively regressive (p ∈ ℛ⁺): 1 + μ(t)p ≥ ${fmt(minF)} > 0 everywhere — ` +
        `Theorem 2.48 guarantees e_p(t, t₀) > 0 for all t ∈ 𝕋.`;
    }

    // Determine clamped Y-range so huge exponentials stay readable
    const allYs = [0, 1];
    for (const arc of data.curves) for (const [, y] of arc) allYs.push(y);
    for (const [, y] of data.points) allYs.push(y);
    const yClip = 8;
    const rawMin = Math.min(...allYs.map((y) => Math.max(-yClip, Math.min(yClip, y))));
    const rawMax = Math.max(...allYs.map((y) => Math.max(-yClip, Math.min(yClip, y))));
    const yMin = Math.min(-0.6, rawMin - 0.5);
    const yMax = Math.max(2.2, rawMax + 0.5);

    const W = 760;
    const H = 300;
    const padL = 54;
    const padR = 26;
    const padT = 24;
    const padB = 42;
    const [tMin, tMax] = data.domain;

    const xMap = (t) => padL + ((t - tMin) / (tMax - tMin)) * (W - padL - padR);
    const yMap = (y) => {
      const yc = Math.max(yMin, Math.min(yMax, y));
      return H - padB - ((yc - yMin) / (yMax - yMin)) * (H - padT - padB);
    };

    svg.setAttribute("viewBox", `0 0 ${W} ${H}`);
    svg.replaceChildren();

    // Horizontal grid lines + y-axis labels
    const yZero = yMap(0);
    const stepY = yMax - yMin > 8 ? 2 : 1;
    const startTick = Math.ceil(yMin / stepY) * stepY;
    for (let yv = startTick; yv <= yMax + 1e-6; yv += stepY) {
      const py = yMap(yv);
      svg.appendChild(
        svgEl("line", {
          x1: padL,
          y1: py,
          x2: W - padR,
          y2: py,
          class: Math.abs(yv) < 1e-6 ? "viz-axis" : "viz-grid",
        })
      );
      svg.appendChild(
        svgEl("text", { x: padL - 10, y: py + 4, "text-anchor": "end", class: "viz-label" }, fmt(yv))
      );
    }

    // Vertical axis at t = t0
    svg.appendChild(
      svgEl("line", { x1: xMap(data.t0), y1: padT, x2: xMap(data.t0), y2: H - padB, class: "viz-axis" })
    );

    // X ticks
    for (let tv = Math.ceil(tMin); tv <= Math.floor(tMax); tv++) {
      const px = xMap(tv);
      svg.appendChild(svgEl("line", { x1: px, y1: yZero - 4, x2: px, y2: yZero + 4, class: "viz-tick" }));
      svg.appendChild(
        svgEl("text", { x: px, y: H - padB + 22, "text-anchor": "middle", class: "viz-label" }, String(tv))
      );
    }

    // Continuous smooth arcs
    for (const arc of data.curves) {
      const d = arc
        .map(([t, y], i) => `${i === 0 ? "M" : "L"} ${xMap(t).toFixed(2)} ${yMap(y).toFixed(2)}`)
        .join(" ");
      svg.appendChild(svgEl("path", { d, fill: "none", class: "viz-exp-curve" }));
    }

    // Discrete jump transitions
    for (const j of data.jumps) {
      const cls =
        Math.abs(j.factor) < 0.025
          ? "viz-jump-singular"
          : j.factor < 0
            ? "viz-jump-neg"
            : "viz-jump-pos";
      svg.appendChild(
        svgEl("line", {
          x1: xMap(j.t1),
          y1: yMap(j.y1),
          x2: xMap(j.t2),
          y2: yMap(j.y2),
          class: cls,
        })
      );
    }

    // Points (t, e_p(t, t₀))
    for (const [t, y] of data.points) {
      const cls =
        Math.abs(y) < 1e-6 ? "viz-exp-dot-zero" : y < 0 ? "viz-exp-dot-neg" : "viz-exp-dot-pos";
      const dot = svgEl("circle", { cx: xMap(t), cy: yMap(y), r: 5.5, class: cls });
      dot.appendChild(svgEl("title", {}, `t = ${fmt(t)}, e_p(t, t₀) = ${fmt(y)}`));
      svg.appendChild(dot);
    }

    // Label initial point
    svg.appendChild(
      svgEl(
        "text",
        { x: xMap(data.t0) + 10, y: yMap(1) - 10, class: "viz-tag-t" },
        `e_p(${fmt(data.t0)}, ${fmt(data.t0)}) = 1`
      )
    );
  }

  scaleSelect.addEventListener("change", () => {
    state.kind = scaleSelect.value;
    syncParamControl();
    render();
  });

  paramInput.addEventListener("input", () => {
    const v = parseFloat(paramInput.value);
    if (state.kind === "hZ") state.h = v;
    if (state.kind === "qN") state.q = v;
    paramOut.textContent = fmt(v);
    render();
  });

  pSlider.addEventListener("input", () => {
    state.p = parseFloat(pSlider.value);
    render();
  });

  for (const btn of presetBtns) {
    btn.addEventListener("click", () => {
      const raw = btn.getAttribute("data-preset-p");
      let val = parseFloat(raw);
      if (raw === "pole") {
        val =
          state.kind === "hZ"
            ? -1 / state.h
            : state.kind === "qN"
              ? -1 / (state.q - 1)
              : state.kind === "T12"
                ? -0.5
                : -1.0;
        val = Math.max(-2, Math.min(2, val));
      } else if (raw === "alt") {
        val =
          state.kind === "hZ"
            ? Math.max(-2, -1 / state.h - 0.55)
            : state.kind === "qN"
              ? Math.max(-2, -1 / (state.q - 1) - 0.35)
              : -1.5;
      }
      state.p = Number(val.toFixed(2));
      pSlider.value = String(state.p);
      render();
    });
  }

  syncParamControl();
  render();
}
