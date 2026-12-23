/**
 * Interactive Time-Scale Jump Operator & Graininess Explorer
 * Pure client-side SVG + ES module (zero build tools or external dependencies).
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

function buildCantorIntervals(depth, lo, hi) {
  if (depth === 0) return [[lo, hi]];
  const third = (hi - lo) / 3;
  return [
    ...buildCantorIntervals(depth - 1, lo, lo + third),
    ...buildCantorIntervals(depth - 1, hi - third, hi),
  ];
}

function fmt(x) {
  if (Math.abs(x) < 1e-9) return "0";
  return Number(x.toFixed(4)).toString();
}

/**
 * Each scale exposes:
 *   domain: [min, max]
 *   intervals: [[a, b], ...] (closed continuous pieces)
 *   points: [x, ...] (isolated discrete points)
 *   sampleGrid(): sorted array of scrubbable positions in T
 *   analyze(t): { t, sigma, rho, mu, leftKind, rightKind, inKappa }
 */
function createScaleModel(kind, param) {
  const EPS = 1e-7;

  if (kind === "reals") {
    const min = 0;
    const max = 6;
    return {
      label: "ℝ (continuous real line, shown on [0, 6])",
      domain: [min, max],
      intervals: [[min, max]],
      points: [],
      snap(x) {
        return Math.min(max, Math.max(min, Math.round(x * 40) / 40));
      },
      sampleGrid() {
        const arr = [];
        for (let i = 0; i <= 120; i++) arr.push((i / 120) * 6);
        return arr;
      },
      analyze(t) {
        return {
          t,
          sigma: t,
          rho: t,
          mu: 0,
          leftKind: "left-dense",
          rightKind: "right-dense",
          inKappa: true,
        };
      },
    };
  }

  if (kind === "hZ") {
    const h = param;
    const pts = [];
    for (let k = 0; k * h <= 6 + EPS; k++) {
      pts.push(Number((k * h).toFixed(6)));
    }
    return {
      label: `hℤ with h = ${fmt(h)} (shown on [0, 6])`,
      domain: [0, 6],
      intervals: [],
      points: pts,
      snap(x) {
        let best = pts[0];
        let bestD = Math.abs(x - best);
        for (const p of pts) {
          const d = Math.abs(x - p);
          if (d < bestD) {
            best = p;
            bestD = d;
          }
        }
        return best;
      },
      sampleGrid() {
        return pts;
      },
      analyze(t) {
        return {
          t,
          sigma: t + h,
          rho: t - h,
          mu: h,
          leftKind: "left-scattered",
          rightKind: "right-scattered",
          inKappa: true,
        };
      },
    };
  }

  if (kind === "qN") {
    const q = param;
    const pts = [];
    let cur = 1;
    while (cur <= 6 + EPS && pts.length < 40) {
      pts.push(cur);
      cur *= q;
    }
    return {
      label: `q^ℕ₀ with q = ${fmt(q)} (shown on [0, 6])`,
      domain: [0, 6],
      intervals: [],
      points: pts,
      snap(x) {
        let best = pts[0];
        let bestD = Math.abs(x - best);
        for (const p of pts) {
          const d = Math.abs(x - p);
          if (d < bestD) {
            best = p;
            bestD = d;
          }
        }
        return best;
      },
      sampleGrid() {
        return pts;
      },
      analyze(t) {
        const idx = pts.findIndex((p) => Math.abs(p - t) < 1e-6);
        const sigma = t * q;
        const isMin = idx === 0;
        const rho = isMin ? t : pts[idx - 1];
        return {
          t,
          sigma,
          rho,
          mu: sigma - t,
          leftKind: isMin ? "minimum (ρ = t)" : "left-scattered",
          rightKind: "right-scattered",
          inKappa: true,
        };
      },
    };
  }

  // Generic union of disjoint closed intervals + isolated points
  let intervals = [];
  let points = [];
  let label = "";

  if (kind === "hybrid") {
    intervals = [
      [0, 1],
      [2, 3],
    ];
    points = [4, 4.5, 5];
    label = "Hybrid union [0, 1] ∪ [2, 3] ∪ {4, 4.5, 5}";
  } else {
    intervals = buildCantorIntervals(3, 0, 6);
    points = [];
    label = "Finite Cantor set C₃ on [0, 6] (8 intervals, 7 gaps)";
  }

  // Build ordered closed components [[a, b], ...] where isolated points have a === b
  const comps = [
    ...intervals.map(([a, b]) => [a, b]),
    ...points.map((p) => [p, p]),
  ].sort((u, v) => u[0] - v[0]);

  function snap(x) {
    let best = comps[0][0];
    let bestD = Infinity;
    for (const [a, b] of comps) {
      const clamped = Math.min(b, Math.max(a, x));
      // Snap cleanly to endpoints when close so users can inspect boundary classifications easily
      const candidates = a === b ? [a] : [a, b, Math.round(clamped * 40) / 40];
      for (const c of candidates) {
        if (c < a - EPS || c > b + EPS) continue;
        const val = Math.min(b, Math.max(a, c));
        const d = Math.abs(x - val);
        const endpointBias = (val === a || val === b) && d < 0.08 ? -0.03 : 0;
        if (d + endpointBias < bestD) {
          bestD = d + endpointBias;
          best = val;
        }
      }
    }
    return best;
  }

  function sampleGrid() {
    const arr = [];
    for (const [a, b] of comps) {
      if (a === b) {
        arr.push(a);
      } else {
        const steps = Math.max(4, Math.round((b - a) * 24));
        for (let i = 0; i <= steps; i++) {
          arr.push(a + ((b - a) * i) / steps);
        }
      }
    }
    return arr;
  }

  function analyze(t) {
    const ci = comps.findIndex(([a, b]) => t >= a - EPS && t <= b + EPS);
    const [a, b] = comps[Math.max(0, ci)];
    const isInterval = b - a > EPS;
    const atLeft = Math.abs(t - a) <= EPS;
    const atRight = Math.abs(t - b) <= EPS;

    let sigma = t;
    let rightKind = "right-dense";
    if (!isInterval || atRight) {
      if (ci < comps.length - 1) {
        sigma = comps[ci + 1][0];
        rightKind = "right-scattered";
      } else {
        sigma = t;
        rightKind = "maximum (σ = t)";
      }
    }

    let rho = t;
    let leftKind = "left-dense";
    if (!isInterval || atLeft) {
      if (ci > 0) {
        rho = comps[ci - 1][1];
        leftKind = "left-scattered";
      } else {
        rho = t;
        leftKind = "minimum (ρ = t)";
      }
    }

    const isMax = ci === comps.length - 1 && atRight;
    const inKappa = !(isMax && leftKind === "left-scattered");

    return {
      t,
      sigma,
      rho,
      mu: sigma - t,
      leftKind,
      rightKind,
      inKappa,
    };
  }

  return { label, domain: [0, 6], intervals, points, snap, sampleGrid, analyze };
}

export function initJumpExplorer(container) {
  if (!container) return;

  const scaleSelect = container.querySelector('[data-role="scale"]');
  const paramWrap = container.querySelector('[data-role="param-wrap"]');
  const paramLabel = container.querySelector('[data-role="param-label"]');
  const paramInput = container.querySelector('[data-role="param"]');
  const paramOut = container.querySelector('[data-role="param-out"]');
  const tSlider = container.querySelector('[data-role="t-slider"]');
  const svg = container.querySelector('[data-role="svg"]');
  const readoutT = container.querySelector('[data-out="t"]');
  const readoutSigma = container.querySelector('[data-out="sigma"]');
  const readoutRho = container.querySelector('[data-out="rho"]');
  const readoutMu = container.querySelector('[data-out="mu"]');
  const readoutLeft = container.querySelector('[data-out="left"]');
  const readoutRight = container.querySelector('[data-out="right"]');
  const readoutKappa = container.querySelector('[data-out="kappa"]');
  const subtitle = container.querySelector('[data-role="subtitle"]');

  let state = {
    kind: scaleSelect.value || "hybrid",
    h: 0.75,
    q: 1.45,
    t: 1.0,
  };

  function currentParam() {
    return state.kind === "hZ" ? state.h : state.kind === "qN" ? state.q : 1;
  }

  function syncParamControl() {
    if (state.kind === "hZ") {
      paramWrap.hidden = false;
      paramInput.disabled = false;
      paramLabel.textContent = "Step size h";
      paramInput.min = "0.25";
      paramInput.max = "2.0";
      paramInput.step = "0.05";
      paramInput.value = String(state.h);
      paramOut.textContent = fmt(state.h);
    } else if (state.kind === "qN") {
      paramWrap.hidden = false;
      paramInput.disabled = false;
      paramLabel.textContent = "Ratio q";
      paramInput.min = "1.15";
      paramInput.max = "2.2";
      paramInput.step = "0.05";
      paramInput.value = String(state.q);
      paramOut.textContent = fmt(state.q);
    } else {
      paramWrap.hidden = true;
      paramInput.disabled = true;
    }
  }

  function render() {
    const model = createScaleModel(state.kind, currentParam());
    state.t = model.snap(state.t);
    tSlider.value = String(state.t);
    const info = model.analyze(state.t);

    subtitle.textContent = model.label;
    readoutT.textContent = fmt(info.t);
    readoutSigma.textContent = fmt(info.sigma);
    readoutRho.textContent = fmt(info.rho);
    readoutMu.textContent = fmt(info.mu);
    readoutLeft.textContent = info.leftKind;
    readoutRight.textContent = info.rightKind;
    readoutKappa.textContent = info.inKappa ? "t ∈ 𝕋^κ" : "t ∉ 𝕋^κ (left-scattered max)";
    readoutKappa.dataset.state = info.inKappa ? "ok" : "warn";

    // Draw SVG number line
    const W = 760;
    const H = 210;
    const padL = 44;
    const padR = 44;
    const yAxis = 126;
    const xMap = (x) => padL + ((x - model.domain[0]) / (model.domain[1] - model.domain[0])) * (W - padL - padR);

    svg.setAttribute("viewBox", `0 0 ${W} ${H}`);
    svg.replaceChildren();

    // Faint reference axis
    svg.appendChild(
      svgEl("line", {
        x1: padL - 10,
        y1: yAxis,
        x2: W - padR + 14,
        y2: yAxis,
        class: "viz-axis",
      })
    );

    // Tick marks 0..6
    for (let tick = 0; tick <= 6; tick++) {
      const tx = xMap(tick);
      svg.appendChild(
        svgEl("line", { x1: tx, y1: yAxis - 6, x2: tx, y2: yAxis + 6, class: "viz-tick" })
      );
      svg.appendChild(
        svgEl("text", { x: tx, y: yAxis + 26, "text-anchor": "middle", class: "viz-label" }, String(tick))
      );
    }

    // Continuous intervals of T
    for (const [a, b] of model.intervals) {
      const x1 = xMap(a);
      const x2 = xMap(b);
      svg.appendChild(
        svgEl("line", {
          x1,
          y1: yAxis,
          x2,
          y2: yAxis,
          class: "viz-interval",
        })
      );
      svg.appendChild(svgEl("circle", { cx: x1, cy: yAxis, r: 4.5, class: "viz-endpoint" }));
      svg.appendChild(svgEl("circle", { cx: x2, cy: yAxis, r: 4.5, class: "viz-endpoint" }));
    }

    // Isolated points of T
    for (const p of model.points) {
      if (p < model.domain[0] - 1e-6 || p > model.domain[1] + 1e-6) continue;
      svg.appendChild(svgEl("circle", { cx: xMap(p), cy: yAxis, r: 6, class: "viz-point" }));
    }

    const xt = xMap(info.t);

    // Backward jump arc ρ(t) ← t (below axis)
    if (info.rho < info.t - 1e-6) {
      const xRho = Math.max(padL - 8, xMap(info.rho));
      const midX = (xt + xRho) / 2;
      const archY = Math.min(H - 18, yAxis + 34 + Math.min(28, (xt - xRho) * 0.16));
      svg.appendChild(
        svgEl("path", {
          d: `M ${xt} ${yAxis + 7} Q ${midX} ${archY} ${xRho} ${yAxis + 7}`,
          class: "viz-arc-rho",
          fill: "none",
        })
      );
      if (info.rho >= model.domain[0] - 1e-6) {
        svg.appendChild(svgEl("circle", { cx: xRho, cy: yAxis, r: 6.5, class: "viz-marker-rho" }));
      }
      svg.appendChild(
        svgEl("text", { x: midX, y: Math.min(H - 6, archY + 8), "text-anchor": "middle", class: "viz-tag-rho" },
          `ρ(t) = ${fmt(info.rho)}`)
      );
    }

    // Forward jump arc t → σ(t) (above axis)
    if (info.sigma > info.t + 1e-6) {
      const xSigRaw = xMap(info.sigma);
      const clipped = info.sigma > model.domain[1] + 1e-6;
      const xSig = Math.min(W - padR + 12, xSigRaw);
      const midX = (xt + xSig) / 2;
      const archY = Math.max(26, yAxis - 44 - Math.min(48, (xSig - xt) * 0.28));
      svg.appendChild(
        svgEl("path", {
          d: `M ${xt} ${yAxis - 7} Q ${midX} ${archY} ${xSig} ${yAxis - 7}`,
          class: "viz-arc-sigma",
          fill: "none",
        })
      );
      if (!clipped) {
        svg.appendChild(svgEl("circle", { cx: xSig, cy: yAxis, r: 7, class: "viz-marker-sigma" }));
      }
      svg.appendChild(
        svgEl(
          "text",
          { x: midX, y: Math.max(18, archY - 6), "text-anchor": "middle", class: "viz-tag-sigma" },
          `σ(t) = ${fmt(info.sigma)}  (μ = ${fmt(info.mu)})`
        )
      );
    } else {
      svg.appendChild(
        svgEl(
          "text",
          { x: xt, y: yAxis - 44, "text-anchor": "middle", class: "viz-tag-sigma" },
          `σ(t) = t  (μ = 0)`
        )
      );
    }

    // Current point t (offset away from forward jump arc when σ(t) > t)
    const hasForwardJump = info.sigma > info.t + 1e-6;
    svg.appendChild(svgEl("circle", { cx: xt, cy: yAxis, r: 8.5, class: "viz-marker-t" }));
    let tLabelX = xt;
    let tLabelY = yAxis - 18;
    let tAnchor = "middle";
    if (hasForwardJump) {
      if (xt > padL + 65) {
        tLabelX = xt - 14;
        tLabelY = yAxis - 16;
        tAnchor = "end";
      } else {
        tLabelX = xt;
        tLabelY = yAxis + 48;
        tAnchor = xt < padL + 22 ? "start" : "middle";
      }
    }
    svg.appendChild(
      svgEl("text", { x: tLabelX, y: tLabelY, "text-anchor": tAnchor, class: "viz-tag-t" }, `t = ${fmt(info.t)}`)
    );
  }

  function pointerToT(event) {
    const rect = svg.getBoundingClientRect();
    const frac = (event.clientX - rect.left) / rect.width;
    const svgX = frac * 760;
    const x = ((svgX - 44) / (760 - 88)) * 6;
    state.t = Math.min(6, Math.max(0, x));
    render();
  }

  let dragging = false;
  svg.addEventListener("pointerdown", (e) => {
    dragging = true;
    svg.setPointerCapture(e.pointerId);
    pointerToT(e);
  });
  svg.addEventListener("pointermove", (e) => {
    if (dragging) pointerToT(e);
  });
  svg.addEventListener("pointerup", () => {
    dragging = false;
  });
  svg.addEventListener("pointercancel", () => {
    dragging = false;
  });

  scaleSelect.addEventListener("change", () => {
    state.kind = scaleSelect.value;
    if (state.kind === "qN" && state.t < 1) state.t = 1;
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

  tSlider.addEventListener("input", () => {
    state.t = parseFloat(tSlider.value);
    render();
  });

  syncParamControl();
  render();
}
