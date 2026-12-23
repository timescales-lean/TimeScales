/**
 * Shared portal UI behaviors:
 * - Responsive single-tree navigation (Popover on narrow, inline on wide)
 * - Light / dark theme toggle synced with localStorage and prefers-color-scheme
 * - Accessible tablists (keyboard + click) for onboarding guides
 * - Accessible copy-to-clipboard buttons using Invoker Commands + click fallback
 * - Dynamic range-slider progress variable for browsers without `accent-color`
 * - KaTeX math auto-rendering
 */

// Conditionally load Popover polyfill only when native support is missing
if (!Object.hasOwn(HTMLElement.prototype, "popover")) {
  import("https://unpkg.com/@oddbird/popover-polyfill@latest/dist/popover.min.js").catch(() => {});
}

// 1. Responsive Site Navigation
function initNavbar() {
  const header = document.querySelector(".site-header");
  const inner = header?.querySelector(".header-inner");
  const menu = document.getElementById("site-menu");
  if (!header || !inner || !menu) return;

  let lastWidth = 0;

  function updateLayout() {
    const width = header.clientWidth;
    const isWide = header.classList.contains("is-wide");
    if (!isWide && width <= lastWidth && lastWidth > 0) return;
    lastWidth = width;

    const wasOpen = !isWide && menu.matches(":popover-open");
    header.classList.add("is-measuring", "is-wide");
    menu.removeAttribute("popover");

    const fits = inner.scrollWidth <= inner.clientWidth + 1;
    if (!fits) {
      header.classList.remove("is-wide");
      menu.setAttribute("popover", "auto");
      if (wasOpen && typeof menu.showPopover === "function") {
        try {
          menu.showPopover();
        } catch {
          // ignore if polyfill not yet ready
        }
      }
    }

    requestAnimationFrame(() => header.classList.remove("is-measuring"));
  }

  const ro = new ResizeObserver(updateLayout);
  ro.observe(header);
  ro.observe(menu);
  updateLayout();
}

// 2. Theme Toggle (light / dark override with system default)
function initThemeToggle() {
  const btn = document.querySelector("[data-theme-toggle]");
  if (!btn) return;
  const root = document.documentElement;
  const mq = window.matchMedia("(prefers-color-scheme: dark)");

  function effectiveTheme() {
    if (root.dataset.theme === "dark" || root.dataset.theme === "light") {
      return root.dataset.theme;
    }
    return mq.matches ? "dark" : "light";
  }

  function syncButton() {
    const isDark = effectiveTheme() === "dark";
    btn.textContent = isDark ? "☀" : "☾";
    btn.setAttribute("aria-label", isDark ? "Switch to light theme" : "Switch to dark theme");
    btn.setAttribute("title", isDark ? "Switch to light theme" : "Switch to dark theme");
  }

  btn.addEventListener("click", () => {
    const next = effectiveTheme() === "dark" ? "light" : "dark";
    root.dataset.theme = next;
    try {
      localStorage.setItem("afts-theme", next);
    } catch {
      // ignore storage failures in private browsing
    }
    syncButton();
  });

  mq.addEventListener("change", () => {
    if (!root.dataset.theme) syncButton();
  });

  syncButton();
}

// 3. Accessible Tabs (for agent onboarding guides, etc.)
function initTabs() {
  for (const container of document.querySelectorAll("[data-tabs]")) {
    const tabs = Array.from(container.querySelectorAll('[role="tab"]'));
    const panels = Array.from(container.querySelectorAll('[role="tabpanel"]'));
    if (!tabs.length) continue;

    function activate(tab, focus = false) {
      const targetId = tab.getAttribute("aria-controls");
      for (const t of tabs) {
        const selected = t === tab;
        t.setAttribute("aria-selected", selected ? "true" : "false");
        t.tabIndex = selected ? 0 : -1;
      }
      for (const p of panels) {
        p.hidden = p.id !== targetId;
      }
      if (focus) tab.focus();
    }

    for (const tab of tabs) {
      tab.addEventListener("click", () => activate(tab, false));
      tab.addEventListener("keydown", (event) => {
        const idx = tabs.indexOf(tab);
        let nextIdx = -1;
        if (event.key === "ArrowRight") nextIdx = (idx + 1) % tabs.length;
        else if (event.key === "ArrowLeft") nextIdx = (idx - 1 + tabs.length) % tabs.length;
        else if (event.key === "Home") nextIdx = 0;
        else if (event.key === "End") nextIdx = tabs.length - 1;
        if (nextIdx >= 0) {
          event.preventDefault();
          activate(tabs[nextIdx], true);
        }
      });
    }

    const initial = tabs.find((t) => t.getAttribute("aria-selected") === "true") || tabs[0];
    activate(initial, false);
  }
}

// 4. Copy Buttons (Invoker Commands + Fallback + VoiceOver dedup)
const copyTimers = new WeakMap();
let lastAnnouncement = "";

function reportCopy(button, ok) {
  const tip = button.nextElementSibling;
  if (!tip) return;
  clearTimeout(copyTimers.get(button));
  button.removeAttribute("data-copied");
  button.removeAttribute("data-failed");

  let message = ok ? "Copied" : "Copy failed";
  if (message === lastAnnouncement) message += "\u00A0";
  lastAnnouncement = message;

  tip.textContent = "";
  void button.offsetWidth;
  button.setAttribute(ok ? "data-copied" : "data-failed", "");
  requestAnimationFrame(() => {
    tip.textContent = message;
  });

  copyTimers.set(
    button,
    setTimeout(() => {
      button.removeAttribute("data-copied");
      button.removeAttribute("data-failed");
      tip.textContent = "";
    }, 2000)
  );
}

async function copyTarget(button, target) {
  const text = target.matches("input, textarea") ? target.value : target.innerText.trim();
  if (!text) return;
  try {
    await navigator.clipboard.writeText(text);
    reportCopy(button, true);
  } catch {
    reportCopy(button, false);
  }
}

function initCopyButtons() {
  if ("CommandEvent" in window) {
    document.addEventListener(
      "command",
      (event) => {
        if (event.command === "--copy" && event.source && event.target) {
          copyTarget(event.source, event.target);
        }
      },
      true
    );
  } else {
    document.addEventListener("click", (event) => {
      if (event.defaultPrevented) return;
      const button = event.target.closest('button[command="--copy"]');
      if (!button) return;
      const targetId = button.getAttribute("commandfor");
      const target = targetId ? document.getElementById(targetId) : null;
      if (target) copyTarget(button, target);
    });
  }
}

// 5. Range slider fallback for browsers lacking accent-color
function initRangeFallback() {
  if (CSS.supports("accent-color", "auto")) return;
  const sync = (el) => {
    const min = parseFloat(el.min || "0");
    const max = parseFloat(el.max || "100");
    const val = parseFloat(el.value || "0");
    const pct = max > min ? ((val - min) / (max - min)) * 100 : 0;
    el.style.setProperty("--progress", `${pct}%`);
  };
  for (const slider of document.querySelectorAll('input[type="range"]')) {
    sync(slider);
    slider.addEventListener("input", () => sync(slider));
  }
}

// 6. Math typesetting via KaTeX auto-render (with time-scales macros)
function initMath() {
  if (typeof window.renderMathInElement !== "function") return;
  window.renderMathInElement(document.body, {
    delimiters: [
      { left: "$$", right: "$$", display: true },
      { left: "\\[", right: "\\]", display: true },
      { left: "$", right: "$", display: false },
      { left: "\\(", right: "\\)", display: false },
    ],
    macros: {
      "\\icirc": "\\overset{\\odot}{\\imath}",
      "\\T": "\\mathbb{T}",
      "\\R": "\\mathbb{R}",
      "\\C": "\\mathbb{C}",
      "\\Z": "\\mathbb{Z}",
      "\\N": "\\mathbb{N}",
      "\\boxp": "\\boxplus_{\\mathbb{T}}",
      "\\boxm": "\\boxminus_{\\mathbb{T}}",
    },
    throwOnError: false,
  });
}

document.addEventListener("DOMContentLoaded", () => {
  initNavbar();
  initThemeToggle();
  initTabs();
  initCopyButtons();
  initRangeFallback();
  initMath();
});
