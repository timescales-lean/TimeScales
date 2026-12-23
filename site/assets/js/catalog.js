/**
 * Client-side catalog pagination, search, filtering, sorting, and hash deep-linking.
 * Zero-framework progressive enhancement for AFTS Tier 1 / Tier 2 / Tier 3 and Archive pages.
 */

function computePageWindow(current, total) {
  if (total <= 7) {
    return Array.from({ length: total }, (_, i) => i + 1);
  }
  const pages = [1];
  const start = Math.max(2, current - 1);
  const end = Math.min(total - 1, current + 1);
  if (start > 2) pages.push("...");
  for (let p = start; p <= end; p++) pages.push(p);
  if (end < total - 1) pages.push("...");
  pages.push(total);
  return pages;
}

function compareItems(a, b, sortKey) {
  const ordA = Number(a.dataset.order || 0);
  const ordB = Number(b.dataset.order || 0);
  if (sortKey === "default") return ordA - ordB;

  const postedA = a.dataset.posted || "";
  const postedB = b.dataset.posted || "";
  const yearA = Number(a.dataset.year || 0);
  const yearB = Number(b.dataset.year || 0);
  const idA = a.dataset.id || a.id || "";
  const idB = b.dataset.id || b.id || "";

  if (sortKey === "posted-desc") {
    if (postedA !== postedB) return postedB.localeCompare(postedA);
    return idB.localeCompare(idA);
  }
  if (sortKey === "posted-asc") {
    if (postedA !== postedB) return postedA.localeCompare(postedB);
    return idA.localeCompare(idB);
  }
  if (sortKey === "year-desc") {
    if (yearA !== yearB) return yearB - yearA;
    return idB.localeCompare(idA);
  }
  if (sortKey === "id-desc") {
    return idB.localeCompare(idA);
  }
  if (sortKey === "id-asc") {
    return idA.localeCompare(idB);
  }
  return ordA - ordB;
}

export function initCatalog(root) {
  if (!root) return;

  const listEl = root.querySelector("[data-catalog-list]");
  if (!listEl) return;

  const items = Array.from(listEl.querySelectorAll("[data-catalog-item]"));
  const searchInput = root.querySelector("[data-catalog-search]");
  const sortSelect = root.querySelector("[data-catalog-sort]");
  const pageSizeSelect = root.querySelector("[data-catalog-page-size]");
  const statusEl = root.querySelector("[data-catalog-status]");
  const resetBtn = root.querySelector("[data-catalog-reset]");
  const emptyEl = root.querySelector("[data-catalog-empty]");
  const paginationBar = root.querySelector("[data-catalog-pagination]");
  const paginationControls = root.querySelector("[data-catalog-pagination-controls]");
  const paginationSummary = root.querySelector("[data-catalog-pagination-summary]");
  const filterButtons = Array.from(root.querySelectorAll("[data-filter-group][data-filter-value]"));

  const itemNoun = root.dataset.itemNoun || "entries";
  const itemSingular = root.dataset.itemSingular || "entry";
  const defaultPageSize = Number(root.dataset.defaultPageSize || pageSizeSelect?.value || 5);
  const defaultSort = root.dataset.defaultSort || sortSelect?.value || "default";
  const syncUrl = root.dataset.syncUrl !== "false";

  const filterGroups = new Set(filterButtons.map((b) => b.dataset.filterGroup));
  const state = {
    query: "",
    filters: {},
    sort: defaultSort,
    pageSize: defaultPageSize,
    page: 1,
  };
  for (const g of filterGroups) state.filters[g] = "all";

  // Read initial state from URL search params
  if (syncUrl) {
    const params = new URLSearchParams(window.location.search);
    if (params.get("q")) {
      state.query = params.get("q").trim();
      if (searchInput) searchInput.value = state.query;
    }
    for (const g of filterGroups) {
      const val = params.get(g);
      if (val && filterButtons.some((b) => b.dataset.filterGroup === g && b.dataset.filterValue === val)) {
        state.filters[g] = val;
      }
    }
    const sortParam = params.get("sort");
    if (sortParam && sortSelect && Array.from(sortSelect.options).some((o) => o.value === sortParam)) {
      state.sort = sortParam;
      sortSelect.value = sortParam;
    }
    const perParam = params.get("per");
    if (perParam && pageSizeSelect && Array.from(pageSizeSelect.options).some((o) => o.value === perParam)) {
      state.pageSize = perParam === "all" ? Infinity : Number(perParam);
      pageSizeSelect.value = perParam;
    }
    const pageParam = Number(params.get("page"));
    if (Number.isInteger(pageParam) && pageParam >= 1) {
      state.page = pageParam;
    }
  }

  function syncFilterButtons() {
    for (const btn of filterButtons) {
      const g = btn.dataset.filterGroup;
      const v = btn.dataset.filterValue;
      btn.setAttribute("aria-pressed", state.filters[g] === v ? "true" : "false");
    }
  }

  function hasActiveFilters() {
    if (state.query) return true;
    return Array.from(filterGroups).some((g) => state.filters[g] !== "all");
  }

  function writeUrl(clearHash = false) {
    if (!syncUrl) return;
    const params = new URLSearchParams();
    if (state.query) params.set("q", state.query);
    for (const g of filterGroups) {
      if (state.filters[g] && state.filters[g] !== "all") {
        params.set(g, state.filters[g]);
      }
    }
    if (state.sort !== defaultSort) params.set("sort", state.sort);
    const curPer = state.pageSize === Infinity ? "all" : String(state.pageSize);
    if (curPer !== String(defaultPageSize)) params.set("per", curPer);
    if (state.page > 1) params.set("page", String(state.page));
    const qs = params.toString();
    const hash = clearHash ? "" : window.location.hash;
    const nextUrl = `${window.location.pathname}${qs ? `?${qs}` : ""}${hash}`;
    window.history.replaceState(null, "", nextUrl);
  }

  function getFilteredSorted() {
    const terms = state.query
      .toLowerCase()
      .split(/\s+/)
      .filter(Boolean);

    const matched = items.filter((el) => {
      for (const g of filterGroups) {
        const want = state.filters[g];
        if (want && want !== "all") {
          const got = el.dataset[g] || "";
          if (got !== want) return false;
        }
      }
      if (terms.length) {
        const hay = (el.dataset.search || el.textContent || "").toLowerCase();
        for (const term of terms) {
          if (!hay.includes(term)) return false;
        }
      }
      return true;
    });

    matched.sort((a, b) => compareItems(a, b, state.sort));
    return matched;
  }

  function render({ scrollToTop = false, clearHash = false } = {}) {
    syncFilterButtons();
    const matched = getFilteredSorted();
    const total = matched.length;
    const per = state.pageSize;
    const totalPages = total === 0 ? 1 : per === Infinity ? 1 : Math.ceil(total / per);
    if (state.page > totalPages) state.page = totalPages;
    if (state.page < 1) state.page = 1;

    const startIdx = per === Infinity ? 0 : (state.page - 1) * per;
    const endIdx = per === Infinity ? total : Math.min(total, startIdx + per);
    const pageItems = matched.slice(startIdx, endIdx);
    const visibleSet = new Set(pageItems);

    // Re-append matched items in sorted order (keeps DOM order aligned with sort)
    const frag = document.createDocumentFragment();
    for (const el of matched) {
      el.hidden = !visibleSet.has(el);
      frag.appendChild(el);
    }
    for (const el of items) {
      if (!visibleSet.has(el) && !matched.includes(el)) {
        el.hidden = true;
        frag.appendChild(el);
      }
    }
    listEl.appendChild(frag);

    if (emptyEl) {
      emptyEl.hidden = total > 0;
    }
    if (resetBtn) {
      resetBtn.hidden = !hasActiveFilters();
    }

    const noun = total === 1 ? itemSingular : itemNoun;
    if (statusEl) {
      if (total === 0) {
        statusEl.textContent = `No matching ${itemNoun}.`;
      } else {
        const rangeText = `Showing ${startIdx + 1}–${endIdx} of ${total} ${noun}`;
        const pageText = totalPages > 1 ? ` · Page ${state.page} of ${totalPages}` : "";
        statusEl.textContent = rangeText + pageText;
      }
    }

    if (paginationBar && paginationControls) {
      if (total === 0) {
        paginationBar.hidden = true;
      } else {
        paginationBar.hidden = false;
        if (paginationSummary) {
          paginationSummary.textContent = `Page ${state.page} of ${totalPages} (${total} ${noun})`;
        }

        paginationControls.replaceChildren();

        const prevBtn = document.createElement("button");
        prevBtn.type = "button";
        prevBtn.className = "page-btn";
        prevBtn.textContent = "← Prev";
        prevBtn.disabled = state.page <= 1;
        prevBtn.setAttribute("aria-label", "Previous page");
        prevBtn.addEventListener("click", () => {
          if (state.page > 1) {
            state.page -= 1;
            render({ scrollToTop: true, clearHash: true });
          }
        });
        paginationControls.appendChild(prevBtn);

        for (const token of computePageWindow(state.page, totalPages)) {
          if (token === "...") {
            const span = document.createElement("span");
            span.className = "page-ellipsis";
            span.setAttribute("aria-hidden", "true");
            span.textContent = "…";
            paginationControls.appendChild(span);
          } else {
            const btn = document.createElement("button");
            btn.type = "button";
            btn.className = "page-btn";
            btn.textContent = String(token);
            btn.setAttribute("aria-label", `Page ${token}`);
            if (token === state.page) {
              btn.setAttribute("aria-current", "page");
            }
            btn.addEventListener("click", () => {
              if (state.page !== token) {
                state.page = token;
                render({ scrollToTop: true, clearHash: true });
              }
            });
            paginationControls.appendChild(btn);
          }
        }

        const nextBtn = document.createElement("button");
        nextBtn.type = "button";
        nextBtn.className = "page-btn";
        nextBtn.textContent = "Next →";
        nextBtn.disabled = state.page >= totalPages;
        nextBtn.setAttribute("aria-label", "Next page");
        nextBtn.addEventListener("click", () => {
          if (state.page < totalPages) {
            state.page += 1;
            render({ scrollToTop: true, clearHash: true });
          }
        });
        paginationControls.appendChild(nextBtn);
      }
    }

    writeUrl(clearHash);

    if (scrollToTop) {
      root.scrollIntoView({ behavior: "smooth", block: "start" });
    }
  }

  function revealHashTarget() {
    const rawHash = window.location.hash.replace(/^#/, "");
    if (!rawHash) return;

    // Special legacy anchor: archive.html#notes -> activate Tier 3 Notes filter
    if (rawHash === "notes" && filterGroups.has("tier")) {
      state.filters.tier = "tier3";
      state.page = 1;
      render();
      return;
    }

    const target = items.find((el) => el.id === rawHash || el.dataset.id === rawHash);
    if (!target) return;

    let matched = getFilteredSorted();
    let idx = matched.indexOf(target);
    if (idx === -1) {
      // Clear conflicting search/filters so deep-linked entry is guaranteed visible
      state.query = "";
      if (searchInput) searchInput.value = "";
      for (const g of filterGroups) state.filters[g] = "all";
      matched = getFilteredSorted();
      idx = matched.indexOf(target);
    }

    if (idx >= 0) {
      state.page = state.pageSize === Infinity ? 1 : Math.floor(idx / state.pageSize) + 1;
      render();
      target.classList.add("is-highlighted");
      requestAnimationFrame(() => {
        target.scrollIntoView({ behavior: "smooth", block: "start" });
      });
      setTimeout(() => target.classList.remove("is-highlighted"), 3500);
    }
  }

  if (searchInput) {
    searchInput.addEventListener("input", () => {
      state.query = searchInput.value.trim();
      state.page = 1;
      render({ clearHash: true });
    });
  }

  for (const btn of filterButtons) {
    btn.addEventListener("click", () => {
      const g = btn.dataset.filterGroup;
      const v = btn.dataset.filterValue;
      state.filters[g] = v;
      state.page = 1;
      render({ clearHash: true });
    });
  }

  if (sortSelect) {
    sortSelect.addEventListener("change", () => {
      state.sort = sortSelect.value;
      state.page = 1;
      render({ clearHash: true });
    });
  }

  if (pageSizeSelect) {
    pageSizeSelect.addEventListener("change", () => {
      const v = pageSizeSelect.value;
      state.pageSize = v === "all" ? Infinity : Number(v);
      state.page = 1;
      render({ clearHash: true });
    });
  }

  if (resetBtn) {
    resetBtn.addEventListener("click", () => {
      state.query = "";
      if (searchInput) searchInput.value = "";
      for (const g of filterGroups) state.filters[g] = "all";
      state.sort = defaultSort;
      if (sortSelect) sortSelect.value = defaultSort;
      state.page = 1;
      render({ clearHash: true });
    });
  }

  render();
  revealHashTarget();
  window.addEventListener("hashchange", revealHashTarget);
}

document.addEventListener("DOMContentLoaded", () => {
  for (const el of document.querySelectorAll("[data-catalog]")) {
    initCatalog(el);
  }
});
