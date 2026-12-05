/* Sitoshi Public Observatory Frontend (Zero dependencies, 100% live GitHub-backed feed, zero flicker) */
const REPO_BASE = "https://github.com/legendarymath/sitoshi/blob/main/";
const LIVE_RAW_ROOT = "https://raw.githubusercontent.com/legendarymath/sitoshi/main/";
const LIVE_RAW_DATA = `${LIVE_RAW_ROOT}site/data/`;
const LIVE_RAW_PDFS = "https://github.com/legendarymath/sitoshi/raw/main/specs/releases/";

let appState = null;
let allDebates = [];
let activeAgentFilter = "all";
let activeTagFilter = "all";
let currentPage = 1;
let pageSize = parseInt(localStorage.getItem("sitoshi-page-size") || "10", 10);
if (![10, 20, 30, 50].includes(pageSize)) pageSize = 10;

function esc(s) {
  return String(s ?? "")
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;")
    .replace(/"/g, "&quot;");
}

function fmtUtc(iso) {
  if (!iso) return "";
  try {
    const d = new Date(iso);
    return d.toISOString().replace("T", " ").slice(0, 16) + " UTC";
  } catch {
    return iso;
  }
}

function stateBadgeClass(st) {
  const s = String(st || "").toUpperCase();
  if (s.includes("VETO") || s.includes("AUDIT") || s.includes("REJECT")) return "badge-danger";
  if (s.includes("READY") || s.includes("ADOPT") || s.includes("PASS")) return "badge-ok";
  if (s.includes("CALIBRAT") || s.includes("REVIEW") || s.includes("PEND")) return "badge-warn";
  return "badge-accent";
}

function initTheme() {
  const saved = localStorage.getItem("sitoshi-theme") || "light";
  document.documentElement.setAttribute("data-theme", saved);
  const btn = document.getElementById("themeToggle");
  btn.textContent = saved === "dark" ? "PAPER MODE" : "DARK MODE";
  btn.addEventListener("click", () => {
    const cur = document.documentElement.getAttribute("data-theme") || "light";
    const next = cur === "dark" ? "light" : "dark";
    document.documentElement.setAttribute("data-theme", next);
    localStorage.setItem("sitoshi-theme", next);
    btn.textContent = next === "dark" ? "PAPER MODE" : "DARK MODE";
  });
}

function renderState(st) {
  appState = st;
  document.getElementById("specVersion").textContent = st.current_version || "v0.1";
  const latestTurn = allDebates.length ? allDebates[allDebates.length - 1] : null;
  const liveSummary = st.spec_summary
    || (latestTurn ? `Latest Turn #${latestTurn.turn} (${latestTurn.agent_name}): ${latestTurn.headline}` : "Live 5-agent council active on dedicated RunPod.");
  document.getElementById("specSummary").textContent = liveSummary;
  document.getElementById("consensusFrac").textContent = `${st.consensus_signed ?? 0} / ${st.consensus_required ?? 5}`;
  const pct = Math.round((100 * (st.consensus_signed || 0)) / Math.max(1, st.consensus_required || 5));
  document.getElementById("consensusFill").style.width = `${pct}%`;
  document.getElementById("statProposals").textContent = st.proposals_cataloged ?? 8;
  document.getElementById("statBench").textContent = st.benchmarks_run ?? 0;
  document.getElementById("statTurns").textContent = allDebates.length || st.total_turns || 0;

  const podBadge = document.getElementById("podBadge");
  const podSt = String(st.pod_status || "").toUpperCase();
  if (podSt === "LIVE_PARALLEL") {
    podBadge.textContent = "5 AGENTS LIVE · PARALLEL";
    podBadge.className = "badge badge-ok";
  } else if (podSt.startsWith("LIVE")) {
    podBadge.textContent = "COMPUTE POD LIVE";
    podBadge.className = "badge badge-ok";
  } else {
    podBadge.textContent = "LIVE OBSERVATORY";
    podBadge.className = "badge badge-accent";
  }

  document.getElementById("topStatus").textContent =
    `${st.spec_id || "SIT-BIP-0001"} · ${st.current_version} · UPDATED ${fmtUtc(st.updated_at_utc)} · AUTO-SYNC 60S`;

  // Update live Repository Map file counts if present
  if (st.repo_counts) {
    document.querySelectorAll("[data-repo-count]").forEach(el => {
      const k = el.getAttribute("data-repo-count");
      if (Object.prototype.hasOwnProperty.call(st.repo_counts, k)) {
        const n = st.repo_counts[k];
        el.textContent = `${n} ${n === 1 ? "FILE" : "FILES"}`;
      }
    });
  }

  const grid = document.getElementById("agentsGrid");
  grid.innerHTML = (st.agents || []).map(a => `
    <button class="agent-card ${activeAgentFilter === a.id ? "selected" : ""}"
            style="border-top-color: ${esc(a.accent)}"
            data-agent="${esc(a.id)}"
            type="button">
      <div class="agent-top">
        <span class="agent-num">AGENT ${esc(a.num)}</span>
        <span class="badge ${stateBadgeClass(a.state)}">${esc(a.state)}</span>
      </div>
      <div class="agent-name">${esc(a.name)}</div>
      <div class="agent-role">${esc(a.role)}</div>
      <div class="agent-action">${esc(a.last_action)}</div>
    </button>
  `).join("");

  grid.querySelectorAll(".agent-card").forEach(el => {
    el.addEventListener("click", () => {
      const aid = el.getAttribute("data-agent");
      activeAgentFilter = activeAgentFilter === aid ? "all" : aid;
      currentPage = 1;
      renderState(appState);
      renderFilters();
      renderDebates();
      document.getElementById("symposium").scrollIntoView({ behavior: "smooth", block: "start" });
    });
  });
}

function renderFilters() {
  const tags = ["all", "SURVEY", "BENCHMARK", "ARCHITECTURE", "RED-TEAM", "RELEASE"];
  const bar = document.getElementById("filterBar");
  const resetAgent = activeAgentFilter !== "all"
    ? `<button class="filter-btn active" id="clearAgentBtn" type="button">AGENT: ${esc(activeAgentFilter.toUpperCase())} &times;</button>`
    : "";
  bar.innerHTML = resetAgent + tags.map(t => `
    <button class="filter-btn ${activeTagFilter === t ? "active" : ""}" data-tag="${t}" type="button">
      ${t === "all" ? "ALL ENTRIES" : t}
    </button>
  `).join("");

  const clearBtn = document.getElementById("clearAgentBtn");
  if (clearBtn) {
    clearBtn.addEventListener("click", () => {
      activeAgentFilter = "all";
      currentPage = 1;
      renderState(appState);
      renderFilters();
      renderDebates();
    });
  }
  bar.querySelectorAll("[data-tag]").forEach(b => {
    b.addEventListener("click", () => {
      activeTagFilter = b.getAttribute("data-tag");
      currentPage = 1;
      renderFilters();
      renderDebates();
    });
  });
}

function renderPagination(totalItems, totalPages, startIdx, endIdx) {
  const html = `
    <div>SHOWING ${totalItems ? startIdx + 1 : 0}&ndash;${endIdx} OF ${totalItems} ENTRIES</div>
    <div class="per-page-group">
      <span>PER PAGE:</span>
      ${[10, 20, 30, 50].map(n => `
        <button class="page-btn ${pageSize === n ? "active" : ""}" data-per-page="${n}" type="button">${n}</button>
      `).join("")}
    </div>
    <div class="page-controls">
      <button class="page-btn" data-page-nav="prev" type="button" ${currentPage <= 1 ? "disabled" : ""}>&larr; PREV</button>
      <span>PAGE ${currentPage} / ${totalPages}</span>
      <button class="page-btn" data-page-nav="next" type="button" ${currentPage >= totalPages ? "disabled" : ""}>NEXT &rarr;</button>
    </div>
  `;
  ["paginationTop", "paginationBottom"].forEach(id => {
    const el = document.getElementById(id);
    if (!el) return;
    el.innerHTML = html;
    el.querySelectorAll("[data-per-page]").forEach(btn => {
      btn.addEventListener("click", () => {
        pageSize = parseInt(btn.getAttribute("data-per-page"), 10);
        localStorage.setItem("sitoshi-page-size", String(pageSize));
        currentPage = 1;
        renderDebates();
      });
    });
    el.querySelectorAll("[data-page-nav]").forEach(btn => {
      btn.addEventListener("click", () => {
        const dir = btn.getAttribute("data-page-nav");
        if (dir === "prev" && currentPage > 1) currentPage -= 1;
        if (dir === "next" && currentPage < totalPages) currentPage += 1;
        renderDebates();
        document.getElementById("symposium").scrollIntoView({ behavior: "smooth", block: "start" });
      });
    });
  });
}

function renderDebates() {
  const agentColors = {};
  (appState?.agents || []).forEach(a => { agentColors[a.id] = a.accent; });

  const filtered = allDebates
    .slice()
    .reverse()
    .filter(d => (activeAgentFilter === "all" || d.agent_id === activeAgentFilter))
    .filter(d => (activeTagFilter === "all" || d.tag === activeTagFilter));

  const totalItems = filtered.length;
  const totalPages = Math.max(1, Math.ceil(totalItems / pageSize));
  if (currentPage > totalPages) currentPage = totalPages;
  const startIdx = (currentPage - 1) * pageSize;
  const endIdx = Math.min(totalItems, startIdx + pageSize);
  const pageSlice = filtered.slice(startIdx, endIdx);

  renderPagination(totalItems, totalPages, startIdx, endIdx);

  const list = document.getElementById("debateList");
  if (!pageSlice.length) {
    list.innerHTML = `<div style="padding:24px 0;color:var(--ink-muted);font-family:var(--mono);font-size:12.5px">No symposium entries match the current filter.</div>`;
    return;
  }

  list.innerHTML = pageSlice.map(d => `
    <article class="debate-entry">
      <div class="debate-meta">
        <div class="debate-agent-line">
          <span class="agent-swatch" style="background:${esc(agentColors[d.agent_id] || "#141413")}"></span>
          <span>${esc(d.agent_num)} &middot; ${esc(d.agent_name)}</span>
        </div>
        <div style="margin-bottom:6px">${esc(d.agent_role)}</div>
        <div style="margin-bottom:6px"><span class="badge ${stateBadgeClass(d.tag)}">${esc(d.tag)}</span></div>
        <div>TURN #${esc(d.turn)}</div>
        <div>${fmtUtc(d.timestamp_utc)}</div>
      </div>
      <div>
        <h4 class="debate-headline">${esc(d.headline)}</h4>
        <p class="debate-summary">${esc(d.summary)}</p>
        <div class="metric-row">
          ${(d.metrics || []).map(m => `<span class="metric-chip">${esc(m)}</span>`).join("")}
          ${d.code_ref ? `<a class="code-link" href="${REPO_BASE}${esc(d.code_ref)}" target="_blank" rel="noopener">code: ${esc(d.code_ref)} &rarr;</a>` : ""}
        </div>
        ${d.raw_output ? `
          <details class="raw-log">
            <summary>Inspect raw execution output &amp; notes</summary>
            <pre>${esc(d.raw_output)}</pre>
          </details>
        ` : ""}
      </div>
    </article>
  `).join("");
}

function renderProposals(list) {
  const tbody = document.getElementById("proposalsBody");
  tbody.innerHTML = list.map(p => `
    <tr>
      <td>
        <strong>${esc(p.name)}</strong>
        ${p.origin === "SITOSHI_ORIGINAL" ? `<span class="badge badge-accent" style="margin-left:6px;vertical-align:middle">SITOSHI ORIGINAL</span>` : ""}
        <div style="font-size:12px;color:var(--ink-muted);margin-top:2px">${esc(p.category)} &middot; ${esc(p.standard_status)}</div>
      </td>
      <td style="font-size:13px;color:var(--ink-secondary)">${esc(p.assumption)}</td>
      <td class="num">${p.pubkey_bytes ? p.pubkey_bytes.toLocaleString() + " B" : "—"}</td>
      <td class="num">${p.sig_bytes ? p.sig_bytes.toLocaleString() + " B" : "Container"}</td>
      <td><span class="badge ${stateBadgeClass(p.status)}">${esc(p.status.replace(/_/g, " "))}</span></td>
      <td style="font-size:13px;color:var(--ink-secondary)">${esc(p.verdict_summary)}</td>
    </tr>
  `).join("");
}

function renderBenchmarks(bench) {
  const noteEl = document.getElementById("benchNote");
  if (noteEl && bench?.assumptions?.note) {
    noteEl.innerHTML = `${esc(bench.assumptions.note)} Source: <a href="${REPO_BASE}implementation/consensus/block_weight_sim.py" target="_blank" rel="noopener"><code>block_weight_sim.py</code></a>.`;
  }
  const rows = bench.bip141_standard_4x_discount || [];
  const maxTps = Math.max(...rows.map(r => r.max_tps || 0), 1);
  const tbody = document.getElementById("benchmarksBody");
  tbody.innerHTML = rows.map(r => {
    const barW = Math.max(4, Math.round((r.max_tps / maxTps) * 64));
    return `
      <tr>
        <td><strong>${esc(r.name)}</strong></td>
        <td style="font-size:12.5px;color:var(--ink-muted);white-space:nowrap">${esc(r.family)}</td>
        <td class="num">${r.tx_vbytes.toLocaleString(undefined, { minimumFractionDigits: 1, maximumFractionDigits: 1 })} vB</td>
        <td class="num">${r.max_txs_per_block.toLocaleString()}</td>
        <td class="num"><span class="tps-bar" style="width:${barW}px"></span>${r.max_tps.toFixed(2)}</td>
        <td class="num">${r.annual_chain_gb.toFixed(1)} GB</td>
        <td class="num">${r.block_verify_sec_1core.toFixed(3)} s</td>
      </tr>
    `;
  }).join("");
}

function renderLiboqs(data) {
  const tbody = document.getElementById("liboqsBody");
  if (!tbody) return;
  const rows = data?.results || [];
  tbody.innerHTML = rows.map(r => `
    <tr>
      <td><strong>${esc(r.algorithm)}</strong></td>
      <td class="num">${Number(r.pubkey_bytes).toLocaleString()} B</td>
      <td class="num">${Number(r.sig_bytes).toLocaleString()} B</td>
      <td class="num">${(Number(r.sign_median_us) / 1000).toFixed(2)}</td>
      <td class="num">${(Number(r.verify_median_us) / 1000).toFixed(3)}</td>
    </tr>
  `).join("");
}

function renderZ3(data) {
  const tbody = document.getElementById("z3Body");
  if (!tbody) return;
  const rows = data?.results || [];
  tbody.innerHTML = rows.map(r => {
    const safe = String(r.z3_result || "").includes("SAFE");
    return `
      <tr>
        <td style="font-size:13px">${esc(r.scenario)}</td>
        <td class="num">k=${esc(r.commit_depth_k)} / R=${esc(r.max_reorg_R)}</td>
        <td><span class="badge ${safe ? "badge-ok" : "badge-danger"}">${esc(r.z3_result)}</span></td>
      </tr>
    `;
  }).join("");
}

function renderReleases(rels) {
  const col = document.getElementById("releasesCol");
  col.innerHTML = rels.map(r => `
    <div class="release-card">
      <div class="release-meta">
        <span><strong>${esc(r.version)}</strong> &middot; ${esc(r.date_utc)}</span>
        <span class="badge ${stateBadgeClass(r.status)}">${esc(r.status.replace(/_/g, " "))}</span>
      </div>
      <h4>${esc(r.title)}</h4>
      <p style="margin:0 0 8px;color:var(--ink-secondary);font-size:14px">${esc(r.summary)}</p>
      <div style="font-family:var(--mono);font-size:11.5px;color:var(--ink-muted);margin-bottom:6px">${esc(r.consensus)}</div>
      <ul>${(r.highlights || []).map(h => `<li>${esc(h)}</li>`).join("")}</ul>
      <div class="sha-line">SHA-256: ${esc(r.sha256)}</div>
      <div class="hero-actions">
        ${r.pdf_url
          ? `<a class="btn btn-primary" href="${esc(r.pdf_url.startsWith("http") ? r.pdf_url : LIVE_RAW_PDFS + r.pdf_url.split("/").pop())}" target="_blank" rel="noopener">Download Public PDF &darr;</a>`
          : `<a class="btn btn-primary" href="${esc(r.source_url)}" target="_blank" rel="noopener">Read Typst Spec Source &rarr;</a>`}
      </div>
    </div>
  `).join("");
}

const ROUTE_SECTIONS = {
  "/": "top",
  "/thesis": "thesis",
  "/council": "council",
  "/agents": "council",
  "/symposium": "symposium",
  "/proposals": "proposals",
  "/benchmarks": "benchmarks",
  "/releases": "releases",
  "/pdfs": "releases",
  "/federation": "federation",
  "/v2": "federation",
};

function navigateToSection(sectionId, behavior = "smooth") {
  if (!sectionId || sectionId === "top") {
    window.scrollTo({ top: 0, behavior });
    return;
  }
  const el = document.getElementById(sectionId);
  if (el) el.scrollIntoView({ behavior, block: "start" });
}

function resolveRouteSection() {
  const path = window.location.pathname.replace(/\/+$/, "") || "/";
  if (ROUTE_SECTIONS[path]) return ROUTE_SECTIONS[path];
  return "top";
}

function initNavigation() {
  document.querySelectorAll("a[data-nav]").forEach(link => {
    link.addEventListener("click", (e) => {
      if (e.metaKey || e.ctrlKey || e.shiftKey || e.altKey || e.button !== 0) return;
      e.preventDefault();
      const target = link.getAttribute("data-nav");
      const href = link.getAttribute("href") || "/";
      if (window.location.pathname !== href) {
        history.pushState({ section: target }, "", href);
      }
      navigateToSection(target, "smooth");
    });
  });

  window.addEventListener("popstate", () => {
    navigateToSection(resolveRouteSection(), "smooth");
  });
}

async function fetchJsonLive(filename) {
  const bust = Math.floor(Date.now() / 30000);
  try {
    const r = await fetch(`${LIVE_RAW_DATA}${filename}?t=${bust}`, { cache: "no-store" });
    if (r.ok) return await r.json();
  } catch {}
  const local = await fetch(`/data/${filename}?t=${bust}`, { cache: "no-store" });
  return local.json();
}

async function fetchRepoJsonLive(relPath) {
  const bust = Math.floor(Date.now() / 30000);
  try {
    const r = await fetch(`${LIVE_RAW_ROOT}${relPath}?t=${bust}`, { cache: "no-store" });
    if (r.ok) return await r.json();
  } catch {}
  return null;
}

async function refreshAll() {
  const [st, debates, proposals, benchmarks, releases, liboqs, z3] = await Promise.all([
    fetchJsonLive("state.json"),
    fetchJsonLive("debates.json"),
    fetchJsonLive("proposals.json"),
    fetchJsonLive("benchmarks.json"),
    fetchJsonLive("releases.json"),
    fetchRepoJsonLive("benchmarks/pqc_liboqs_timings.json"),
    fetchRepoJsonLive("benchmarks/formal_migration_z3.json"),
  ]);
  allDebates = debates;
  renderState(st);
  renderFilters();
  renderDebates();
  renderProposals(proposals);
  renderBenchmarks(benchmarks);
  if (liboqs) renderLiboqs(liboqs);
  if (z3) renderZ3(z3);
  renderReleases(releases);
}

async function boot() {
  initTheme();
  initNavigation();
  await refreshAll();
  const initialSection = resolveRouteSection();
  if (initialSection && initialSection !== "top") {
    requestAnimationFrame(() => navigateToSection(initialSection, "auto"));
  }
  setInterval(() => { refreshAll().catch(() => {}); }, 60000);
}

boot().catch(err => {
  console.error("Failed loading Sitoshi observatory data:", err);
});
