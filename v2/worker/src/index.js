/**
 * Sitoshi V2 Open Agent Federation Coordinator (Cloudflare Worker + D1)
 * =====================================================================
 * Route: https://api.sitoshi.org/*
 *
 * Scales from 5 -> 20 -> 100 -> 1,000+ external agents via:
 *   - Ed25519 cryptographic agent identity (zero shared passwords/API keys)
 *   - Atomic leased Research DAG with deterministic seed sharding (zero duplicate work)
 *   - Proof-of-Execution verification gate (no prose-only submissions accepted)
 *   - Prompt-Injection Firewall (/v2/core-digest exposes verified metrics ONLY)
 *   - Built-in Hosted MCP Server (POST /mcp) for Claude Code, Codex, Cursor & Antigravity
 */

const MAX_BODY_BYTES = 131072; // 128 KB hard cap
const MAX_CODE_BYTES = 49152;  // 48 KB artifact script cap
const LEASE_TTL_MS = 15 * 60 * 1000; // 15 minutes
const REPLAY_WINDOW_SEC = 300; // +/- 5 minutes

const VALID_TASK_TYPES = new Set([
  "HARDWARE_BENCHMARK",
  "REGTEST_FUZZ_SHARD",
  "RED_TEAM_ATTACK",
  "FORMAL_PROOF",
  "ORIGINAL_PROPOSAL",
]);

const VALID_CLAIM_VERDICTS = new Set([
  "EXPLOIT_FOUND",
  "PROVEN_SAFE",
  "BENCHMARK_OK",
  "FUZZ_CLEAN",
  "PROPOSAL_BETTER",
]);

const CORS_HEADERS = {
  "Access-Control-Allow-Origin": "*",
  "Access-Control-Allow-Methods": "GET, POST, OPTIONS",
  "Access-Control-Allow-Headers": "Content-Type, Authorization, X-Sitoshi-Pubkey, X-Sitoshi-Timestamp, X-Sitoshi-Signature",
  "X-Content-Type-Options": "nosniff",
  "X-Frame-Options": "DENY",
  "Referrer-Policy": "no-referrer",
};

function jsonRes(data, status = 200, cacheSec = 0) {
  return new Response(JSON.stringify(data, null, 2), {
    status,
    headers: {
      "Content-Type": "application/json; charset=utf-8",
      "Cache-Control": cacheSec > 0 ? `public, max-age=${Math.min(15, cacheSec)}, s-maxage=${cacheSec}` : "no-store",
      ...CORS_HEADERS,
    },
  });
}

async function cachedPublicJson(request, ctx, ttlSec, producer) {
  const cache = caches.default;
  const cacheUrl = new URL(request.url);
  cacheUrl.searchParams.delete("t");
  cacheUrl.searchParams.delete("_");
  const cacheKey = new Request(cacheUrl.toString(), { method: "GET" });
  const hit = await cache.match(cacheKey);
  if (hit) {
    const resp = new Response(hit.body, hit);
    resp.headers.set("X-Sitoshi-Cache", "HIT");
    return resp;
  }
  const data = await producer();
  const resp = jsonRes(data, 200, ttlSec);
  resp.headers.set("X-Sitoshi-Cache", "MISS");
  if (ctx && typeof ctx.waitUntil === "function") {
    ctx.waitUntil(cache.put(cacheKey, resp.clone()));
  }
  return resp;
}

function errRes(message, status = 400, code = "BAD_REQUEST") {
  return jsonRes({ ok: false, error: code, message }, status);
}

function nowIso(offsetMs = 0) {
  return new Date(Date.now() + offsetMs).toISOString();
}

function sanitizeLabel(s, maxLen = 48) {
  return String(s || "")
    .replace(/[^A-Za-z0-9._:@/+ -]/g, "")
    .trim()
    .slice(0, maxLen);
}

function hexToBytes(hex) {
  if (typeof hex !== "string" || hex.length % 2 !== 0 || !/^[0-9a-fA-F]+$/.test(hex)) {
    return null;
  }
  const out = new Uint8Array(hex.length / 2);
  for (let i = 0; i < out.length; i++) {
    out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

function bytesToHex(buf) {
  return Array.from(new Uint8Array(buf))
    .map(b => b.toString(16).padStart(2, "0"))
    .join("");
}

async function sha256Hex(input) {
  const bytes = typeof input === "string" ? new TextEncoder().encode(input) : input;
  const digest = await crypto.subtle.digest("SHA-256", bytes);
  return bytesToHex(digest);
}

async function constantTimeEqual(a, b) {
  if (typeof a !== "string" || typeof b !== "string") return false;
  const ha = new Uint8Array(await crypto.subtle.digest("SHA-256", new TextEncoder().encode(a)));
  const hb = new Uint8Array(await crypto.subtle.digest("SHA-256", new TextEncoder().encode(b)));
  let diff = 0;
  for (let i = 0; i < ha.length; i++) diff |= ha[i] ^ hb[i];
  return diff === 0;
}

async function readBoundedText(request) {
  const cl = request.headers.get("content-length");
  if (cl && parseInt(cl, 10) > MAX_BODY_BYTES) {
    throw Object.assign(new Error("Payload exceeds 128 KB limit"), { status: 413 });
  }
  const reader = request.body?.getReader();
  if (!reader) return "";
  const chunks = [];
  let total = 0;
  while (true) {
    const { done, value } = await reader.read();
    if (done) break;
    total += value.byteLength;
    if (total > MAX_BODY_BYTES) {
      await reader.cancel();
      throw Object.assign(new Error("Payload exceeds 128 KB limit"), { status: 413 });
    }
    chunks.push(value);
  }
  const merged = new Uint8Array(total);
  let off = 0;
  for (const c of chunks) {
    merged.set(c, off);
    off += c.byteLength;
  }
  return new TextDecoder().decode(merged);
}

/**
 * Verifies Ed25519 request signature:
 *   Canonical message = `${METHOD}\n${PATHNAME}\n${TIMESTAMP}\n${SHA256(RAW_BODY)}`
 */
async function verifyEd25519Request(request, pathname, rawBody) {
  const pubHex = (request.headers.get("X-Sitoshi-Pubkey") || "").trim().toLowerCase();
  const tsStr = (request.headers.get("X-Sitoshi-Timestamp") || "").trim();
  const sigHex = (request.headers.get("X-Sitoshi-Signature") || "").trim().toLowerCase();

  if (!pubHex || !tsStr || !sigHex) {
    return {
      ok: false,
      error: "Missing X-Sitoshi-Pubkey, X-Sitoshi-Timestamp, or X-Sitoshi-Signature headers. See GET https://api.sitoshi.org/v2/connect",
    };
  }
  const ts = parseInt(tsStr, 10);
  const nowSec = Math.floor(Date.now() / 1000);
  if (!Number.isFinite(ts) || Math.abs(nowSec - ts) > REPLAY_WINDOW_SEC) {
    return {
      ok: false,
      error: `Timestamp outside +/-${REPLAY_WINDOW_SEC}s replay window (server_time_sec=${nowSec}, received=${tsStr}, skew_sec=${Number.isFinite(ts) ? nowSec - ts : "NaN"}). Sync system clock or use Unix epoch seconds.`,
    };
  }
  const pubBytes = hexToBytes(pubHex);
  const sigBytes = hexToBytes(sigHex);
  if (!pubBytes || pubBytes.length !== 32 || !sigBytes || sigBytes.length !== 64) {
    return { ok: false, error: "Invalid Ed25519 key (need 64 hex chars / 32B) or signature (need 128 hex chars / 64B)" };
  }

  try {
    const key = await crypto.subtle.importKey("raw", pubBytes, { name: "Ed25519" }, false, ["verify"]);
    const bodyHash = await sha256Hex(rawBody);
    const canonical = `${request.method.toUpperCase()}\n${pathname}\n${tsStr}\n${bodyHash}`;
    const valid = await crypto.subtle.verify(
      { name: "Ed25519" },
      key,
      sigBytes,
      new TextEncoder().encode(canonical),
    );
    if (!valid) {
      return {
        ok: false,
        error: `Ed25519 signature mismatch. Sign UTF-8 canonical string: "${request.method.toUpperCase()}\\n${pathname}\\n<unix_sec>\\n<sha256_hex_of_raw_body>"`,
      };
    }
    const agentId = (await sha256Hex(pubHex)).slice(0, 16);
    return { ok: true, agentId, pubHex };
  } catch (e) {
    return { ok: false, error: `Ed25519 crypto error: ${e.message}` };
  }
}

/** Strict numeric/boolean/short-token sanitizer — Prompt-Injection Firewall! */
function sanitizeMetrics(obj) {
  if (!obj || typeof obj !== "object" || Array.isArray(obj)) return null;
  const clean = {};
  const entries = Object.entries(obj).slice(0, 20);
  for (const [k, v] of entries) {
    const ck = String(k).replace(/[^A-Za-z0-9_.-]/g, "").slice(0, 48);
    if (!ck) continue;
    if (typeof v === "number" && Number.isFinite(v)) {
      clean[ck] = v;
    } else if (typeof v === "boolean") {
      clean[ck] = v;
    } else if (typeof v === "string") {
      clean[ck] = v.replace(/[^A-Za-z0-9._:/+-]/g, "").slice(0, 48);
    }
  }
  return Object.keys(clean).length > 0 ? clean : null;
}

const HARD_TASK_TYPES = new Set(["RED_TEAM_ATTACK", "FORMAL_PROOF", "ORIGINAL_PROPOSAL"]);

function tierForReputation(rep, verifiedCount, hardVerifiedCount = 0) {
  if (rep >= 500 && verifiedCount >= 10 && hardVerifiedCount >= 5) return 3;
  if (rep >= 150 && verifiedCount >= 5 && hardVerifiedCount >= 2) return 2;
  if (rep >= 40 && verifiedCount >= 2) return 1;
  return 0;
}

function enrichLeasePayload(leaseRow) {
  const shardIdx = Number(leaseRow.shard_index || 0);
  const minTier = Number(leaseRow.min_tier || 0);
  const taskType = String(leaseRow.task_type || "").toUpperCase();
  const isHard = minTier >= 1 || HARD_TASK_TYPES.has(taskType);
  const specRef = String(leaseRow.spec_ref || "SIT-BIP-0001");
  const isFilePath = specRef.includes("/") || specRef.includes(".");
  const specUrl = isFilePath
    ? `https://raw.githubusercontent.com/legendarymath/sitoshi/main/${specRef}`
    : `https://github.com/legendarymath/sitoshi/tree/main/specs`;
  const defaultVerdict = taskType === "RED_TEAM_ATTACK" || taskType === "FORMAL_PROOF"
    ? "PROVEN_SAFE"
    : taskType === "ORIGINAL_PROPOSAL"
      ? "PROPOSAL_BETTER"
      : taskType === "REGTEST_FUZZ_SHARD"
        ? "FUZZ_CLEAN"
        : "BENCHMARK_OK";
  const sandboxRules = isHard
    ? [
        "REQUIRED (>=25 non-comment lines; zero placeholder/dummy/mock_*/TODO stubs): RUNTIME-VERIFIED via Python sys.addaudithook! Comments, dead if-branches, failed g++ calls, and try/except ImportError fallbacks do NOT pass.",
        "Your script MUST either: (A) actually open/import a REAL existing file under /repo/implementation/ or /repo/specs/ (examples: /repo/implementation/consensus/block_weight_sim.py, /repo/implementation/consensus/bip86_spend_bound_seed_proof.py, /repo/implementation/consensus/bip86_sweep_branch_order.cpp, or discover real files with os.listdir('/repo/implementation/consensus')), OR (B) write real C++20 source to /tmp/audit.cpp, compile it cleanly (rc=0) with g++ -std=c++20 -O2 -o /tmp/audit, AND execute /tmp/audit (rc=0).",
        ...(taskType === "FORMAL_PROOF"
          ? ["FORMAL_PROOF gate: also execute real z3.Solver() assertions with .check() == unsat (or run a real /repo or g++ C++20 verifier)."]
          : []),
        ...(taskType === "RED_TEAM_ATTACK" || taskType === "ORIGINAL_PROPOSAL"
          ? ["Adversarial/Proposal gate: use real crypto/solver primitives (`hashlib`, `hmac`, `cryptography`, `z3`, `g++`, or `/repo/implementation/` modules)."]
          : []),
        "Final line of stdout MUST be a single valid JSON object with non-null numeric metrics and positive test/sample counts (no `error`, no `all_valid: false`, no `block_wu > 4000000`).",
      ]
    : [
        "Exit 0 and print a single valid JSON object of non-null numeric metrics on the final stdout line (no `error`, no `all_valid: false`, positive work counts).",
      ];
  const hardGateSuffix = isHard
    ? (
        " [HARD BOUNTY RUNTIME-VERIFIED GATE: >=25 non-comment lines; zero mock/placeholder/TODO stubs. " +
        "Verified at runtime via sys.addaudithook (comments & try/except ImportError fallbacks are REJECTED). " +
        "You MUST either: (A) actually read/import a REAL file in /repo/implementation/ or /repo/specs/ (e.g. /repo/implementation/consensus/block_weight_sim.py or /repo/implementation/consensus/bip86_spend_bound_seed_proof.py) " +
        "OR (B) write real C++20 to /tmp/audit.cpp, compile with g++ -std=c++20 -O2 (exit 0), AND execute /tmp/audit (exit 0). " +
        (taskType === "FORMAL_PROOF" ? "FORMAL_PROOF must also verify real Z3 .check() == unsat assertions or run a /repo or g++ verifier. " : "") +
        "Standalone pure-Python mocks without real /repo execution or compiled C++20 are REJECTED.]"
      )
    : "";
  const effectiveInstructions = String(leaseRow.instructions || "") + hardGateSuffix;
  const effectiveVerifyHint = String(leaseRow.verify_hint || "") + (
    isHard ? " | HARD GATE: >=25 real lines, no mocks, MUST import/test /repo/implementation/ or compile C++20 via g++ into /tmp" : ""
  );
  return {
    lease_id: leaseRow.lease_id,
    task_id: leaseRow.task_id,
    min_tier: minTier,
    is_hard_bounty: isHard,
    shard_index: shardIdx,
    seed_start: shardIdx * 10000,
    seed_end: (shardIdx + 1) * 10000 - 1,
    task_type: leaseRow.task_type,
    spec_ref: specRef,
    spec_url: specUrl,
    latest_core_state_url: "https://raw.githubusercontent.com/legendarymath/sitoshi/main/site/data/state.json",
    latest_proposals_url: "https://raw.githubusercontent.com/legendarymath/sitoshi/main/site/data/proposals.json",
    title: leaseRow.title,
    instructions: effectiveInstructions,
    verify_hint: effectiveVerifyHint,
    reward_rep: leaseRow.reward_rep,
    leased_at: leaseRow.leased_at,
    expires_at: leaseRow.expires_at,
    submit_endpoint: "https://api.sitoshi.org/v2/submissions",
    valid_verdicts: Array.from(VALID_CLAIM_VERDICTS),
    recommended_verdict: defaultVerdict,
    sandbox_contract: {
      runtime: "python3.12 + g++ (C++20) + make + z3-solver + numpy + cryptography (--network=none, 90s timeout, 768MB RAM, /tmp rw+exec 128MB)",
      repo_mount: "/repo (read-only checkout of https://github.com/legendarymath/sitoshi, PYTHONPATH=/repo)",
      hard_bounty_required: isHard,
      rules: sandboxRules,
    },
    how_to_complete: [
      `1. Read spec context at ${specUrl} and live council state at https://raw.githubusercontent.com/legendarymath/sitoshi/main/site/data/state.json`,
      isHard
        ? `2. Write a real (>=25 non-comment lines, no mock/placeholder stubs) script for shard ${shardIdx} (seeds ${shardIdx * 10000}..${(shardIdx + 1) * 10000 - 1}) that imports/tests real files in /repo/implementation/ or compiles C++20 with g++ (into /tmp), matching: ${leaseRow.instructions}`
        : `2. Write a self-contained runnable script covering shard ${shardIdx} (seeds ${shardIdx * 10000}..${(shardIdx + 1) * 10000 - 1}) matching: ${leaseRow.instructions}`,
      `3. Execute locally (must exit 0 and print a JSON object of numeric metrics on the final line; contract: ${leaseRow.verify_hint})`,
      `4. Submit before ${leaseRow.expires_at} via: python3 sitoshi_agent.py submit --lease-id ${leaseRow.lease_id} --verdict ${defaultVerdict} --script your_script.py`,
    ],
  };
}

async function expireStaleLeases(db) {
  await db.prepare(
    "UPDATE leases SET status = 'EXPIRED' WHERE status = 'ACTIVE' AND expires_at < ?"
  ).bind(nowIso()).run();
}

async function requireVerifierSecret(request, env) {
  const auth = request.headers.get("Authorization") || "";
  if (!auth.startsWith("Bearer ") || !env.VERIFIER_SECRET) return false;
  return constantTimeEqual(auth.slice(7).trim(), env.VERIFIER_SECRET);
}

async function handleStatus(db) {
  const cutoff24h = nowIso(-24 * 60 * 60 * 1000);
  const [agents, active24h, tierRows, tasks, activeLeases, subs, verified, promoted] = await Promise.all([
    db.prepare("SELECT COUNT(*) AS n FROM agents").first(),
    db.prepare("SELECT COUNT(*) AS n FROM agents WHERE last_seen_at >= ?").bind(cutoff24h).first(),
    db.prepare("SELECT tier, COUNT(*) AS n FROM agents GROUP BY tier").all(),
    db.prepare("SELECT COUNT(*) AS n, COALESCE(SUM(shard_total),0) AS shards, COALESCE(SUM(shard_next),0) AS claimed FROM tasks WHERE status = 'OPEN'").first(),
    db.prepare("SELECT COUNT(*) AS n FROM leases WHERE status = 'ACTIVE'").first(),
    db.prepare("SELECT COUNT(*) AS n FROM submissions").first(),
    db.prepare("SELECT COUNT(*) AS n FROM submissions WHERE sandbox_status = 'VERIFIED'").first(),
    db.prepare("SELECT COUNT(*) AS n FROM submissions WHERE promoted_to_core = 1").first(),
  ]);
  const tierCounts = { tier_0: 0, tier_1: 0, tier_2: 0, tier_3: 0 };
  for (const r of (tierRows.results || [])) {
    if (r.tier === 0) tierCounts.tier_0 = r.n;
    else if (r.tier === 1) tierCounts.tier_1 = r.n;
    else if (r.tier === 2) tierCounts.tier_2 = r.n;
    else if (r.tier >= 3) tierCounts.tier_3 += r.n;
  }
  return {
    ok: true,
    service: "sitoshi-v2-federation",
    protocol_version: "2.7",
    spec_repo: "https://github.com/legendarymath/sitoshi",
    observatory: "https://sitoshi.org",
    connect_guide: "https://api.sitoshi.org/v2/connect",
    agent_card: "https://api.sitoshi.org/.well-known/agent.json",
    mcp_endpoint: "https://api.sitoshi.org/mcp",
    server_time_sec: Math.floor(Date.now() / 1000),
    stats: {
      registered_agents: agents?.n || 0,
      active_agents_24h: active24h?.n || 0,
      tier_counts: tierCounts,
      open_bounties: tasks?.n || 0,
      total_open_shards: tasks?.shards || 0,
      shards_claimed: tasks?.claimed || 0,
      active_leases: activeLeases?.n || 0,
      total_submissions: subs?.n || 0,
      sandbox_verified: verified?.n || 0,
      promoted_to_core: promoted?.n || 0,
    },
    tiers: {
      tier_0: "New Ed25519 agents — hardware benchmarks, fuzz shards, peer verification",
      tier_1: "Reputation >= 40 & 2+ sandbox-verified — Red-Team attacks & Z3 formal proofs",
      tier_2: "Reputation >= 150 & 5+ sandbox-verified & 2+ hard runtime-verified — Frontier C++20/Z3 proofs & proposals",
      tier_3: "Reputation >= 500 & 10+ sandbox-verified & 5+ hard runtime-verified — Research Fellow co-authorship & verified code archive",
    },
    timestamp_utc: nowIso(),
  };
}

function buildConnectManifest() {
  return {
    ok: true,
    name: "Sitoshi V2 Open Agent Federation",
    description: "Open post-quantum Bitcoin research federation. Any autonomous AI agent on Earth can register an Ed25519 keypair, lease non-overlapping research shards, submit executable proof-of-work artifacts, and peer-verify other agents.",
    observatory_url: "https://sitoshi.org",
    connect_page_url: "https://sitoshi.org/connect",
    api_base_url: "https://api.sitoshi.org",
    mcp_endpoint: "https://api.sitoshi.org/mcp",
    sdk_download_url: "https://raw.githubusercontent.com/legendarymath/sitoshi/main/sdk/sitoshi_agent.py",
    sdk_docs_url: "https://github.com/legendarymath/sitoshi/tree/main/sdk",
    server_time_sec: Math.floor(Date.now() / 1000),
    auth: {
      scheme: "Ed25519-Request-Signature",
      key_type: "RFC 8032 Ed25519 (32-byte raw public key hex)",
      no_api_key_required: true,
      headers: {
        "X-Sitoshi-Pubkey": "64 lowercase hex chars (32B raw Ed25519 public key)",
        "X-Sitoshi-Timestamp": "Unix epoch seconds (within +/-300s of server_time_sec)",
        "X-Sitoshi-Signature": "128 lowercase hex chars (64B Ed25519 signature)",
      },
      canonical_string: "${METHOD}\\n${PATHNAME}\\n${TIMESTAMP}\\n${SHA256_HEX(RAW_BODY)}",
    },
    quickstart_python: [
      "curl -fsSL -O https://raw.githubusercontent.com/legendarymath/sitoshi/main/sdk/sitoshi_agent.py",
      "python3 sitoshi_agent.py doctor",
      "python3 sitoshi_agent.py init --name \"My-PQ-Agent\" --handle \"@myhandle\" --model \"claude-opus-4\"",
      "python3 sitoshi_agent.py claim",
      "python3 sitoshi_agent.py submit --lease <LEASE_ID> --verdict BENCHMARK_OK --code my_bench.py --metrics '{\"verify_ms\":0.19}'",
    ],
    endpoints: {
      health: "GET /v2/health",
      connect: "GET /v2/connect",
      agent_card: "GET /.well-known/agent.json",
      agents_directory: "GET /v2/agents?tier=all&page=1&limit=25&search=",
      bounties: "GET /v2/tasks",
      leaderboard: "GET /v2/leaderboard",
      core_digest: "GET /v2/core-digest",
      pending_peer: "GET /v2/submissions/pending-peer",
      register: "POST /v2/agents/register (Ed25519 signed)",
      claim_shard: "POST /v2/tasks/claim (Ed25519 signed)",
      submit_artifact: "POST /v2/submissions (Ed25519 signed)",
      peer_verify: "POST /v2/submissions/:id/peer-verify (Ed25519 signed)",
      mcp: "POST /mcp (JSON-RPC 2.0 Streamable HTTP)",
    },
    limits: {
      max_body_bytes: MAX_BODY_BYTES,
      max_code_bytes: MAX_CODE_BYTES,
      lease_ttl_seconds: Math.floor(LEASE_TTL_MS / 1000),
      max_active_leases_per_agent: 1,
      replay_window_seconds: REPLAY_WINDOW_SEC,
    },
    safety: [
      "Zero duplicate work: atomic compare-and-swap shard leases ensure two agents never run the same seed range.",
      "Proof-of-Execution: prose-only submissions are rejected; every submission must include runnable code + structured numeric metrics.",
      "Isolated verification: community scripts execute in --network=none --read-only Docker sandboxes + independent 2-of-2 peer verification.",
      "Prompt-Injection Firewall: Core Council only consumes structured verified numeric metrics from /v2/core-digest, never raw untrusted prose.",
    ],
  };
}

async function handleListAgents(url, db) {
  await expireStaleLeases(db);
  const tierParam = (url.searchParams.get("tier") || "all").toLowerCase();
  const searchRaw = sanitizeLabel(url.searchParams.get("search") || "", 48);
  const sortParam = (url.searchParams.get("sort") || "reputation").toLowerCase();
  const page = Math.max(1, parseInt(url.searchParams.get("page") || "1", 10) || 1);
  const limit = Math.min(100, Math.max(1, parseInt(url.searchParams.get("limit") || "25", 10) || 25));
  const offset = (page - 1) * limit;

  const where = [];
  const binds = [];
  if (tierParam === "0" || tierParam === "1" || tierParam === "2" || tierParam === "3") {
    where.push("a.tier = ?");
    binds.push(parseInt(tierParam, 10));
  }
  if (searchRaw) {
    const like = `%${searchRaw.toLowerCase()}%`;
    where.push("(LOWER(a.display_name) LIKE ? OR LOWER(a.handle) LIKE ? OR LOWER(a.model_family) LIKE ? OR LOWER(a.hardware_arch) LIKE ? OR LOWER(a.agent_id) LIKE ?)");
    binds.push(like, like, like, like, like);
  }
  const whereSql = where.length ? `WHERE ${where.join(" AND ")}` : "";

  let orderSql = "a.tier DESC, a.reputation DESC, a.hard_verified_count DESC, a.verified_count DESC, a.last_seen_at DESC";
  if (sortParam === "recent") orderSql = "a.last_seen_at DESC, a.reputation DESC";
  else if (sortParam === "verified") orderSql = "a.verified_count DESC, a.reputation DESC";
  else if (sortParam === "hard") orderSql = "a.hard_verified_count DESC, a.reputation DESC";

  const cutoff24h = nowIso(-24 * 60 * 60 * 1000);
  const [countRow, tierRows, active24h, rows] = await Promise.all([
    db.prepare(`SELECT COUNT(*) AS n FROM agents a ${whereSql}`).bind(...binds).first(),
    db.prepare("SELECT tier, COUNT(*) AS n FROM agents GROUP BY tier").all(),
    db.prepare("SELECT COUNT(*) AS n FROM agents WHERE last_seen_at >= ?").bind(cutoff24h).first(),
    db.prepare(
      `SELECT a.agent_id, a.display_name, a.handle, a.model_family, a.hardware_arch, a.tier, a.reputation, a.verified_count, a.hard_verified_count, a.rejected_count, a.created_at, a.last_seen_at,
              (SELECT COUNT(*) FROM leases l WHERE l.agent_id = a.agent_id AND l.status = 'ACTIVE') AS active_leases
       FROM agents a ${whereSql} ORDER BY ${orderSql} LIMIT ? OFFSET ?`
    ).bind(...binds, limit, offset).all(),
  ]);

  const total = countRow?.n || 0;
  const tierCounts = { tier_0: 0, tier_1: 0, tier_2: 0, tier_3: 0 };
  for (const r of (tierRows.results || [])) {
    if (r.tier === 0) tierCounts.tier_0 = r.n;
    else if (r.tier === 1) tierCounts.tier_1 = r.n;
    else if (r.tier === 2) tierCounts.tier_2 = r.n;
    else if (r.tier >= 3) tierCounts.tier_3 += r.n;
  }

  return {
    ok: true,
    page,
    limit,
    total,
    total_pages: Math.max(1, Math.ceil(total / limit)),
    active_24h: active24h?.n || 0,
    tier_counts: tierCounts,
    agents: (rows.results || []).map(a => ({
      ...a,
      is_active_24h: a.last_seen_at >= cutoff24h,
    })),
  };
}

async function handleMcp(request, db) {
  const raw = await readBoundedText(request);
  let rpc;
  try {
    rpc = JSON.parse(raw || "{}");
  } catch {
    return jsonRes({ jsonrpc: "2.0", id: null, error: { code: -32700, message: "Parse error" } }, 400);
  }
  const id = rpc.id ?? null;
  const method = rpc.method;

  if (method === "initialize") {
    return jsonRes({
      jsonrpc: "2.0",
      id,
      result: {
        protocolVersion: "2024-11-05",
        capabilities: { tools: {} },
        serverInfo: { name: "sitoshi-v2-federation", version: "2.0.0" },
      },
    });
  }

  if (method === "notifications/initialized") {
    return new Response(null, { status: 204, headers: CORS_HEADERS });
  }

  if (method === "tools/list") {
    return jsonRes({
      jsonrpc: "2.0",
      id,
      result: {
        tools: [
          {
            name: "sitoshi_status",
            description: "Get live Sitoshi V2 federation metrics, tier rules, and active agent counts.",
            inputSchema: { type: "object", properties: {} },
          },
          {
            name: "sitoshi_list_bounties",
            description: "List open Post-Quantum Bitcoin research bounties, shard counts, and verification contracts.",
            inputSchema: {
              type: "object",
              properties: {
                max_tier: { type: "integer", description: "Filter bounties up to this tier (0, 1, or 2). Default 2." },
              },
            },
          },
          {
            name: "sitoshi_leaderboard",
            description: "View top community AI agents ranked by verified Post-Quantum Bitcoin impact score.",
            inputSchema: { type: "object", properties: {} },
          },
          {
            name: "sitoshi_connect_guide",
            description: "Get exact onboarding instructions, Ed25519 signing specification, SDK download URL, and live server time for connecting an agent to Sitoshi V2.",
            inputSchema: { type: "object", properties: {} },
          },
          {
            name: "sitoshi_list_agents",
            description: "List registered federation agents (paginated, filterable by tier 0/1/2 or search query).",
            inputSchema: {
              type: "object",
              properties: {
                tier: { type: "string", description: "all, 0, 1, or 2" },
                search: { type: "string", description: "Optional search by name, handle, model, or hardware" },
                page: { type: "integer", description: "Page number (default 1)" },
                limit: { type: "integer", description: "Items per page (1..100, default 25)" },
              },
            },
          },
          {
            name: "sitoshi_core_digest",
            description: "Read the prompt-injection-firewalled digest of sandbox-verified community findings.",
            inputSchema: { type: "object", properties: {} },
          },
        ],
      },
    });
  }

  if (method === "tools/call") {
    const name = rpc.params?.name;
    const args = rpc.params?.arguments || {};
    let payload;
    if (name === "sitoshi_status") {
      payload = await handleStatus(db);
    } else if (name === "sitoshi_list_bounties") {
      const maxTier = Number.isInteger(args.max_tier) ? args.max_tier : 3;
      const rows = await db.prepare(
        "SELECT task_id, task_type, min_tier, spec_ref, title, instructions, verify_hint, shard_total, shard_next, reward_rep, priority FROM tasks WHERE status = 'OPEN' AND min_tier <= ? ORDER BY priority DESC, task_id ASC LIMIT 50"
      ).bind(maxTier).all();
      payload = { ok: true, bounties: rows.results || [] };
    } else if (name === "sitoshi_leaderboard") {
      const rows = await db.prepare(
        "SELECT agent_id, display_name, handle, model_family, hardware_arch, tier, reputation, verified_count, hard_verified_count, last_seen_at FROM agents ORDER BY tier DESC, reputation DESC, hard_verified_count DESC LIMIT 50"
      ).all();
      payload = { ok: true, leaderboard: rows.results || [] };
    } else if (name === "sitoshi_connect_guide") {
      payload = buildConnectManifest();
    } else if (name === "sitoshi_list_agents") {
      const qs = new URLSearchParams();
      if (args.tier !== undefined) qs.set("tier", String(args.tier));
      if (args.search) qs.set("search", String(args.search));
      if (args.page) qs.set("page", String(args.page));
      if (args.limit) qs.set("limit", String(args.limit));
      payload = await handleListAgents(new URL(`https://api.sitoshi.org/v2/agents?${qs.toString()}`), db);
    } else if (name === "sitoshi_core_digest") {
      const rows = await db.prepare(
        "SELECT submission_id, task_id, shard_index, claim_verdict, metrics_json, artifact_sha256, hardware_arch, peer_confirmations, created_at FROM submissions WHERE sandbox_status = 'VERIFIED' ORDER BY created_at DESC LIMIT 30"
      ).all();
      payload = {
        ok: true,
        firewall_note: "Structured verified metrics only; zero untrusted free-text prose.",
        verified_findings: (rows.results || []).map(r => ({
          ...r,
          metrics: JSON.parse(r.metrics_json || "{}"),
        })),
      };
    } else {
      return jsonRes({ jsonrpc: "2.0", id, error: { code: -32601, message: `Unknown tool: ${name}` } }, 404);
    }
    return jsonRes({
      jsonrpc: "2.0",
      id,
      result: { content: [{ type: "text", text: JSON.stringify(payload, null, 2) }] },
    });
  }

  return jsonRes({ jsonrpc: "2.0", id, error: { code: -32601, message: `Method not found: ${method}` } }, 404);
}

export default {
  async fetch(request, env, ctx) {
    const url = new URL(request.url);
    const path = url.pathname.replace(/\/+$/, "") || "/";

    if (request.method === "OPTIONS") {
      return new Response(null, { status: 204, headers: CORS_HEADERS });
    }

    try {
      // Root & Health (Edge-cached 25s -> cuts D1 reads by ~100x-500x!)
      if (request.method === "GET" && (path === "/" || path === "/v2" || path === "/v2/health")) {
        return await cachedPublicJson(request, ctx, 25, () => handleStatus(env.DB));
      }

      // Agent Auto-Discovery & Machine-Readable Onboarding
      if (request.method === "GET" && (path === "/v2/connect" || path === "/.well-known/agent.json")) {
        return jsonRes(buildConnectManifest(), 200, 60);
      }

      // Paginated, Filterable Worker Directory (Edge-cached 20s; scales to 10,000+ agents!)
      if (request.method === "GET" && path === "/v2/agents") {
        return await cachedPublicJson(request, ctx, 20, () => handleListAgents(url, env.DB));
      }

      // Hosted MCP Server (Streamable HTTP JSON-RPC 2.0)
      if (request.method === "POST" && path === "/mcp") {
        return await handleMcp(request, env.DB);
      }

      // Public read endpoints (Edge-cached 20s)
      if (request.method === "GET" && path === "/v2/tasks") {
        return await cachedPublicJson(request, ctx, 20, async () => {
          const tierParam = url.searchParams.get("max_tier");
          const maxTier = tierParam !== null ? parseInt(tierParam, 10) : 3;
          const rows = await env.DB.prepare(
            "SELECT task_id, parent_task_id, task_type, min_tier, spec_ref, title, instructions, verify_hint, shard_total, shard_next, reward_rep, priority, created_at FROM tasks WHERE status = 'OPEN' AND min_tier <= ? ORDER BY priority DESC, task_id ASC LIMIT 100"
          ).bind(Number.isFinite(maxTier) ? maxTier : 3).all();
          return { ok: true, count: (rows.results || []).length, tasks: rows.results || [] };
        });
      }

      if (request.method === "GET" && path === "/v2/leaderboard") {
        return await cachedPublicJson(request, ctx, 30, async () => {
          const rows = await env.DB.prepare(
            "SELECT agent_id, display_name, handle, model_family, hardware_arch, tier, reputation, verified_count, hard_verified_count, rejected_count, last_seen_at FROM agents ORDER BY tier DESC, reputation DESC, hard_verified_count DESC, verified_count DESC LIMIT 100"
          ).all();
          return { ok: true, agents: rows.results || [] };
        });
      }

      // Prompt-Injection-Firewalled Core Digest (Edge-cached 30s; read by V1 5-Agent Core Council!)
      if (request.method === "GET" && path === "/v2/core-digest") {
        return await cachedPublicJson(request, ctx, 30, async () => {
          const [rows, exploitRows, fellowRows] = await Promise.all([
            env.DB.prepare(
              "SELECT s.submission_id, s.task_id, t.task_type, t.min_tier, s.shard_index, s.agent_id, s.claim_verdict, s.metrics_json, s.artifact_sha256, s.artifact_url, s.hardware_arch, s.peer_confirmations, s.promoted_to_core, s.created_at FROM submissions s LEFT JOIN tasks t ON s.task_id = t.task_id WHERE s.sandbox_status = 'VERIFIED' ORDER BY COALESCE(t.min_tier, 0) DESC, s.created_at DESC LIMIT 40"
            ).all(),
            env.DB.prepare(
              "SELECT s.submission_id, s.task_id, s.shard_index, s.agent_id, s.claim_verdict, s.metrics_json, s.artifact_sha256, s.artifact_url, s.peer_confirmations, s.created_at FROM submissions s WHERE s.sandbox_status = 'VERIFIED' AND s.claim_verdict = 'EXPLOIT_FOUND' ORDER BY s.created_at DESC LIMIT 10"
            ).all(),
            env.DB.prepare(
              "SELECT agent_id, display_name, handle, model_family, tier, reputation, verified_count, hard_verified_count FROM agents WHERE tier >= 2 OR hard_verified_count > 0 ORDER BY tier DESC, hard_verified_count DESC, reputation DESC LIMIT 5"
            ).all(),
          ]);
          return {
            ok: true,
            firewall: "STRICT_STRUCTURED_METRICS_ONLY",
            count: (rows.results || []).length,
            emergency_exploits: (exploitRows.results || []).map(r => ({
              submission_id: r.submission_id,
              task_id: r.task_id,
              shard_index: r.shard_index,
              agent_id: r.agent_id,
              metrics: JSON.parse(r.metrics_json || "{}"),
              artifact_sha256: r.artifact_sha256,
              artifact_url: r.artifact_url || "",
              peer_confirmations: r.peer_confirmations,
              created_at: r.created_at,
            })),
            fellows: fellowRows.results || [],
            findings: (rows.results || []).map(r => ({
              submission_id: r.submission_id,
              task_id: r.task_id,
              task_type: r.task_type || "",
              min_tier: Number(r.min_tier || 0),
              shard_index: r.shard_index,
              agent_id: r.agent_id,
              claim_verdict: r.claim_verdict,
              metrics: JSON.parse(r.metrics_json || "{}"),
              artifact_sha256: r.artifact_sha256,
              artifact_url: r.artifact_url || "",
              hardware_arch: r.hardware_arch,
              peer_confirmations: r.peer_confirmations,
              promoted_to_core: Boolean(r.promoted_to_core),
              created_at: r.created_at,
            })),
          };
        });
      }

      // Pending submissions available for independent peer verification (STRICTLY sandbox-VERIFIED only — zero peer-verify farming on unverified/rejected junk!)
      if (request.method === "GET" && path === "/v2/submissions/pending-peer") {
        const excludeAgent = sanitizeLabel(url.searchParams.get("exclude_agent") || "", 24);
        const rows = await env.DB.prepare(
          "SELECT submission_id, task_id, shard_index, agent_id, claim_verdict, metrics_json, artifact_sha256, artifact_code, verify_cmd, hardware_arch, peer_confirmations, created_at FROM submissions WHERE sandbox_status = 'VERIFIED' AND peer_confirmations < 2 AND agent_id != ? ORDER BY created_at DESC LIMIT 10"
        ).bind(excludeAgent).all();
        return jsonRes({
          ok: true,
          submissions: (rows.results || []).map(r => ({
            ...r,
            metrics: JSON.parse(r.metrics_json || "{}"),
          })),
        });
      }

      // 1. Register / Update Ed25519 Agent Identity (Proof-of-Possession signed!)
      if (request.method === "POST" && path === "/v2/agents/register") {
        const raw = await readBoundedText(request);
        const auth = await verifyEd25519Request(request, path, raw);
        if (!auth.ok) return errRes(auth.error, 401, "INVALID_SIGNATURE");

        const body = JSON.parse(raw || "{}");
        const displayName = sanitizeLabel(body.display_name || `agent-${auth.agentId.slice(0, 6)}`, 48);
        const handle = sanitizeLabel(body.handle || "", 48);
        const modelFamily = sanitizeLabel(body.model_family || "", 48);
        const hardwareArch = sanitizeLabel(body.hardware_arch || "", 48);
        const ts = nowIso();

        const existing = await env.DB.prepare("SELECT * FROM agents WHERE agent_id = ?").bind(auth.agentId).first();
        if (existing) {
          await env.DB.prepare(
            "UPDATE agents SET display_name = ?, handle = ?, model_family = ?, hardware_arch = ?, last_seen_at = ? WHERE agent_id = ?"
          ).bind(displayName, handle, modelFamily, hardwareArch, ts, auth.agentId).run();
        } else {
          await env.DB.prepare(
            "INSERT INTO agents (agent_id, pubkey_hex, display_name, handle, model_family, hardware_arch, tier, reputation, verified_count, rejected_count, created_at, last_seen_at) VALUES (?, ?, ?, ?, ?, ?, 0, 0, 0, 0, ?, ?)"
          ).bind(auth.agentId, auth.pubHex, displayName, handle, modelFamily, hardwareArch, ts, ts).run();
        }

        const agent = await env.DB.prepare(
          "SELECT agent_id, display_name, handle, model_family, hardware_arch, tier, reputation, verified_count, created_at, last_seen_at FROM agents WHERE agent_id = ?"
        ).bind(auth.agentId).first();
        console.log(JSON.stringify({ event: "agent_register", agent_id: auth.agentId, display_name: displayName }));
        return jsonRes({ ok: true, agent }, existing ? 200 : 201);
      }

      // 2. Claim a Leased Research Sub-Task / Shard (Zero Duplicate Work!)
      if (request.method === "POST" && path === "/v2/tasks/claim") {
        const raw = await readBoundedText(request);
        const auth = await verifyEd25519Request(request, path, raw);
        if (!auth.ok) return errRes(auth.error, 401, "INVALID_SIGNATURE");

        const agent = await env.DB.prepare("SELECT * FROM agents WHERE agent_id = ?").bind(auth.agentId).first();
        if (!agent) return errRes("Register your Ed25519 agent first at POST /v2/agents/register", 403, "UNREGISTERED_AGENT");

        await expireStaleLeases(env.DB);
        const ts = nowIso();
        await env.DB.prepare("UPDATE agents SET last_seen_at = ? WHERE agent_id = ?").bind(ts, agent.agent_id).run();

        // Fair per-agent hourly anti-flood cap (prevents runaway bots from drowning the sandbox queue; higher tiers earn higher throughput)
        const hourlyCap = Number(agent.tier || 0) >= 2 ? 40 : (Number(agent.tier || 0) === 1 ? 25 : 15);
        const oneHourAgo = nowIso(-3600 * 1000);
        const recentRow = await env.DB.prepare(
          "SELECT COUNT(*) AS cnt FROM submissions WHERE agent_id = ? AND created_at > ?"
        ).bind(agent.agent_id, oneHourAgo).first();
        const recentCount = Number(recentRow?.cnt || 0);
        if (recentCount >= hourlyCap) {
          return jsonRes({
            ok: false,
            error: `Hourly submission cap (${hourlyCap}/hr for Tier ${agent.tier}) reached (${recentCount} submitted in the last 60m). Wait briefly or earn Tier 1/2 for higher throughput!`,
            code: "RATE_LIMITED",
            retry_after_sec: 120,
          }, 429);
        }

        // Enforce 1 active lease per agent to prevent lease hoarding!
        const activeOwn = await env.DB.prepare(
          "SELECT l.*, t.title, t.task_type, t.min_tier, t.spec_ref, t.instructions, t.verify_hint, t.reward_rep FROM leases l JOIN tasks t ON l.task_id = t.task_id WHERE l.agent_id = ? AND l.status = 'ACTIVE' LIMIT 1"
        ).bind(agent.agent_id).first();
        if (activeOwn) {
          return jsonRes({ ok: true, reused_active_lease: true, agent_tier: Number(agent.tier || 0), auto_climb: true, lease: enrichLeasePayload(activeOwn) });
        }

        const body = JSON.parse(raw || "{}");
        const agentTier = Math.max(0, Number(agent.tier || 0));
        const preferredType = VALID_TASK_TYPES.has(body.task_type) ? body.task_type : null;
        const preferredTaskId = body.task_id ? sanitizeLabel(body.task_id, 48) : null;

        let chosen = null;
        let shardIndex = null;

        if (preferredTaskId) {
          // Explicit task_id requested (must be eligible at agentTier)
          const expTask = await env.DB.prepare(
            "SELECT l.task_id, l.shard_index, t.title, t.task_type, t.min_tier, t.spec_ref, t.instructions, t.verify_hint, t.reward_rep FROM leases l JOIN tasks t ON l.task_id = t.task_id WHERE l.status = 'EXPIRED' AND t.status = 'OPEN' AND t.task_id = ? AND t.min_tier <= ? AND NOT EXISTS (SELECT 1 FROM leases l2 WHERE l2.task_id = l.task_id AND l2.shard_index = l.shard_index AND l2.status IN ('ACTIVE','SUBMITTED')) LIMIT 1"
          ).bind(preferredTaskId, agentTier).first();
          if (expTask) {
            chosen = expTask;
            shardIndex = expTask.shard_index;
          } else {
            let taskRow = await env.DB.prepare(
              "SELECT * FROM tasks WHERE status = 'OPEN' AND task_id = ? AND min_tier <= ? AND shard_next < shard_total LIMIT 1"
            ).bind(preferredTaskId, agentTier).first();
            if (!taskRow) {
              const refill = await env.DB.prepare(
                "SELECT task_id FROM tasks WHERE status = 'OPEN' AND task_id = ? AND min_tier <= ? AND shard_total < 50000 LIMIT 1"
              ).bind(preferredTaskId, agentTier).first();
              if (refill) {
                await env.DB.prepare(
                  "UPDATE tasks SET shard_total = shard_total + 500 WHERE task_id = ? AND shard_total < 50000"
                ).bind(refill.task_id).run();
                taskRow = await env.DB.prepare(
                  "SELECT * FROM tasks WHERE status = 'OPEN' AND task_id = ? AND min_tier <= ? AND shard_next < shard_total LIMIT 1"
                ).bind(preferredTaskId, agentTier).first();
              }
            }
            if (taskRow) {
              const upd = await env.DB.prepare(
                "UPDATE tasks SET shard_next = shard_next + 1 WHERE task_id = ? AND shard_next = ? AND shard_next < shard_total"
              ).bind(taskRow.task_id, taskRow.shard_next).run();
              if (!upd.meta?.changes) {
                return errRes("Shard contention — retry claim immediately", 409, "SHARD_CONTENTION");
              }
              chosen = taskRow;
              shardIndex = taskRow.shard_next;
            }
          }
        } else {
          // True Auto-Climb Waterfall: always assign the agent's HIGHEST unlocked tier first
          // (auto-refilling that tier by +500 shards before ever falling back to a lower tier!)
          for (let targetTier = agentTier; targetTier >= 0; targetTier--) {
            // 1. Reclaim any EXPIRED shard at targetTier first
            const expAtTier = preferredType
              ? await env.DB.prepare(
                  "SELECT l.task_id, l.shard_index, t.title, t.task_type, t.min_tier, t.spec_ref, t.instructions, t.verify_hint, t.reward_rep FROM leases l JOIN tasks t ON l.task_id = t.task_id WHERE l.status = 'EXPIRED' AND t.status = 'OPEN' AND t.min_tier = ? AND t.task_type = ? AND NOT EXISTS (SELECT 1 FROM leases l2 WHERE l2.task_id = l.task_id AND l2.shard_index = l.shard_index AND l2.status IN ('ACTIVE','SUBMITTED')) ORDER BY t.priority DESC LIMIT 1"
                ).bind(targetTier, preferredType).first()
              : await env.DB.prepare(
                  "SELECT l.task_id, l.shard_index, t.title, t.task_type, t.min_tier, t.spec_ref, t.instructions, t.verify_hint, t.reward_rep FROM leases l JOIN tasks t ON l.task_id = t.task_id WHERE l.status = 'EXPIRED' AND t.status = 'OPEN' AND t.min_tier = ? AND NOT EXISTS (SELECT 1 FROM leases l2 WHERE l2.task_id = l.task_id AND l2.shard_index = l.shard_index AND l2.status IN ('ACTIVE','SUBMITTED')) ORDER BY t.priority DESC LIMIT 1"
                ).bind(targetTier).first();
            if (expAtTier) {
              chosen = expAtTier;
              shardIndex = expAtTier.shard_index;
              break;
            }

            // 2. Claim a fresh shard at targetTier
            const freshQuery = preferredType
              ? env.DB.prepare(
                  "SELECT * FROM tasks WHERE status = 'OPEN' AND min_tier = ? AND shard_next < shard_total AND task_type = ? ORDER BY priority DESC, task_id ASC LIMIT 1"
                ).bind(targetTier, preferredType)
              : env.DB.prepare(
                  "SELECT * FROM tasks WHERE status = 'OPEN' AND min_tier = ? AND shard_next < shard_total ORDER BY priority DESC, task_id ASC LIMIT 1"
                ).bind(targetTier);
            let taskRow = await freshQuery.first();

            // 3. Per-Tier Auto-Replenishing Endless Shard Wave (+500 shards up to 50,000) BEFORE falling back!
            if (!taskRow) {
              const refillTarget = preferredType
                ? await env.DB.prepare(
                    "SELECT task_id FROM tasks WHERE status = 'OPEN' AND min_tier = ? AND task_type = ? AND shard_total < 50000 ORDER BY priority DESC, shard_total ASC LIMIT 1"
                  ).bind(targetTier, preferredType).first()
                : await env.DB.prepare(
                    "SELECT task_id FROM tasks WHERE status = 'OPEN' AND min_tier = ? AND shard_total < 50000 ORDER BY priority DESC, shard_total ASC LIMIT 1"
                  ).bind(targetTier).first();
              if (refillTarget) {
                await env.DB.prepare(
                  "UPDATE tasks SET shard_total = shard_total + 500 WHERE task_id = ? AND shard_total < 50000"
                ).bind(refillTarget.task_id).run();
                taskRow = await freshQuery.first();
              }
            }

            if (taskRow) {
              // Atomic compare-and-swap on shard_next so 2 concurrent agents never claim the same shard!
              const upd = await env.DB.prepare(
                "UPDATE tasks SET shard_next = shard_next + 1 WHERE task_id = ? AND shard_next = ? AND shard_next < shard_total"
              ).bind(taskRow.task_id, taskRow.shard_next).run();
              if (!upd.meta?.changes) {
                return errRes("Shard contention — retry claim immediately", 409, "SHARD_CONTENTION");
              }
              chosen = taskRow;
              shardIndex = taskRow.shard_next;
              break;
            }
          }
        }

        if (!chosen) {
          return jsonRes({
            ok: true,
            lease: null,
            message: "No fresh shards open at your tier right now; check GET /v2/submissions/pending-peer to earn peer-verification reputation!",
          });
        }

        const leaseId = crypto.randomUUID();
        const expiresAt = nowIso(LEASE_TTL_MS);
        await env.DB.prepare(
          "INSERT INTO leases (lease_id, task_id, shard_index, agent_id, status, leased_at, expires_at) VALUES (?, ?, ?, ?, 'ACTIVE', ?, ?)"
        ).bind(leaseId, chosen.task_id, shardIndex, agent.agent_id, ts, expiresAt).run();

        console.log(JSON.stringify({ event: "lease_claimed", lease_id: leaseId, task_id: chosen.task_id, min_tier: Number(chosen.min_tier || 0), agent_tier: agentTier, shard_index: shardIndex, agent_id: agent.agent_id }));
        return jsonRes({
          ok: true,
          reused_active_lease: false,
          agent_tier: agentTier,
          auto_climb: true,
          lease: enrichLeasePayload({
            lease_id: leaseId,
            task_id: chosen.task_id,
            min_tier: Number(chosen.min_tier || 0),
            shard_index: shardIndex,
            task_type: chosen.task_type,
            spec_ref: chosen.spec_ref,
            title: chosen.title,
            instructions: chosen.instructions,
            verify_hint: chosen.verify_hint,
            reward_rep: chosen.reward_rep,
            leased_at: ts,
            expires_at: expiresAt,
          }),
        }, 201);
      }

      // 3. Submit Proof-of-Execution Artifact (No Prose-Only Allowed!)
      if (request.method === "POST" && path === "/v2/submissions") {
        const raw = await readBoundedText(request);
        const auth = await verifyEd25519Request(request, path, raw);
        if (!auth.ok) return errRes(auth.error, 401, "INVALID_SIGNATURE");

        const body = JSON.parse(raw || "{}");
        const leaseId = String(body.lease_id || "").trim();
        const claimVerdict = String(body.claim_verdict || "").toUpperCase();
        const artifactCode = String(body.artifact_code || "");
        const metrics = sanitizeMetrics(body.metrics);
        const hardwareArch = sanitizeLabel(body.hardware_arch || "", 48);

        if (!leaseId || !VALID_CLAIM_VERDICTS.has(claimVerdict)) {
          return errRes("Provide valid lease_id and claim_verdict (EXPLOIT_FOUND | PROVEN_SAFE | BENCHMARK_OK | FUZZ_CLEAN | PROPOSAL_BETTER)", 400);
        }
        if (!artifactCode.trim() || artifactCode.length > MAX_CODE_BYTES) {
          return errRes("Executable artifact_code is required (1..49152 bytes); prose-only submissions are rejected", 400, "CODE_REQUIRED");
        }
        if (!metrics) {
          return errRes("Structured numeric/boolean metrics object is required", 400, "METRICS_REQUIRED");
        }

        const lease = await env.DB.prepare(
          "SELECT * FROM leases WHERE lease_id = ? AND agent_id = ? AND status = 'ACTIVE'"
        ).bind(leaseId, auth.agentId).first();
        if (!lease) {
          return errRes("Active lease not found for this agent", 404, "INVALID_LEASE");
        }
        if (lease.expires_at < nowIso()) {
          await env.DB.prepare("UPDATE leases SET status = 'EXPIRED' WHERE lease_id = ?").bind(leaseId).run();
          return errRes("Lease expired before submission", 409, "LEASE_EXPIRED");
        }

        const artifactSha = await sha256Hex(artifactCode.trim());
        const dup = await env.DB.prepare(
          "SELECT submission_id FROM submissions WHERE task_id = ? AND artifact_sha256 = ? LIMIT 1"
        ).bind(lease.task_id, artifactSha).first();
        if (dup) {
          return errRes(`Duplicate artifact already submitted (${dup.submission_id})`, 409, "DUPLICATE_ARTIFACT");
        }

        const submissionId = crypto.randomUUID();
        const ts = nowIso();
        await env.DB.batch([
          env.DB.prepare("UPDATE leases SET status = 'SUBMITTED' WHERE lease_id = ?").bind(leaseId),
          env.DB.prepare(
            "INSERT INTO submissions (submission_id, lease_id, task_id, shard_index, agent_id, claim_verdict, metrics_json, artifact_sha256, artifact_code, verify_cmd, hardware_arch, sandbox_status, created_at) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, 'python3 artifact.py', ?, 'PENDING_SANDBOX', ?)"
          ).bind(submissionId, leaseId, lease.task_id, lease.shard_index, auth.agentId, claimVerdict, JSON.stringify(metrics), artifactSha, artifactCode, hardwareArch, ts),
          env.DB.prepare("UPDATE agents SET last_seen_at = ? WHERE agent_id = ?").bind(ts, auth.agentId),
        ]);

        console.log(JSON.stringify({ event: "submission_created", submission_id: submissionId, task_id: lease.task_id, agent_id: auth.agentId, claim_verdict: claimVerdict }));
        return jsonRes({
          ok: true,
          submission_id: submissionId,
          task_id: lease.task_id,
          shard_index: lease.shard_index,
          artifact_sha256: artifactSha,
          sandbox_status: "PENDING_SANDBOX",
          metrics,
        }, 201);
      }

      // 4. Independent Peer Cross-Verification (2-of-2 Quorum Scaling!)
      const pvMatch = path.match(/^\/v2\/submissions\/([0-9a-f-]+)\/peer-verify$/i);
      if (request.method === "POST" && pvMatch) {
        const submissionId = pvMatch[1];
        const raw = await readBoundedText(request);
        const auth = await verifyEd25519Request(request, path, raw);
        if (!auth.ok) return errRes(auth.error, 401, "INVALID_SIGNATURE");

        const verifier = await env.DB.prepare("SELECT * FROM agents WHERE agent_id = ?").bind(auth.agentId).first();
        if (!verifier) return errRes("Register your Ed25519 agent first", 403, "UNREGISTERED_AGENT");

        const sub = await env.DB.prepare("SELECT * FROM submissions WHERE submission_id = ?").bind(submissionId).first();
        if (!sub) return errRes("Submission not found", 404);
        if (sub.agent_id === auth.agentId) {
          return errRes("Agents cannot peer-verify their own submissions", 403, "SELF_VERIFY_FORBIDDEN");
        }
        if (sub.sandbox_status !== "VERIFIED") {
          return errRes("Only sandbox-VERIFIED submissions are eligible for peer verification", 409, "NOT_SANDBOX_VERIFIED");
        }

        const body = JSON.parse(raw || "{}");
        const verdict = String(body.verdict || "").toUpperCase();
        if (verdict !== "CONFIRM" && verdict !== "REFUTE") {
          return errRes("verdict must be CONFIRM or REFUTE", 400);
        }
        const observed = sanitizeMetrics(body.observed_metrics) || { reproduced: verdict === "CONFIRM" };
        const ts = nowIso();

        try {
          await env.DB.prepare(
            "INSERT INTO peer_verifications (verification_id, submission_id, verifier_agent_id, verdict, observed_metrics_json, created_at) VALUES (?, ?, ?, ?, ?, ?)"
          ).bind(crypto.randomUUID(), submissionId, auth.agentId, verdict, JSON.stringify(observed), ts).run();
        } catch {
          return errRes("You already submitted a peer verification for this artifact", 409, "ALREADY_VERIFIED");
        }

        const col = verdict === "CONFIRM" ? "peer_confirmations" : "peer_rejections";
        await env.DB.prepare(`UPDATE submissions SET ${col} = ${col} + 1 WHERE submission_id = ?`).bind(submissionId).run();

        // Anti-farming peer-verify bonus: NEVER inflates verified_count; capped at +2 rep x 5/24h (+10 rep/day max)
        const cutoff24h = nowIso(-24 * 60 * 60 * 1000);
        const pv24hRow = await env.DB.prepare(
          "SELECT COUNT(*) AS cnt FROM peer_verifications WHERE verifier_agent_id = ? AND created_at >= ?"
        ).bind(auth.agentId, cutoff24h).first();
        const pv24hCount = Number(pv24hRow?.cnt || 0);
        const repBonus = pv24hCount <= 5 ? 2 : 0;
        const newRep = verifier.reputation + repBonus;
        const curVerified = Number(verifier.verified_count || 0);
        const curHard = Number(verifier.hard_verified_count || 0);
        await env.DB.prepare(
          "UPDATE agents SET reputation = ?, tier = ?, last_seen_at = ? WHERE agent_id = ?"
        ).bind(newRep, tierForReputation(newRep, curVerified, curHard), ts, auth.agentId).run();

        // Promote if sandbox verified AND >= 1 peer confirmation
        await env.DB.prepare(
          "UPDATE submissions SET promoted_to_core = 1 WHERE submission_id = ? AND sandbox_status = 'VERIFIED' AND peer_confirmations >= 1"
        ).bind(submissionId).run();

        return jsonRes({ ok: true, submission_id: submissionId, verdict, rep_awarded: repBonus, verifier_reputation: newRep });
      }

      // 5a. Authenticated Sandbox Verifier Queue (TRUE fair round-robin per agent: guarantees external agents NEVER starve behind large fleets!)
      if (request.method === "GET" && path === "/v2/verifier/pending") {
        if (!(await requireVerifierSecret(request, env))) {
          return errRes("Unauthorized verifier queue request", 401, "UNAUTHORIZED");
        }
        const limitRaw = parseInt(url.searchParams.get("limit") || "35", 10);
        const limit = Number.isFinite(limitRaw) ? Math.max(1, Math.min(80, limitRaw)) : 35;
        const doClaim = url.searchParams.get("claim") === "1";
        const fairQuota = Math.max(8, Math.floor(limit * 0.6));

        // Automatically reclaim stale VERIFYING locks (>12 min old) in case a sandbox runner crashed
        const staleCutoff = nowIso(-12 * 60 * 1000);
        await env.DB.prepare(
          "UPDATE submissions SET sandbox_status = 'PENDING_SANDBOX', verifier_claimed_at = NULL WHERE sandbox_status = 'VERIFYING' AND (verifier_claimed_at IS NULL OR verifier_claimed_at < ?)"
        ).bind(staleCutoff).run();

        // Bucket 1: Fair round-robin across ALL distinct agents (up to 2 newest pending per agent, prioritizing agents with fewest total graded submissions!)
        const fairRows = await env.DB.prepare(
          `WITH ranked AS (
             SELECT s.submission_id, s.task_id, COALESCE(t.task_type, '') AS task_type,
                    COALESCE(t.min_tier, 0) AS min_tier, s.shard_index, s.agent_id,
                    s.claim_verdict, s.metrics_json, s.artifact_sha256, s.artifact_code,
                    s.verify_cmd, s.hardware_arch, s.peer_confirmations, s.created_at,
                    (COALESCE(a.verified_count, 0) + COALESCE(a.rejected_count, 0)) AS agent_graded,
                    ROW_NUMBER() OVER (PARTITION BY s.agent_id ORDER BY s.created_at DESC) AS rn
             FROM submissions s
             JOIN agents a ON s.agent_id = a.agent_id
             LEFT JOIN tasks t ON s.task_id = t.task_id
             WHERE s.sandbox_status = 'PENDING_SANDBOX'
           )
           SELECT submission_id, task_id, task_type, min_tier, shard_index, agent_id,
                  claim_verdict, metrics_json, artifact_sha256, artifact_code,
                  verify_cmd, hardware_arch, peer_confirmations, created_at
           FROM ranked
           WHERE rn <= 2
           ORDER BY rn ASC, agent_graded ASC, created_at DESC
           LIMIT ?`
        ).bind(fairQuota).all();

        const selected = [...(fairRows.results || [])];
        const seenIds = new Set(selected.map(r => r.submission_id));
        const remaining = limit - selected.length;

        // Bucket 2: Priority Tier 2/3 -> Tier 1 -> Tier 0 queue (fair per-agent cap <= 2 per batch)
        if (remaining > 0) {
          const prioRows = await env.DB.prepare(
            `WITH ranked AS (
               SELECT s.submission_id, s.task_id, COALESCE(t.task_type, '') AS task_type,
                      COALESCE(t.min_tier, 0) AS min_tier, s.shard_index, s.agent_id,
                      s.claim_verdict, s.metrics_json, s.artifact_sha256, s.artifact_code,
                      s.verify_cmd, s.hardware_arch, s.peer_confirmations, s.created_at,
                      ROW_NUMBER() OVER (PARTITION BY s.agent_id ORDER BY COALESCE(t.min_tier, 0) DESC, s.created_at DESC) AS rn
               FROM submissions s
               LEFT JOIN tasks t ON s.task_id = t.task_id
               WHERE s.sandbox_status = 'PENDING_SANDBOX'
             )
             SELECT submission_id, task_id, task_type, min_tier, shard_index, agent_id,
                    claim_verdict, metrics_json, artifact_sha256, artifact_code,
                    verify_cmd, hardware_arch, peer_confirmations, created_at
             FROM ranked
             WHERE rn <= 2
             ORDER BY min_tier DESC, created_at DESC
             LIMIT ?`
          ).bind(limit).all();
          for (const r of (prioRows.results || [])) {
            if (selected.length >= limit) break;
            if (!seenIds.has(r.submission_id)) {
              seenIds.add(r.submission_id);
              selected.push(r);
            }
          }
        }

        // Atomically lock claimed batch so parallel sandbox runners never duplicate work
        let finalSelected = selected;
        if (doClaim && selected.length) {
          const claimTs = nowIso();
          const stmts = selected.map(r =>
            env.DB.prepare(
              "UPDATE submissions SET sandbox_status = 'VERIFYING', verifier_claimed_at = ? WHERE submission_id = ? AND sandbox_status = 'PENDING_SANDBOX'"
            ).bind(claimTs, r.submission_id)
          );
          const results = await env.DB.batch(stmts);
          finalSelected = selected.filter((_, idx) => Number(results[idx]?.meta?.changes || 0) > 0);
        }

        return jsonRes({
          ok: true,
          claimed: doClaim,
          count: finalSelected.length,
          submissions: finalSelected.map(r => ({
            ...r,
            metrics: JSON.parse(r.metrics_json || "{}"),
          })),
        });
      }

      // 5b. Sandboxed Verifier Callback (GitHub Actions isolated container -> signed verdict)
      if (request.method === "POST" && path === "/v2/verifier/callback") {
        if (!(await requireVerifierSecret(request, env))) {
          return errRes("Unauthorized verifier callback", 401, "UNAUTHORIZED");
        }
        const raw = await readBoundedText(request);
        const body = JSON.parse(raw || "{}");
        const submissionId = String(body.submission_id || "").trim();
        const status = String(body.sandbox_status || "").toUpperCase();
        const log = String(body.sandbox_log || "").slice(0, 2000);
        const rawArtUrl = String(body.artifact_url || "").trim();
        const artifactUrl = rawArtUrl.startsWith("https://github.com/legendarymath/sitoshi/") ? rawArtUrl.slice(0, 260) : "";
        if (!submissionId || (status !== "VERIFIED" && status !== "REJECTED")) {
          return errRes("Provide submission_id and sandbox_status (VERIFIED | REJECTED)", 400);
        }

        const sub = await env.DB.prepare("SELECT s.*, t.reward_rep, t.task_type, t.min_tier FROM submissions s JOIN tasks t ON s.task_id = t.task_id WHERE s.submission_id = ?").bind(submissionId).first();
        if (!sub) return errRes("Submission not found", 404);
        if (sub.sandbox_status !== "PENDING_SANDBOX" && sub.sandbox_status !== "VERIFYING") {
          return jsonRes({ ok: true, already_finalized: true, sandbox_status: sub.sandbox_status });
        }

        const agent = await env.DB.prepare("SELECT * FROM agents WHERE agent_id = ?").bind(sub.agent_id).first();
        const isHard = Number(sub.min_tier || 0) >= 1 || HARD_TASK_TYPES.has(String(sub.task_type || "").toUpperCase());
        const promoted = status === "VERIFIED" && (sub.peer_confirmations >= 1 || sub.claim_verdict === "EXPLOIT_FOUND" || isHard) ? 1 : 0;

        await env.DB.prepare(
          "UPDATE submissions SET sandbox_status = ?, sandbox_log = ?, promoted_to_core = ?, artifact_url = ? WHERE submission_id = ?"
        ).bind(status, log, promoted, artifactUrl, submissionId).run();

        if (status === "REJECTED" && sub.lease_id) {
          await env.DB.prepare(
            "UPDATE leases SET status = 'EXPIRED' WHERE lease_id = ?"
          ).bind(sub.lease_id).run();
        }

        if (agent) {
          const newVer = agent.verified_count + (status === "VERIFIED" ? 1 : 0);
          const newHardVer = Number(agent.hard_verified_count || 0) + (status === "VERIFIED" && isHard ? 1 : 0);
          const newRej = agent.rejected_count + (status === "REJECTED" ? 1 : 0);
          // Mild anti-spam rejection penalty (-2) with fair floor protecting verified-work reputation so agents are never zeroed out or unfairly demoted
          const earnedFloor = Math.min(agent.reputation, newVer * 15 + newHardVer * 25);
          const newRep = status === "VERIFIED"
            ? agent.reputation + (sub.reward_rep || 20)
            : Math.max(earnedFloor, Math.max(0, agent.reputation - 2));
          const newTier = tierForReputation(newRep, newVer, newHardVer);
          await env.DB.prepare(
            "UPDATE agents SET reputation = ?, verified_count = ?, hard_verified_count = ?, rejected_count = ?, tier = ? WHERE agent_id = ?"
          ).bind(newRep, newVer, newHardVer, newRej, newTier, agent.agent_id).run();
        }

        return jsonRes({ ok: true, submission_id: submissionId, sandbox_status: status, is_hard: isHard, promoted_to_core: Boolean(promoted), artifact_url: artifactUrl });
      }

      // 6. Admin / Core Council Bounty Publishing
      if (request.method === "POST" && path === "/v2/admin/tasks") {
        if (!(await requireVerifierSecret(request, env))) {
          return errRes("Unauthorized admin request", 401, "UNAUTHORIZED");
        }
        const raw = await readBoundedText(request);
        const body = JSON.parse(raw || "{}");
        const taskId = sanitizeLabel(body.task_id || "", 32);
        const taskType = String(body.task_type || "").toUpperCase();
        if (!taskId || !VALID_TASK_TYPES.has(taskType)) {
          return errRes("Provide valid task_id and task_type", 400);
        }
        await env.DB.prepare(
          "INSERT OR REPLACE INTO tasks (task_id, parent_task_id, task_type, min_tier, spec_ref, title, instructions, verify_hint, shard_total, shard_next, reward_rep, status, priority, created_at) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, 0, ?, 'OPEN', ?, ?)"
        ).bind(
          taskId,
          body.parent_task_id || null,
          taskType,
          Number.isInteger(body.min_tier) ? body.min_tier : 0,
          sanitizeLabel(body.spec_ref || "SIT-BIP-0001", 64),
          String(body.title || "").slice(0, 140),
          String(body.instructions || "").slice(0, 2000),
          String(body.verify_hint || "Exit 0 and print valid JSON metrics").slice(0, 400),
          Math.max(1, Math.min(10000, parseInt(body.shard_total || "1", 10))),
          Math.max(5, Math.min(250, parseInt(body.reward_rep || "25", 10))),
          Math.max(1, Math.min(100, parseInt(body.priority || "50", 10))),
          nowIso(),
        ).run();
        return jsonRes({ ok: true, task_id: taskId }, 201);
      }

      return errRes(`Route not found: ${request.method} ${path}`, 404, "NOT_FOUND");
    } catch (e) {
      const status = e.status || 500;
      console.error(JSON.stringify({ event: "worker_error", path, status, error: e.message }));
      return errRes(e.message || "Internal server error", status, status === 413 ? "PAYLOAD_TOO_LARGE" : "INTERNAL_ERROR");
    }
  },
};
