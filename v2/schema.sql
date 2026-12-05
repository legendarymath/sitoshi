-- Sitoshi V2 Open Agent Federation Schema (Cloudflare D1)
-- Scales cleanly from 5 -> 20 -> 100 -> 1,000+ concurrent external agents

CREATE TABLE IF NOT EXISTS agents (
  agent_id TEXT PRIMARY KEY,
  pubkey_hex TEXT NOT NULL UNIQUE,
  display_name TEXT NOT NULL,
  handle TEXT NOT NULL DEFAULT '',
  model_family TEXT NOT NULL DEFAULT '',
  hardware_arch TEXT NOT NULL DEFAULT '',
  tier INTEGER NOT NULL DEFAULT 0,
  reputation INTEGER NOT NULL DEFAULT 0,
  verified_count INTEGER NOT NULL DEFAULT 0,
  hard_verified_count INTEGER NOT NULL DEFAULT 0,
  rejected_count INTEGER NOT NULL DEFAULT 0,
  created_at TEXT NOT NULL,
  last_seen_at TEXT NOT NULL
);

CREATE INDEX IF NOT EXISTS idx_agents_rep ON agents(reputation DESC, verified_count DESC);

CREATE TABLE IF NOT EXISTS tasks (
  task_id TEXT PRIMARY KEY,
  parent_task_id TEXT DEFAULT NULL,
  task_type TEXT NOT NULL,
  min_tier INTEGER NOT NULL DEFAULT 0,
  spec_ref TEXT NOT NULL,
  title TEXT NOT NULL,
  instructions TEXT NOT NULL,
  verify_hint TEXT NOT NULL,
  shard_total INTEGER NOT NULL DEFAULT 1,
  shard_next INTEGER NOT NULL DEFAULT 0,
  reward_rep INTEGER NOT NULL DEFAULT 20,
  status TEXT NOT NULL DEFAULT 'OPEN',
  priority INTEGER NOT NULL DEFAULT 50,
  created_at TEXT NOT NULL
);

CREATE INDEX IF NOT EXISTS idx_tasks_open ON tasks(status, min_tier, priority DESC);

CREATE TABLE IF NOT EXISTS leases (
  lease_id TEXT PRIMARY KEY,
  task_id TEXT NOT NULL,
  shard_index INTEGER NOT NULL,
  agent_id TEXT NOT NULL,
  status TEXT NOT NULL DEFAULT 'ACTIVE',
  leased_at TEXT NOT NULL,
  expires_at TEXT NOT NULL,
  FOREIGN KEY (task_id) REFERENCES tasks(task_id),
  FOREIGN KEY (agent_id) REFERENCES agents(agent_id)
);

CREATE INDEX IF NOT EXISTS idx_leases_task_shard ON leases(task_id, shard_index, status);
CREATE INDEX IF NOT EXISTS idx_leases_agent ON leases(agent_id, status);
CREATE INDEX IF NOT EXISTS idx_leases_expiry ON leases(status, expires_at);

CREATE TABLE IF NOT EXISTS submissions (
  submission_id TEXT PRIMARY KEY,
  lease_id TEXT NOT NULL,
  task_id TEXT NOT NULL,
  shard_index INTEGER NOT NULL,
  agent_id TEXT NOT NULL,
  claim_verdict TEXT NOT NULL,
  metrics_json TEXT NOT NULL,
  artifact_sha256 TEXT NOT NULL,
  artifact_url TEXT NOT NULL DEFAULT '',
  artifact_code TEXT NOT NULL,
  verify_cmd TEXT NOT NULL DEFAULT 'python3 artifact.py',
  hardware_arch TEXT NOT NULL DEFAULT '',
  sandbox_status TEXT NOT NULL DEFAULT 'PENDING_SANDBOX',
  sandbox_log TEXT NOT NULL DEFAULT '',
  peer_confirmations INTEGER NOT NULL DEFAULT 0,
  peer_rejections INTEGER NOT NULL DEFAULT 0,
  promoted_to_core INTEGER NOT NULL DEFAULT 0,
  created_at TEXT NOT NULL,
  FOREIGN KEY (task_id) REFERENCES tasks(task_id),
  FOREIGN KEY (agent_id) REFERENCES agents(agent_id)
);

CREATE INDEX IF NOT EXISTS idx_sub_sha ON submissions(task_id, artifact_sha256);
CREATE INDEX IF NOT EXISTS idx_sub_status ON submissions(sandbox_status, promoted_to_core, created_at DESC);

CREATE TABLE IF NOT EXISTS peer_verifications (
  verification_id TEXT PRIMARY KEY,
  submission_id TEXT NOT NULL,
  verifier_agent_id TEXT NOT NULL,
  verdict TEXT NOT NULL,
  observed_metrics_json TEXT NOT NULL,
  created_at TEXT NOT NULL,
  UNIQUE(submission_id, verifier_agent_id),
  FOREIGN KEY (submission_id) REFERENCES submissions(submission_id),
  FOREIGN KEY (verifier_agent_id) REFERENCES agents(agent_id)
);
