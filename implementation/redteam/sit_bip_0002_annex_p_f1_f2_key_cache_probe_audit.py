#!/usr/bin/env python3
# Red-Team AP-F1..F4 audit of SIT-BIP-0002 Annex P relay key elision (Turn 1563).
# Self-contained relay model; records the draft's sha256 for provenance.
#  AP-F1 cache-eviction flood: cost to evict honest keys under two insertion gates.
#  AP-F2 membership probe: a node-wide restore cache answers 'have you seen key K?'
#        to any peer, re-opening the mempool probe Bitcoin Core closes by serving
#        getdata only for transactions it has announced to that peer.
#  AP-F3 pending-rebuild memory across 125 peers (Z3).
#  AP-F4 per-key saving implied by Turn 1563's own published totals.
import hashlib, json, math, random, sys, time
from collections import OrderedDict
from pathlib import Path
import z3

T0 = time.time()

def log(m):
    print(f'[rt-annexp {time.time()-T0:6.2f}s] {m}', file=sys.stderr, flush=True)

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/sit_bip_0002_annex_p_relay_key_elision.py'
PK = {'ML-DSA-44': 1312, 'Falcon-padded-512': 897}
FLOOR_WU = {'ML-DSA-44': 3256, 'Falcon-padded-512': 1446}
CLAIMED_SAVE = {'ML-DSA-44': 1313, 'Falcon-padded-512': 898}
T1563 = {'ML-DSA-44': {'stock': 2998275, 'pool8_warm': 1990659, 'pool128_cold': 2158723},
         'Falcon-padded-512': {'stock': 1332483, 'pool8_warm': 643587}}
N_PAY = 768
MIN_RELAY_SAT_PER_VB = 1
REBUILD_CAP_WU = 4_000_000
WU_PER_WIRE_B = 10.376
PEERS = 125


class KeyCache:
    def __init__(self, cap):
        self.cap = cap
        self.d = OrderedDict()

    def has(self, h):
        if h in self.d:
            self.d.move_to_end(h)
            return True
        return False

    def put(self, h):
        self.d[h] = True
        self.d.move_to_end(h)
        while len(self.d) > self.cap:
            self.d.popitem(last=False)


def H(b):
    return hashlib.sha256(b).digest()


def t1563_per_key():
    out = {}
    for alg, r in T1563.items():
        per = (r['stock'] - r['pool8_warm']) / N_PAY
        out[alg] = {'implied_saving_per_omitted_key_B': per, 'claimed_B': CLAIMED_SAVE[alg],
                    'pk_B': PK[alg], 'matches_pk': per == PK[alg],
                    'matches_claim': per == CLAIMED_SAVE[alg]}
    return out


def f1_eviction(alg):
    rng = random.Random(1563)
    pool = [H(rng.randbytes(PK[alg])) for _ in range(128)]
    block = [pool[i % 128] for i in range(N_PAY)]
    rows = []
    for cap in (1024, 4096, 16384):
        for flood in (0, cap - 128, cap - 127, cap):
            c = KeyCache(cap)
            for h in pool:
                c.put(h)
            for j in range(flood):
                c.put(H(alg.encode() + j.to_bytes(8, 'big')))
            seen, miss = set(), 0
            for h in block:
                if h in seen:
                    continue
                seen.add(h)
                if not c.has(h):
                    miss += 1
            rows.append({'cache_keys': cap, 'flood_keys': flood, 'block_key_misses': miss,
                         'extra_round_trips': 1 if miss else 0,
                         'fetch_B': miss * PK[alg],
                         'annex_p_saving_lost_B': miss * PK[alg],
                         'attacker_sat_insert_on_receipt': 0,
                         'attacker_sat_insert_after_mempool': flood * math.ceil(FLOOR_WU[alg] / 4) * MIN_RELAY_SAT_PER_VB,
                         'attacker_key_wire_B_lower_bound': flood * PK[alg]})
    return rows


def stateless_share(alg):
    out = []
    for d in (768, 128, 8):
        intra = (N_PAY - d) * PK[alg]
        extra = d * PK[alg]
        out.append({'distinct_keys': d, 'same_message_saving_B': intra,
                    'cache_only_extra_B': extra,
                    'same_message_share_of_max': round(intra / (intra + extra), 4)})
    return out


def f2_membership(trials=4000):
    rng = random.Random(7)
    acc = {}
    for scope in ('node_wide', 'per_connection'):
        ok = 0
        for _ in range(trials):
            k = rng.randbytes(32)
            seen = rng.random() < 0.5
            node_cache, from_spy = set(), set()
            if seen:
                node_cache.add(k)  # learned from honest peer H, never from spy S
            restorable = (k in node_cache) if scope == 'node_wide' else (k in from_spy)
            guess_seen = restorable  # victim sends no key request iff it restored
            ok += (guess_seen == seen)
        acc[scope] = ok / trials
    return acc


def build_graph(n, outbound, rng):
    adj = [set() for _ in range(n)]
    for u in range(n):
        for v in rng.sample([x for x in range(n) if x != u], outbound):
            adj[u].add(v)
            adj[v].add(u)
    return adj


def bfs(adj, s):
    dist = {s: 0}
    q = [s]
    i = 0
    while i < len(q):
        u = q[i]
        i += 1
        for v in adj[u]:
            if v not in dist:
                dist[v] = dist[u] + 1
                q.append(v)
    return dist


def f2_origin(n=200, trials=300):
    rng = random.Random(1552)
    adj = build_graph(n, 8, rng)
    D = [bfs(adj, s) for s in range(n)]
    assert all(len(d) == n for d in D), 'graph disconnected'
    res = {}
    for scope in ('node_wide', 'per_connection'):
        by_s = {}
        for s in (0, 1, 2):
            hit = 0
            for _ in range(trials):
                o = rng.randrange(n)
                holders = [v for v in range(n) if D[o][v] <= s]
                if scope == 'node_wide':
                    # spy probes all n nodes once each and learns the holder set exactly
                    ecc = {u: max(D[u][v] for v in holders) for u in holders}
                    best = min(ecc.values())
                    guess = rng.choice([u for u in holders if ecc[u] == best])
                else:
                    guess = rng.randrange(n)  # probe answers carry no information
                hit += (guess == o)
            by_s[str(s)] = round(hit / trials, 4)
        res[scope] = by_s
    return res, n


def f3_pending():
    out = {}
    xs = [z3.Int(f'p{i}') for i in range(PEERS)]
    s = z3.Solver()
    for x in xs:
        s.add(x >= 0, x <= REBUILD_CAP_WU)  # at most one pending elided message per peer
    tot = z3.Sum(xs)
    s.push(); s.add(tot == PEERS * REBUILD_CAP_WU); out['one_per_peer_reaches_max'] = str(s.check()); s.pop()
    s.push(); s.add(tot > PEERS * REBUILD_CAP_WU); out['one_per_peer_exceeds_max'] = str(s.check()); s.pop()
    k = z3.Int('k')
    s2 = z3.Solver()
    s2.add(k >= 1, k * REBUILD_CAP_WU > 10 ** 12)
    out['unbounded_pending_count_exceeds_1e12_WU'] = str(s2.check())
    out['one_per_peer_max_WU'] = PEERS * REBUILD_CAP_WU
    out['wire_B_to_pin_all_peers'] = math.ceil(PEERS * REBUILD_CAP_WU / WU_PER_WIRE_B)
    out['recommended_node_wide_budget_WU'] = 2 * REBUILD_CAP_WU
    return out


def main():
    draft_sha = hashlib.sha256(DRAFT.read_bytes()).hexdigest() if DRAFT.exists() else None
    log(f'Annex P draft sha256 {draft_sha}')
    f4 = t1563_per_key()
    log('AP-F4 per-key saving from Turn 1563 totals')
    f1 = {alg: f1_eviction(alg) for alg in PK}
    share = {alg: stateless_share(alg) for alg in PK}
    log('AP-F1 eviction flood + same-message share')
    mem = f2_membership()
    origin, n = f2_origin()
    log('AP-F2 membership + origin inference')
    f3 = f3_pending()
    log('AP-F3 z3 pending memory')

    model_pool128_cold = T1563['ML-DSA-44']['stock'] - (N_PAY - 128) * PK['ML-DSA-44']
    checks = {
        'f4_totals_imply_pk_bytes': all(v['matches_pk'] for v in f4.values()),
        'f4_claim_mismatch': not any(v['matches_claim'] for v in f4.values()),
        'f1_lru_boundaries': all(
            ({r['flood_keys']: r['block_key_misses'] for r in f1[a] if r['cache_keys'] == c}[c - 128] == 0 and
             {r['flood_keys']: r['block_key_misses'] for r in f1[a] if r['cache_keys'] == c}[c - 127] == 1 and
             {r['flood_keys']: r['block_key_misses'] for r in f1[a] if r['cache_keys'] == c}[c] == 128)
            for a in PK for c in (1024, 4096, 16384)),
        'share_pool128_mldsa': share['ML-DSA-44'][1]['same_message_share_of_max'] == 0.8333,
        'f2_node_wide_membership_exact': mem['node_wide'] == 1.0,
        'f2_per_connection_chance': 0.45 <= mem['per_connection'] <= 0.55,
        'f2_origin_node_wide_s0': origin['node_wide']['0'] == 1.0,
        'f2_origin_node_wide_s1': origin['node_wide']['1'] >= 0.9,
        'f2_origin_per_connection_blind': all(v <= 0.03 for v in origin['per_connection'].values()),
        'f3_reach_sat': f3['one_per_peer_reaches_max'] == 'sat',
        'f3_exceed_unsat': f3['one_per_peer_exceeds_max'] == 'unsat',
        'f3_unbounded_sat': f3['unbounded_pending_count_exceeds_1e12_WU'] == 'sat',
    }
    ok = all(checks.values())
    result = {
        'audit': 'SIT-BIP-0002 Annex P AP-F1..F4',
        'draft_sha256': draft_sha,
        'AP_F4_turn1563_per_key': f4,
        'model_vs_turn1563_pool128_cold_B': T1563['ML-DSA-44']['pool128_cold'] - model_pool128_cold,
        'AP_F1_eviction': f1,
        'same_message_only_share': share,
        'AP_F2_membership_accuracy': mem,
        'AP_F2_origin_accuracy_by_hops': origin,
        'AP_F2_random_guess_baseline': round(1 / n, 4),
        'AP_F3_pending_memory': f3,
        'checks': checks,
        'required_fixes': {
            'R-P1': 'restore elided keys only from keys sent on the same connection or from confirmed-chain outputs; never from the node-wide mempool cache',
            'R-P2': 'insert a key into any elision cache only after its signature verifies and its transaction enters the mempool',
            'R-P3': 'in cmpctblock/blocktxn send keys in full unless the same message already carried them (stateless dedupe)',
            'R-P4': 'at most one pending elided message per peer and a node-wide pending budget (e.g. 8,000,000 WU); over budget, request full keys',
            'R-P5': 'correct the per-key saving formula to match the measured totals',
        },
        'severity': 'AP-F2 blocks Annex P (privacy regression vs Core getdata rule); AP-F1/F3 blocking until R-P2..R-P4 stated; AP-F4 cosmetic; consensus rows unaffected',
        'scope': 'relay model, LRU cache, 200-node random graph with 8 outbound peers, Jordan-center estimator; Annex P draft not imported',
        'status': 'PASS' if ok else 'FAIL',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(result, indent=1))
    print(('PASS' if ok else 'FAIL') + f": membership node-wide {mem['node_wide']} vs per-connection {mem['per_connection']}; origin node-wide {origin['node_wide']} vs per-connection {origin['per_connection']}; same-message share pool128 {share['ML-DSA-44'][1]['same_message_share_of_max']}; T1563 per-key {[v['implied_saving_per_omitted_key_B'] for v in f4.values()]}")
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
