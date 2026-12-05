#!/usr/bin/env python3
'''SIT-BIP-0304 R3-F: v0.8 freeze regression for FE-1 (tapleaf 0xc4).

Directive 9 timebox. FE-1 went R1 (adversarial pricing) -> R1-F -> R2 (typed reference
namespace) -> R3 (insert-or-reject table). This file adds NO rule. It freezes the FE-1
rule set for v0.8 and gates the freeze on the artefacts that close the open blockers:
  G1 re-runs the unmodified Turn 1120 R3 script: 153,824 transactions, zero native/mirror
     disagreements, zero R3 soft-fork violations, zero accepted duplicates or orphan 0xc4
     references; keep-first and untyped controls must both break inclusion; worst block
     <= 1.2 x 2,306 = 2,767.2 stock checks (B4, B5).
  G2 re-runs the unmodified Turn 1133 Red-Team B6 audit on fresh key sets (FE12_SHARD):
     every shard must report 0 verdict and 0 opened-E divergences, 0 stock-liboqs failures,
     0 malleable contexts, an inclusive norm bound at 34,034,726, a native reject at
     34,034,727, and a 1,730-byte maximum valid operand under the native cap (B6).
  G3 every shard tests the same native source (T1069) and the same normative opening (T1075)
     whose bytes are pinned here.
  G4 Z3: 1,446 WU is the least per-check floor at which 4,000,000 WU admits at most
     1.2 x 2,306 Falcon checks (1,445 WU admits 2,768 > 2,767.2).
  G5 pins sha256 of every frozen FE-1 and 0xc2 file.

Frozen FE-1 rule set for v0.8 (no structural change unless the Red-Team breaks a gate):
  V1-V5   leaf 0xc4 commits K_E = SHA256(0xe1 || pack14(NTT(h))); first disclosure is
          0xd1 || enc(s1) || tail; valid iff stock Falcon-512 accepts under h.
  R1.1-3  charge = weight while r_FE <= 1,483/K, else max(weight, ceil(r_FE*K)).
  R2      references are keyed by (leaf_version, commitment); 0xc2 and 0xc4 never alias.
  R3      FE-1.4.2' insert-or-reject; FE-1.4.6 slots hold 512 evaluations (1,024 B) and
          a reference never rebuilds the key; FE-1.4.5 charge max(weight, 1,446 WU) per
          0xc4 reference.
Scope: inherits G1/G2 scope (abstract table outcomes; one x86-64 native build). ARM64 r_FE,
block replay and Bitcoin Core relay of 0xc4 spends remain adoption items.
'''
import hashlib
import json
import os
import subprocess
import sys
import time
from pathlib import Path

import z3

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FE1 = HERE / 'sit_bip_0304_falcon_evaluation_committed_key.py'
R1 = HERE / 'sit_bip_0304_r1_adversarial_encoding_cost.py'
R1F = HERE / 'sit_bip_0304_r1f_freeze_regression.py'
R2 = HERE / 'sit_bip_0304_r2_typed_reference_namespace.py'
R3 = HERE / 'sit_bip_0304_r3_insert_or_reject_table.py'
B6 = ROOT / 'implementation' / 'redteam' / 'sit_bip_0304_fe12_native_opening_diff_audit.py'
T1069 = ROOT / 'implementation' / 'consensus' / 'falcon_eval_commitment_cost.py'
FROZEN_0XC2 = [HERE / 'sit_bip_0002_r6_21_fd1_falcon_key_frame.py',
               HERE / 'sit_bip_0002_r6_23_falcon_0xc2_freeze.py']
SHARDS = [int(x) for x in os.environ.get('FE1_R3F_SHARDS', '0,1').split(',') if x.strip()]
BLOCK_WU, H_FALCON, FLOOR_WU = 4000000, 2306, 1446
BUDGET = 1.2 * H_FALCON
R3_TXS = 32 + 32 ** 2 + 32 ** 3 + 120000
MAX_VALID_OP = 1730
MIN_CASES_PER_SHARD = 5000


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def first_json(text):
    dec = json.JSONDecoder()
    i = text.find('{')
    while i >= 0:
        try:
            obj, _ = dec.raw_decode(text, i)
            if isinstance(obj, dict):
                return obj
        except ValueError:
            pass
        i = text.find('{', i + 1)
    return None


def run(path, extra_env, timeout):
    env = dict(os.environ)
    env.update(extra_env)
    t = time.monotonic()
    p = subprocess.run([sys.executable, str(path)], capture_output=True, text=True,
                       timeout=timeout, env=env, cwd=str(ROOT))
    if p.returncode != 0:
        tail = (p.stdout[-1200:] + ' | ' + p.stderr[-1200:]).strip()
        raise SystemExit('FAIL: %s exited %d: %s' % (path.name, p.returncode, tail))
    d = first_json(p.stdout)
    require(d is not None, path.name + ' printed no JSON object')
    return d, round(time.monotonic() - t, 1)


def log(msg, t0):
    print('[r3f %7.1fs] %s' % (time.monotonic() - t0, msg), file=sys.stderr, flush=True)


def g1_r3(t0):
    log('G1: replaying Turn 1120 R3 table test', t0)
    r3, secs = run(R3, {}, 600)
    require(r3['corpus']['transactions'] == R3_TXS, 'R3 corpus size drift')
    modes = r3['modes']
    for name, st in modes.items():
        require(st['native_vs_mirror_disagreements'] == 0, 'native vs mirror: ' + name)
    require(modes['r3_insert_or_reject']['soft_fork_violations'] == 0, 'R3 soft-fork violation')
    require(modes['keep_first_control']['soft_fork_violations'] > 0, 'keep-first control must break inclusion')
    require(modes['untyped_control']['soft_fork_violations'] > 0, 'untyped control must break inclusion')
    require(r3['r3_accepted_duplicates'] == 0, 'R3 accepted a duplicate disclosure')
    require(r3['r3_accepted_orphan_c4_refs'] == 0, 'R3 accepted an orphan 0xc4 reference')
    blk = r3['block']
    require(blk['over_1p2x'] is False and blk['z3_max_cpu_stock_checks'] <= BUDGET,
            'worst block %.3f exceeds %.1f' % (blk['z3_max_cpu_stock_checks'], BUDGET))
    return {'transactions': R3_TXS, 'r3_accepted': modes['r3_insert_or_reject']['accepted'],
            'old_node_accepted': r3['old_node_accepted'],
            'keep_first_violations': modes['keep_first_control']['soft_fork_violations'],
            'untyped_violations': modes['untyped_control']['soft_fork_violations'],
            'worst_block_stock_checks': blk['z3_max_cpu_stock_checks'], 'budget': BUDGET,
            'headroom_checks': round(BUDGET - blk['z3_max_cpu_stock_checks'], 3),
            'r_ref_worst': blk['r_ref_worst'], 'r_fe_with_insert': blk['r_fe_with_insert'],
            'wall_s': secs}


def g2_b6(t0):
    shards = []
    t1069_sha, t1075_sha = sha(T1069), sha(FE1)
    for s in SHARDS:
        log('G2: Red-Team B6 audit, shard %d' % s, t0)
        d, secs = run(B6, {'FE12_SHARD': str(s)}, 480)
        require(d.get('status') == 'PASS', 'B6 shard %d status' % s)
        require(d['shard'] == s, 'B6 shard id echo')
        require(d['verdict_divergences'] == 0, 'shard %d verdict divergence' % s)
        require(d['opened_E_divergences'] == 0 and d['opened_E_checks'] > 0, 'shard %d opened-E' % s)
        require(d['stock_equivalence_failures'] == 0 and d['stock_equivalence_checks'] > 0, 'shard %d stock liboqs' % s)
        require(d['malleable_contexts'] == 0, 'shard %d operand malleability' % s)
        require(d['cases'] >= MIN_CASES_PER_SHARD, 'shard %d too few cases: %d' % (s, d['cases']))
        require(d['zero_slot_fixtures'] >= 2, 'shard %d tail path not exercised' % s)
        nb = d['norm_boundary']
        require(nb.get('edge0_reached_E', 0) >= 1 and nb.get('edge0_norm_rejects', 1) == 0, 'shard %d inclusive bound' % s)
        require(nb.get('edge1_relaxed_E', 0) >= 1 and nb.get('edge1_native_accepts_over_bound', 1) == 0, 'shard %d over-bound reject' % s)
        ob = d['op_length_bound']
        require(ob['max_valid_op_bytes'] == MAX_VALID_OP, 'max valid operand drift: %d' % ob['max_valid_op_bytes'])
        require(ob['native_cap'] >= MAX_VALID_OP and ob['max_honest_op_observed'] <= MAX_VALID_OP, 'operand cap')
        require(d['t1069_sha256'] == t1069_sha, 'G3: shard %d tested a different native source' % s)
        require(d['t1075_sha256'] == t1075_sha, 'G3: shard %d tested a different normative opening' % s)
        shards.append({'shard': s, 'seed': d['seed'], 'cases': d['cases'], 'opened_E_checks': d['opened_E_checks'],
                       'accepted': d['accepted'], 'zero_slot_fixtures': d['zero_slot_fixtures'],
                       'zero_slots_total': d['zero_slots_total'], 'native_c_sha256': d['native_c_sha256'],
                       'wall_s': secs})
    require(len({x['native_c_sha256'] for x in shards}) == 1, 'G3: native C source differs across shards')
    require(len({x['seed'] for x in shards}) == len(shards), 'shards must use distinct key seeds')
    return {'shards': shards, 'total_cases': sum(x['cases'] for x in shards),
            'total_opened_E_checks': sum(x['opened_E_checks'] for x in shards),
            'divergences': 0, 'stock_failures': 0, 'malleable_contexts': 0,
            'max_valid_op_bytes': MAX_VALID_OP, 't1069_sha256': t1069_sha, 't1075_sha256': t1075_sha}


def g4_floor():
    n = z3.Int('n')
    over = 5 * n > 6 * H_FALCON
    s_ok = z3.Solver()
    s_ok.add(n >= 0, n * FLOOR_WU <= BLOCK_WU, over)
    s_low = z3.Solver()
    s_low.add(n >= 0, n * (FLOOR_WU - 1) <= BLOCK_WU, over)
    r_ok, r_low = str(s_ok.check()), str(s_low.check())
    require(r_ok == 'unsat', '1,446 WU must keep every block within 1.2x')
    require(r_low == 'sat', '1,445 WU must admit an over-budget block')
    return {'floor_wu': FLOOR_WU, 'over_budget_at_1446': r_ok, 'over_budget_at_1445': r_low,
            'max_checks_at_1446': BLOCK_WU // FLOOR_WU, 'max_checks_at_1445': BLOCK_WU // (FLOOR_WU - 1),
            'budget_checks': BUDGET}


def main():
    t0 = time.monotonic()
    pinned = [FE1, R1, R1F, R2, R3, B6, T1069] + FROZEN_0XC2
    for p in pinned:
        require(p.exists(), 'missing ' + str(p.relative_to(ROOT)))
    require(SHARDS, 'no B6 shards requested')
    g4 = g4_floor()
    g1 = g1_r3(t0)
    g2 = g2_b6(t0)
    out = {
        'status': 'PASS',
        'rule': 'SIT-BIP-0304 R3-F: FE-1 (0xc4) frozen for v0.8 = V1-V5 + R1.1-R1.3 + R2 + R3; no rule change',
        'g1_r3_table_B4_B5': g1,
        'g2_g3_b6_native_opening': g2,
        'g4_floor_minimality_z3': g4,
        'g5_pinned_sha256': {str(p.relative_to(ROOT)): sha(p) for p in pinned},
        'blockers': {'B4': 'closed (Turn 1109), replayed in G1', 'B5': 'closed (Turn 1115/1120), replayed in G1',
                     'B6': 'gate passed on %d fresh key sets in G2; Red-Team sign-off required' % len(SHARDS)},
        'open_for_adoption': ['Red-Team B6 sign-off and veto withdrawal',
                              'ARM64 r_FE below 1,483/K or R1.2 fallback exercised',
                              'Bitcoin Core regtest relay and block replay of a 0xc4 disclosure plus reference spend'],
        'elapsed_s': round(time.monotonic() - t0, 1),
    }
    print(json.dumps(out, indent=1, sort_keys=True), flush=True)
    print('PASS: SIT-BIP-0304 R3-F freeze; R3 worst block %.3f <= %.1f; B6 %d cases on %d shards, 0 divergences'
          % (g1['worst_block_stock_checks'], BUDGET, g2['total_cases'], len(SHARDS)), flush=True)


if __name__ == '__main__':
    main()
