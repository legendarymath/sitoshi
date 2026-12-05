#!/usr/bin/env python3
'''SIT-BIP-0001 DR-3 R3: pre-committed reserve ladders for dormant-owner CR-F openings.

Why R3. Turn 852 (implementation/redteam/dormant_reveal_fee_lock_audit.py) showed that
CR-F F2/F5 freeze the opening fee at the committed reserve R. Once the opening is
broadcast the key K is public and the owner cannot raise the fee. An attacker who
commits in the next block opens at first broadcast + 145, so a coin committed at R_min is
lost if every block for 144 blocks clears above R_min / package_vB. The Red-Team fix RF-1
(R >= f_ceil * package_vB) works but burns the ceiling fee on every migration, because the
P2A child must spend exactly R.

Idea. CR-R2 hashes the opening outputs into the commitment, so each reserve value gives a
different commitment. DR-1 R2 admits each commitment that confirmed while K was
unexposed. A wallet can therefore commit a ladder of openings R_0 < R_1 < ... < R_top for
the same output in one sponsor transaction, before K is ever disclosed. After broadcast it
replaces a stalled opening with a higher rung. Every rung predates the disclosure, so the
attacker's first commitment still cannot mature before first broadcast + 145. The owner
burns only the rung that confirms.

NORMATIVE TEXT (Architect draft R3; DR-1 R2 consensus text and CR-F unchanged)

DR-1 (R2, unchanged) FirstExposure(HASH160(K)) > height(C); opening at depth 144..2016;
     the first confirmed admissible opening wins. Several commitments to the same output
     with different committed outputs MAY coexist; each is judged independently.
DR-3 (R3) Wallet duties, replacing R2 item (iv):
  RL-1 Ladder. Before disclosure, commit R_0 = max(R_min(V), 1 sat/vB * P),
       R_(i+1) = max(2 R_i, R_i + 1 sat/vB * P), stopping below
       R_top = min(max(R_min, 500 sat/vB * P), floor(V/2)), then R_top itself, where P is
       the opening package vsize. If R_top is closer than 1 sat/vB * P to the previous
       rung, R_top replaces that rung. All rungs go in one sponsor-funded transaction:
       616 WU plus 172 WU per extra zero-value OP_RETURN output where multi-OP_RETURN relay
       policy applies, otherwise 616 WU per rung.
  RL-2 Gate. Broadcast the first rung only at commitment depth 143..1872 (Turn 852 RF-2).
  RL-3 Escalation. Rungs only move upward. Before block t after first broadcast, the active
       rung is the highest of: the current rung; rung index floor((t-1)/12); and the lowest
       rung whose fee rate exceeds 1.25 x the previous block's minimum included fee rate
       (the top rung if none does). With at most 11 rungs the top rung is active for at
       least the last 24 of the 144 blocks.
  RL-4 Recommit only before any broadcast (Turn 852 RF-3). A wallet that has broadcast
       never recommits.
  RL-5 The 144-block safety clock starts at first broadcast, not at maturity.
RL-1..RL-5 are wallet policy. Replacing a TRUC opening and its P2A child with a higher rung
relies on 1-parent-1-child package RBF, which needs a Bitcoin Core regtest check.

This script (1) builds ladders for Turn 852's 7 coin sizes and 3 encodings, (2) checks
every rung with the frozen CR-F structural check and the canonical CR-R2 commitment
index, (3) replays 12 fee paths against three reserve strategies (R_min only, RF-1 at
100 sat/vB, ladder) and (4) runs Z3 timing and replacement obligations.
'''
import hashlib
import importlib.util
import json
import statistics
import sys
import time
from fractions import Fraction
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
CRF_PATH = ROOT / 'specs' / 'drafts' / 'sit_commit_reveal_v02_freeze.py'
CR2_PATH = ROOT / 'specs' / 'drafts' / 'sit_commit_reveal_r2_canonical.py'
RT_PATH = ROOT / 'implementation' / 'redteam' / 'dormant_reveal_fee_lock_audit.py'
R2_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_dormant_recovery_evidence_rule_r2.py'
VERIFY = 'python3 specs/drafts/sit_bip_dormant_recovery_evidence_rule_r3.py'
COIN = 100_000_000
PHI = Fraction(99, 100)
VALUES_SAT = (COIN // 1000, COIN // 100, COIN // 10, COIN, 10 * COIN, 50 * COIN, 100 * COIN)
KINDS = ('p2wpkh', 'p2sh_p2wpkh', 'p2pkh')
LEVELS = (1, 2, 5, 10, 25, 50, 100, 300)
CHANCES = 144
F_RF1 = 100          # Turn 852 RF-1 example ceiling (sat/vB)
F_TOP = 500          # ladder top-rung target (sat/vB), capped at V/2
RELAY_FLOOR = 1      # conservative minimum relay fee rate (sat/vB)
INCR = 1             # conservative incremental relay fee for replacement (sat/vB)
STEP = 12            # forced escalation interval (blocks)
MAX_RUNGS = 11
TOP_TAIL = 24
MARGIN = Fraction(5, 4)
COMMIT_WU = 616      # Turn 840 sponsored commitment with change
EXTRA_RUNG_WU = 4 * (8 + 1 + 34)


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def h(b):
    return hashlib.sha256(b).digest()


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def build_ladder(v, pkg, rmin):
    top = min(max(rmin, F_TOP * pkg), v // 2)
    if top < rmin:
        return None
    step = INCR * pkg
    rungs = [min(max(rmin, RELAY_FLOOR * pkg), top)]
    while True:
        nxt = max(2 * rungs[-1], rungs[-1] + step)
        if nxt >= top:
            break
        rungs.append(nxt)
    if rungs[-1] != top:
        if top - rungs[-1] >= step:
            rungs.append(top)
        else:
            rungs[-1] = top
    return rungs


def fee_paths():
    p = {}
    for lv in LEVELS:
        p['flat_%d' % lv] = (lv, [lv] * CHANCES)
    p['jump_3_to_300'] = (3, [300] * CHANCES)
    p['day_150_then_2'] = (150, [150] * 130 + [2] * (CHANCES - 130))
    p['ramp_1_plus_4t'] = (1, [1 + 4 * t for t in range(1, CHANCES + 1)])
    p['saw_400_2_every_6'] = (400, [400 if ((t - 1) // 6) % 2 == 0 else 2 for t in range(1, CHANCES + 1)])
    return p


def run_fixed(r, pkg, ms):
    rate = Fraction(r, pkg)
    for t, m in enumerate(ms, 1):
        if rate > m:
            return {'block': t, 'fee_sat': r}
    return None


def run_ladder(rungs, pkg, m0, ms):
    active, repl, obs = 0, 0, m0
    for t in range(1, CHANCES + 1):
        floor_i = min((t - 1) // STEP, len(rungs) - 1)
        adapt = next((i for i, r in enumerate(rungs) if Fraction(r, pkg) > MARGIN * obs), len(rungs) - 1)
        new = max(active, floor_i, adapt)
        if t > 1 and new != active:
            repl += 1
        active = new
        if Fraction(rungs[active], pkg) > ms[t - 1]:
            return {'block': t, 'fee_sat': rungs[active], 'rung': active, 'replacements': repl}
        obs = ms[t - 1]
    return None


def z3_checks(lo, hi):
    out = {}
    b, hc, fe, hca, ha = z3.Ints('b hc fe hca ha')
    s = z3.Solver(); s.add(b - hc >= lo - 1, fe >= b + 1, fe <= hc)
    out['rung_inadmissible_after_gated_broadcast'] = str(s.check())
    s = z3.Solver(); s.add(hca >= b + 1, ha - hca >= lo, ha <= b + CHANCES)
    out['attacker_opens_within_144_of_first_broadcast'] = str(s.check())
    s = z3.Solver(); s.add(hca == b + 1, ha - hca == lo, ha == b + CHANCES + 1)
    out['attacker_opens_at_first_broadcast_plus_145'] = str(s.check())
    d, i = z3.Ints('d i')
    s = z3.Solver(); s.add(d >= lo - 1, d <= hi - CHANCES, i >= 1, i <= CHANCES, z3.Or(d + i < lo, d + i > hi))
    out['escalation_outside_crf1_window_under_gate'] = str(s.check())
    k = z3.Int('k')
    s = z3.Solver(); s.add(k >= 1, k <= MAX_RUNGS, STEP * (k - 1) + 1 > CHANCES - TOP_TAIL + 1)
    out['top_rung_active_fewer_than_24_blocks'] = str(s.check())
    s = z3.Solver(); s.add(k == MAX_RUNGS + 1, STEP * (k - 1) + 1 > CHANCES - TOP_TAIL + 1)
    out['twelve_rungs_shorten_top_tail'] = str(s.check())
    r0, r1, inc = z3.Ints('r0 r1 inc')
    s = z3.Solver(); s.add(inc >= 1, r0 >= 1, r1 >= 2 * r0, r1 >= r0 + inc, r1 - r0 < inc)
    out['rung_step_below_replacement_increment'] = str(s.check())
    ftop, frf1, lv, c = z3.Reals('ftop frf1 lv c')
    mg = z3.RealVal('5/4')
    s = z3.Solver(); s.add(lv >= 0, ftop >= frf1, frf1 > lv, z3.Or(c > mg * lv, c == ftop), z3.Not(c > lv))
    out['ladder_misses_flat_level_rf1_clears'] = str(s.check())
    s = z3.Solver(); s.add(lv == 5, frf1 == 100, c == z3.RealVal('7.495'), c > mg * lv, c < frf1)
    out['ladder_cheaper_than_rf1_at_flat_5'] = str(s.check())
    return out


def main():
    t0 = time.time()
    crf = load(CRF_PATH, 'crf')
    cr2 = load(CR2_PATH, 'cr2')
    rt = load(RT_PATH, 'rt852')
    lo, hi = crf.MATURE_MIN, crf.MATURE_MAX
    require((lo, hi) == (144, 2016), ('CR-F1 window', lo, hi))
    require(crf.r_min(100 * COIN, PHI) == 14335151, 'R_min 100 BTC drift')
    parents = {k: rt.opening_parent(k, 14335151, cr2.P2A_SCRIPT) for k in KINDS}
    pkg = {k: parents[k]['vsize'] + crf.OWNER_CHILD_VB for k in KINDS}
    require(pkg == {'p2wpkh': 200, 'p2sh_p2wpkh': 223, 'p2pkh': 279}, ('package vsize', pkg))

    pub = bytes([2]) + h(b'dormant-owner-key')
    op = cr2.outpoint(h(b'dormant-funding'), 0)
    dest = bytes([0x51, 0x20]) + h(b'pq-destination')
    tip = 2999
    ladders, crf_ok, idx_ok, refused = {}, 0, 0, 0
    for v in VALUES_SAT:
        rmin = crf.r_min(v, PHI)
        for k in KINDS:
            p = pkg[k]
            rungs = build_ladder(v, p, rmin)
            require(rungs is not None, ('no ladder', v, k))
            require(rungs[0] >= rmin and 1 <= len(rungs) <= MAX_RUNGS, ('ladder shape', v, k, rungs))
            for a, b2 in zip(rungs, rungs[1:]):
                require(b2 - a >= INCR * p, ('replacement step', v, k, a, b2))
            outs = [[(v - r, dest), (r, cr2.P2A_SCRIPT)] for r in rungs]
            for r in rungs:
                require(crf.check(crf.opening(r, v=v), crf.child(r)) == 'ok', ('CR-F rung', v, k, r))
                crf_ok += 1
            commits = [(tip - 499, cr2.commitment_output(cr2.commitment(pub, op, o))) for o in outs]
            require(len({c[1] for c in commits}) == len(rungs), 'rung commitments collide')
            idx = cr2.build(commits, tip)
            for o in outs:
                require(cr2.protected_spend_valid(idx.entries, tip, pub, op, o), ('rung does not open', v, k))
                idx_ok += 1
            if len(rungs) > 1:
                solo = cr2.build(commits[:1], tip)
                for o in outs[1:]:
                    require(not cr2.protected_spend_valid(solo.entries, tip, pub, op, o), 'uncommitted rung opened')
                    refused += 1
            ladders[(v, k)] = {'rmin': rmin, 'rf1': max(rmin, F_RF1 * p), 'rungs': rungs}

    require(ladders[(COIN // 100, 'p2wpkh')]['rungs'] == [1499, 2998, 5996, 11992, 23984, 47968, 95936, 100000],
            ('0.01 BTC p2wpkh ladder', ladders[(COIN // 100, 'p2wpkh')]['rungs']))
    require(ladders[(COIN // 1000, 'p2pkh')]['rungs'] == [279, 558, 1116, 2232, 4464, 8928, 17856, 35712, 50000],
            ('0.001 BTC p2pkh ladder', ladders[(COIN // 1000, 'p2pkh')]['rungs']))
    max_rungs = max(len(x['rungs']) for x in ladders.values())

    paths = fee_paths()
    rows, flat5 = [], []
    lost = {'rmin_only': 0, 'rf1_100': 0, 'ladder': 0}
    rmin_flat_lost = {str(lv): 0 for lv in LEVELS}
    for (v, k), lad in ladders.items():
        p = pkg[k]
        for name, (m0, ms) in paths.items():
            a = run_fixed(lad['rmin'], p, ms)
            b2 = run_fixed(lad['rf1'], p, ms)
            c = run_ladder(lad['rungs'], p, m0, ms)
            if a is not None:
                require(b2 is not None and b2['block'] <= a['block'], ('RF-1 worse than R_min', v, k, name))
            if b2 is not None:
                require(c is not None, ('ladder loses where RF-1 survives', v, k, name))
            for key, res in (('rmin_only', a), ('rf1_100', b2), ('ladder', c)):
                lost[key] += int(res is None)
            if k == 'p2wpkh' and name.startswith('flat_') and a is None:
                rmin_flat_lost[name[5:]] += 1
            rows.append({'coin_btc': v / COIN, 'script': k, 'path': name,
                         'rmin_only': a, 'rf1_100': b2, 'ladder': c})
            if name == 'flat_5':
                flat5.append({'coin_btc': v / COIN, 'script': k, 'rungs': len(lad['rungs']),
                              'ladder_fee_sat': c['fee_sat'], 'rf1_fee_sat': b2['fee_sat'],
                              'ladder_fee_pct': round(100.0 * c['fee_sat'] / v, 4),
                              'rf1_fee_pct': round(100.0 * b2['fee_sat'] / v, 4),
                              'commit_wu_multi_op_return': COMMIT_WU + EXTRA_RUNG_WU * (len(lad['rungs']) - 1),
                              'commit_wu_one_per_tx': COMMIT_WU * len(lad['rungs'])})
    require(rmin_flat_lost['10'] == 2 and rmin_flat_lost['100'] == 3, ('Turn 852 baseline drift', rmin_flat_lost))
    require(lost['ladder'] <= lost['rf1_100'] <= lost['rmin_only'], ('loss ordering', lost))
    key_row = [r for r in rows if r['coin_btc'] == 0.01 and r['script'] == 'p2wpkh']
    f5 = [r for r in key_row if r['path'] == 'flat_5'][0]
    f300 = [r for r in key_row if r['path'] == 'flat_300'][0]
    require(f5['ladder']['fee_sat'] == 1499 and f5['rf1_100']['fee_sat'] == 20000, ('flat 5 fees', f5))
    require(f300['rmin_only'] is None and f300['rf1_100'] is None and f300['ladder']['fee_sat'] == 95936,
            ('flat 300', f300))
    ratios = [x['ladder_fee_sat'] / x['rf1_fee_sat'] for x in flat5]

    z = z3_checks(lo, hi)
    expect = {'rung_inadmissible_after_gated_broadcast': 'unsat',
              'attacker_opens_within_144_of_first_broadcast': 'unsat',
              'attacker_opens_at_first_broadcast_plus_145': 'sat',
              'escalation_outside_crf1_window_under_gate': 'unsat',
              'top_rung_active_fewer_than_24_blocks': 'unsat',
              'twelve_rungs_shorten_top_tail': 'sat',
              'rung_step_below_replacement_increment': 'unsat',
              'ladder_misses_flat_level_rf1_clears': 'unsat',
              'ladder_cheaper_than_rf1_at_flat_5': 'sat'}
    require(z == expect, ('z3', z))

    report = {
        'schema': 'sitoshi/dormant-recovery-evidence-rule/3',
        'resolves': 'Turn 852 Red-Team finding (CR-F reveal fee lock); adopts RF-2 gate and RF-3 recommit, replaces RF-1 single ceiling reserve with a pre-committed ladder',
        'rules': ['DR-1 R2 unchanged', 'DR-3 R3 RL-1 ladder', 'RL-2 gate 143..1872', 'RL-3 monotone escalation',
                  'RL-4 recommit only before broadcast', 'RL-5 clock from first broadcast'],
        'crf1_window_blocks': [lo, hi],
        'package_vb': pkg,
        'ladders': {'%s_%s' % (v / COIN, k): x['rungs'] for (v, k), x in ladders.items()},
        'max_rungs': max_rungs,
        'crf_rung_checks_ok': crf_ok,
        'cr2_rung_openings_ok': idx_ok,
        'uncommitted_rungs_refused': refused,
        'fee_paths': list(paths),
        'path_cases': len(rows),
        'losses': lost,
        'turn852_rmin_flat_losses_p2wpkh': rmin_flat_lost,
        'flat_5_comparison': flat5,
        'flat_5_ladder_over_rf1_fee_median': round(statistics.median(ratios), 4),
        'example_0p01_p2wpkh': {'flat_5': f5, 'flat_300': f300},
        'rows': rows,
        'z3': z,
        'scope': ('Offline model. Fee paths are synthetic scenarios, not historical data (Turn 852 bounty T-1847 covers history). '
                  'Each block is one confirmation chance; the owner observes the previous block minimum included fee rate. '
                  'Replacing a TRUC opening plus P2A child with a higher rung assumes 1-parent-1-child package RBF with a 1 sat/vB increment; '
                  'multi-OP_RETURN ladder transactions assume relay policy that admits several OP_RETURN outputs, otherwise one 616 WU commitment per rung. '
                  'Both need Bitcoin Core regtest confirmation. Off-chain key exposure remains the honest limit from DR-1 R2. '
                  'No funds at risk; consensus, CR-F, R6.20 and published v0.7 text unchanged.'),
        'source_sha256': sha(Path(__file__)),
        'crf_source_sha256': sha(CRF_PATH),
        'cr2_source_sha256': sha(CR2_PATH),
        'rt852_source_sha256': sha(RT_PATH),
        'r2_source_sha256': sha(R2_PATH),
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.time() - t0, 2),
        'result': 'PASS',
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS DR-3 R3 reserve ladder: %d ladders, max %d rungs; CR-F rung checks %d, CR-R2 rung openings %d, '
          'uncommitted rungs refused %d; losses over %d path cases R_min %d / RF-1 %d / ladder %d; '
          '0.01 BTC P2WPKH flat 5: %d vs %d sat; flat 300 ladder %d sat; median flat-5 fee ratio %.4f; z3 ok; %.2fs'
          % (len(ladders), max_rungs, crf_ok, idx_ok, refused, len(rows), lost['rmin_only'], lost['rf1_100'],
             lost['ladder'], f5['ladder']['fee_sat'], f5['rf1_100']['fee_sat'], f300['ladder']['fee_sat'],
             statistics.median(ratios), report['wall_seconds']))
    return 0


if __name__ == '__main__':
    sys.exit(main())
