#!/usr/bin/env python3
'''Red-Team audit: the dormant-owner CR-F opening discloses the protected key with its fee frozen.

Turn 846 proposed E0*: a CR-F1 commitment that confirms while the protected key K is undisclosed,
funded by a sponsor or a fresh key. The owner is safe if the opening confirms within 144 blocks of
its broadcast (a stall of at most 143 blocks). This file checks what that condition costs.
  1. Blind pre-commitment is closed: canonical CR-R2 hashes K into c, so commitments made
     without K open nothing (a control commitment made with K opens).
  2. Fee lock: CR-F F2/F5 fix the package fee at the committed reserve R. The owner cannot add an
     input, raise the child fee or change the reserve after K is public.
  3. R_min prices a paying griefer (cost > 100x V), not organic congestion. The package fee rate
     is f_R = R_min / package_vB. If every block for 144 blocks clears above f_R, an attacker who
     commits right after the broadcast opens at disclosure + 145. A commitment needs only K, so the
     CRQC has about 144 block intervals (~24 h) to recover the private key.
  4. Broadcast depth gate: all 144 confirmation chances lie inside the 144..2016 window only when
     the opening is broadcast at tip depth 143..1872.
  5. The 144-block clock starts at first disclosure (broadcast), not at maturity.
Offline model; no funds at risk; consensus, R6.20, v0.6 and v0.7 rule text unchanged.
'''
import hashlib
import importlib.util
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
CRF = ROOT / 'specs' / 'drafts' / 'sit_commit_reveal_v02_freeze.py'
CR2 = ROOT / 'specs' / 'drafts' / 'sit_commit_reveal_r2_canonical.py'
VERIFY = 'python3 implementation/redteam/dormant_reveal_fee_lock_audit.py'
COIN = 100_000_000
PHI = Fraction(99, 100)
VALUES_SAT = (COIN // 1000, COIN // 100, COIN // 10, COIN, 10 * COIN, 50 * COIN, 100 * COIN)
LEVELS = (1, 2, 5, 10, 25, 50, 100, 300)   # scenario: every block clears above this rate (sat/vB)
F_CEIL = 100                                # example wallet reserve floor (sat/vB)
CHANCES = 144                               # owner confirmation chances before the attacker can open
BLIND_GUESSES = 1000
RECOMMIT_WU = 616                           # Turn 840 DR-1 E0 sponsored commitment weight
KINDS = ('p2wpkh', 'p2sh_p2wpkh', 'p2pkh')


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


def varint(n):
    require(0 <= n < 0xFD, 'single-byte varint')
    return bytes([n])


def opening_parent(kind, reserve, p2a):
    # Serialized TRUC opening of one dormant output: destination plus committed P2A reserve.
    key = bytes([2]) + h(b'dormant-owner-key')
    sig = bytes([0x30]) + bytes(70) + bytes([0x01])     # 72 B: worst-case DER plus sighash byte
    keyhash = h(b'hash160-placeholder')[:20]
    prev = h(b'dormant-funding') + (0).to_bytes(4, 'little')
    if kind == 'p2wpkh':
        script_sig, wit = b'', [sig, key]
    elif kind == 'p2sh_p2wpkh':
        redeem = bytes([0x00, 0x14]) + keyhash
        script_sig, wit = varint(len(redeem)) + redeem, [sig, key]
    elif kind == 'p2pkh':
        script_sig, wit = varint(len(sig)) + sig + varint(len(key)) + key, None
    else:
        raise ValueError(kind)
    txin = prev + varint(len(script_sig)) + script_sig + (0xFFFFFFFD).to_bytes(4, 'little')
    dest = bytes([0x51, 0x20]) + h(b'pq-destination')
    outs = [(COIN // 1000, dest), (reserve, p2a)]
    ser_outs = b''.join(v.to_bytes(8, 'little') + varint(len(s)) + s for v, s in outs)
    base = (3).to_bytes(4, 'little') + varint(1) + txin + varint(len(outs)) + ser_outs + bytes(4)
    witness = b'' if wit is None else varint(len(wit)) + b''.join(varint(len(x)) + x for x in wit)
    weight = 4 * len(base) + (0 if wit is None else 2 + len(witness))
    return {'base_bytes': len(base), 'witness_bytes': len(witness), 'weight_wu': weight,
            'vsize': (weight + 3) // 4}


def z3_checks(lo, hi):
    out = {}
    b, hca, ha, hco = z3.Ints('b hca ha hco')
    # K first disclosed by the owner's broadcast after tip b; attacker commits at b+1 at the earliest.
    s = z3.Solver()
    s.add(hca >= b + 1, ha - hca >= lo, ha - hca <= hi, ha <= b + CHANCES)
    out['attacker_opens_within_144_of_disclosure'] = str(s.check())
    s = z3.Solver()
    s.add(hca == b + 1, ha - hca >= lo, ha - hca <= hi, ha == b + CHANCES + 1)
    out['attacker_opens_at_disclosure_plus_145'] = str(s.check())
    # Broadcast at tip depth d; confirmation chances at depths d+1 .. d+144.
    d, i = z3.Ints('d i')
    s = z3.Solver()
    s.add(d >= lo - 1, d <= hi - CHANCES, i >= 1, i <= CHANCES, z3.Or(d + i < lo, d + i > hi))
    out['gate_depth_143_to_1872_some_chance_invalid'] = str(s.check())
    s = z3.Solver()
    s.add(d == hi - CHANCES + 1, i == CHANCES, d + i > hi)
    out['broadcast_depth_1873_loses_last_chance'] = str(s.check())
    # The clock runs from first disclosure: a late broadcast is safe but violates 'within 143 of maturity'.
    s = z3.Solver()
    s.add(d == 1000, i == 100, d + i >= lo, d + i <= hi, d + i > lo + 143, d + CHANCES + 1 > d + i)
    out['late_safe_opening_excluded_by_maturity_wording'] = str(s.check())
    # After disclosure, an owner recommitment cannot mature strictly before the attacker's.
    s = z3.Solver()
    s.add(hco >= b + 1, hca == b + 1, hco + lo < hca + lo)
    out['post_disclosure_recommit_strictly_first'] = str(s.check())
    return out


def main():
    t0 = time.time()
    crf = load(CRF, 'crf')
    r2 = load(CR2, 'cr2')
    lo, hi = crf.MATURE_MIN, crf.MATURE_MAX
    require((lo, hi) == (144, 2016), ('CR-F1 window', lo, hi))
    require(crf.child_vsize(5) == crf.OWNER_CHILD_VB == 65, 'owner child 65 vB')
    r100 = crf.r_min(100 * COIN, PHI)
    require(r100 == 14335151, ('R_min 100 BTC', r100))

    # 1. Blind pre-commitment against canonical CR-R2 (K is hashed into c).
    key = bytes([2]) + h(b'dormant-owner-key')
    op = r2.outpoint(h(b'dormant-funding'), 0)
    touts = [(99000, bytes([0x00, 0x14]) + h(b'thief-dest')[:20]), (0, r2.P2A_SCRIPT)]
    S = 3000
    blind = []
    for g in range(BLIND_GUESSES):
        kg = bytes([2 + (g & 1)]) + h(b'guess' + g.to_bytes(4, 'little'))
        require(kg != key, 'guess equals key')
        blind.append((S - 500, r2.commitment_output(r2.commitment(kg, op, touts))))
    idx = r2.build(blind, S - 1)
    blind_opens = int(r2.protected_spend_valid(idx.entries, S - 1, key, op, touts))
    ctl = r2.build(blind + [(S - 500, r2.commitment_output(r2.commitment(key, op, touts)))], S - 1)
    control_opens = bool(r2.protected_spend_valid(ctl.entries, S - 1, key, op, touts))
    require(blind_opens == 0 and control_opens, ('blind precommit', blind_opens, control_opens))

    # 2. Fee lock under CR-F F2/F5.
    fee_lock = {
        'canonical_child': crf.check(crf.opening(r100), crf.child(r100)),
        'owner_adds_fee_input': crf.check(crf.opening(r100), crf.child(r100, extra_in=True)),
        'child_spends_more_than_R': crf.check(crf.opening(r100), crf.child(r100, spent=r100 + 10000)),
        'reserve_raised_after_commit': crf.check(dict(crf.opening(r100), reserve_value=r100 + 10000),
                                                 crf.child(r100)),
    }
    want = {'canonical_child': 'ok', 'owner_adds_fee_input': 'extra_inputs',
            'child_spends_more_than_R': 'fee_mismatch',
            'reserve_raised_after_commit': 'reserve_not_committed'}
    require(fee_lock == want, ('fee lock', fee_lock))

    # 3. Package fee rate, organic-congestion exposure and paid-griefing cost.
    parents = {k: opening_parent(k, r100, r2.P2A_SCRIPT) for k in KINDS}
    require({k: v['vsize'] for k, v in parents.items()} ==
            {'p2wpkh': 135, 'p2sh_p2wpkh': 158, 'p2pkh': 214}, parents)
    pkg = {k: parents[k]['vsize'] + crf.OWNER_CHILD_VB for k in KINDS}
    rows = []
    prev_r = 0
    for v in VALUES_SAT:
        r = crf.r_min(v, PHI)
        require(r >= prev_r, 'R_min monotone')
        prev_r = r
        for k in KINDS:
            f = Fraction(r, pkg[k])
            grief = CHANCES * crf.BLOCK_NET_VB * f
            r_fix = max(r, F_CEIL * pkg[k])
            rows.append({'coin_btc': v / COIN, 'script': k, 'package_vb': pkg[k], 'R_min_sat': r,
                         'fee_rate_sat_vb': round(float(f), 3),
                         'max_level_survived': max([L for L in LEVELS if f > L], default=0),
                         'lost_at_levels': [L for L in LEVELS if f <= L],
                         'paid_grief_cost_over_coin': round(float(grief / v), 1),
                         'rf1_reserve_sat_at_100_sat_vb': r_fix,
                         'rf1_fee_pct_of_coin': round(100.0 * r_fix / v, 3)})

    def losers(kind, level):
        return sum(1 for x in rows if x['script'] == kind and level in x['lost_at_levels'])

    lost = {k: {str(L): losers(k, L) for L in LEVELS} for k in KINDS}
    require(lost['p2wpkh']['10'] == 2 and lost['p2wpkh']['100'] == 3, ('losers', lost))
    min_grief = min(x['paid_grief_cost_over_coin'] for x in rows)
    require(min_grief > 100, ('grief ratio', min_grief))

    z = z3_checks(lo, hi)
    expect = {
        'attacker_opens_within_144_of_disclosure': 'unsat',
        'attacker_opens_at_disclosure_plus_145': 'sat',
        'gate_depth_143_to_1872_some_chance_invalid': 'unsat',
        'broadcast_depth_1873_loses_last_chance': 'sat',
        'late_safe_opening_excluded_by_maturity_wording': 'sat',
        'post_disclosure_recommit_strictly_first': 'unsat',
    }
    require(z == expect, ('z3', z))
    gate = [lo - 1, hi - CHANCES]

    report = {
        'schema': 'sitoshi/redteam-dormant-reveal-fee-lock/1',
        'target': 'Turn 846 E0* (undisclosed-key CR-F1 commitment, sponsor or fresh-key funded) for dormant hashed-key wallets',
        'crf1_window_blocks': [lo, hi],
        'blind_precommit': {'guesses': BLIND_GUESSES, 'opens': blind_opens, 'control_with_K_opens': control_opens,
                            'reason': 'CR-R2 c = TaggedHash(K || outpoint || sha_outputs)'},
        'fee_lock_vectors': fee_lock,
        'opening_parents': parents,
        'package_vb': pkg,
        'rows': rows,
        'lost_counts_by_level': lost,
        'min_paid_grief_cost_over_coin': min_grief,
        'attacker_crqc_budget_blocks': CHANCES,
        'broadcast_depth_gate': gate,
        'broadcast_slack_blocks': gate[1] - gate[0],
        'recommit_cost_wu_if_never_broadcast': RECOMMIT_WU,
        'z3': z,
        'proposed_rules': {
            'RF-1': 'Reserve floor: R >= max(R_min(V, phi), ceil(f_ceil * package_vB)); the wallet picks f_ceil, the fee rate it wants to survive for 144 blocks.',
            'RF-2': 'Broadcast gate: broadcast only at commitment tip depth 143..1872 and only while the next-block minimum fee rate is below f_R; until then K stays undisclosed.',
            'RF-3': 'If no low-fee broadcast slot appears before depth 1872, recommit with a larger R (616 WU sponsor commitment); never recommit after a broadcast.',
            'wording': 'Replace opens within 143 blocks of maturity with confirms within 144 blocks of its first broadcast.',
        },
        'scope': ('Offline model. Fee-rate levels are scenarios, not historical data. Paid griefing assumes the attacker must outbid f_R in all 144 blocks of 997,940 vB. Every confirmation chance counts as one block. Mempool eviction and pinning beyond CR-F R_min are out of scope. No funds at risk; consensus, R6.20, v0.6 and v0.7 rule text unchanged.'),
        'source_sha256': sha(Path(__file__)),
        'crf_source_sha256': sha(CRF),
        'cr2_source_sha256': sha(CR2),
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.time() - t0, 2),
        'result': 'PASS',
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS Red-Team dormant reveal fee lock: blind precommit %d/%d; fee-lock vectors 4/4; '
          'p2wpkh lost at 10 sat/vB %d/7, at 100 sat/vB %d/7; min paid-grief ratio %.1fx; '
          'gate depth %d..%d; z3 ok; %.2fs'
          % (blind_opens, BLIND_GUESSES, lost['p2wpkh']['10'], lost['p2wpkh']['100'], min_grief,
             gate[0], gate[1], report['wall_seconds']))
    return 0


if __name__ == '__main__':
    sys.exit(main())
