#!/usr/bin/env python3
# Red-Team audit of Turn 840 DR-1 (specs/drafts/sit_bip_dormant_recovery_evidence_rule.py).
# DR-1 admits exactly one evidence class, E0 'CR-R4 commitment made before a CRQC exists'.
# Frozen CR-F1 (specs/drafts/sit_commit_reveal_v02_freeze.py) lets a commitment open only at
# depth 144..2016. This file checks three claims:
#   1. A pre-CRQC commitment expires 2016 blocks after it confirms. So it cannot recover an
#      owner who returns more than 2015 blocks after the CRQC arrives, which rules out every
#      genuinely dormant owner.
#   2. 'Before a CRQC exists' cannot be computed from chain data. If a flag height stands in for
#      it and the CRQC arrives secretly before the flag, an attacker's commitments on exposed
#      keys count as admissible.
#   3. Replacement condition: the commitment confirms while the protected key is undisclosed
#      (chain, xpub, PSBT) and is funded by a sponsor or a fresh key. That recovers unexposed
#      owners at any return time. Exposed keys stay lost (the honest limit).
# Offline model; no funds at risk; consensus, R6.20, v0.6 and v0.7 rule text unchanged.
import hashlib
import importlib.util
import json
import sys
import time
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
DR1 = ROOT / 'specs' / 'drafts' / 'sit_bip_dormant_recovery_evidence_rule.py'
CRF = ROOT / 'specs' / 'drafts' / 'sit_commit_reveal_v02_freeze.py'
VERIFY = 'python3 implementation/redteam/dormant_dr1_precrqc_window_audit.py'
BLOCKS_PER_YEAR = 52560
# Return offsets after CRQC arrival: 0, ~1 week, last valid block, first invalid block,
# then 1, 6, 12 and 25 years (Turn 841 used 0/6/12/25 years).
OFFSETS = (0, 1008, 2015, 2016, BLOCKS_PER_YEAR, 6 * BLOCKS_PER_YEAR,
           12 * BLOCKS_PER_YEAR, 25 * BLOCKS_PER_YEAR)
OPEN_DELAY_TOLERATED = 143   # Turn 842: sponsor/fresh-key path safe for stalls <= 143 blocks


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def opens(hc, h, lo, hi):
    return lo <= h - hc <= hi


def policy_precrqc(off, lo, hi):
    # Best case for DR-1 as headlined: the owner committed at hq-1, the last pre-CRQC block,
    # then went dormant. They return at hq+off and open as soon as the commitment is mature.
    hq = 1_000_000
    hc = hq - 1
    h_open = max(hq + off, hc + lo)
    return opens(hc, h_open, lo, hi)


def policy_undisclosed(off, lo, hi, exposed, crqc_latency_blocks=1):
    # Replacement: commit at return (hq+off), confirmed while the key is undisclosed, funded by a
    # sponsor or a fresh key, opened immediately at maturity.
    # Exposed key: the attacker commits at hq+latency and opens at maturity; same height means a
    # fee auction the owner loses (Turn 842).
    # Unexposed key: the key is first revealed by the owner's own opening, so any attacker
    # commitment is younger and the owner wins (Turn 842, delay <= 143).
    hq = 1_000_000
    hc_o = hq + off
    h_open_o = hc_o + lo
    require(opens(hc_o, h_open_o, lo, hi), 'owner opening out of window')
    if not exposed:
        return True
    hc_a = hq + crqc_latency_blocks
    h_open_a = hc_a + lo
    return h_open_o < h_open_a


def z3_checks(lo, hi):
    out = {}
    hq, hc, hr = z3.Ints('hq hc hr')
    s = z3.Solver()
    s.add(hc < hq, hr >= hq + hi, hr - hc >= lo, hr - hc <= hi)
    out['precrqc_commitment_opens_at_or_after_hq_plus_2016'] = str(s.check())
    s = z3.Solver()
    s.add(hc < hq, hr == hq + hi - 1, hr - hc >= lo, hr - hc <= hi)
    out['precrqc_commitment_opens_at_hq_plus_2015'] = str(s.check())
    # Decidability: the same chain (same hc), two CRQC arrival heights, different verdicts.
    hq1, hq2 = z3.Ints('hq1 hq2')
    s = z3.Solver()
    s.add(hc < hq1, z3.Not(hc < hq2))
    out['same_chain_two_crqc_heights_disagree'] = str(s.check())
    # Flag-height proxy: the CRQC arrives secretly at hq < H_flag; the attacker commits on an
    # exposed key at hq+1 and that commitment counts as pre-flag.
    hflag, ha = z3.Ints('hflag ha')
    s = z3.Solver()
    s.add(hq < hflag, ha == hq + 1, ha < hflag)
    out['secret_lead_attacker_commit_admitted_under_flag'] = str(s.check())
    # Undisclosed-key path: the attacker can only commit after the owner's opening reveals the key.
    # Owner opening confirms at hc+lo+D. Can the attacker open at or before it?
    D, hca = z3.Ints('D hca')
    s = z3.Solver()
    s.add(D >= 0, D <= OPEN_DELAY_TOLERATED, hca >= hc + lo, hca + lo <= hc + lo + D)
    out['undisclosed_attacker_opens_by_owner_delay_le_143'] = str(s.check())
    s = z3.Solver()
    s.add(D == OPEN_DELAY_TOLERATED + 1, hca >= hc + lo, hca + lo <= hc + lo + D)
    out['undisclosed_attacker_opens_by_owner_delay_144'] = str(s.check())
    return out


def main():
    t0 = time.time()
    dr1 = load(DR1, 'dr1')
    crf = load(CRF, 'crf')
    lo, hi = crf.MATURE_MIN, crf.MATURE_MAX
    require((lo, hi) == (144, 2016), ('CR-F1 window', lo, hi))
    e0 = dr1.CLASSES['E0_cr_r4_precrqc_commitment']
    require(e0['tx_weight'] == 616 and e0['forgeable_under'] == [], e0)
    table = dr1.evaluate()
    require([k for k, r in table.items() if r['admissible_dr1']] == ['E0_cr_r4_precrqc_commitment'],
            'DR-1 admissible set changed')
    dr1_doc = dr1.__doc__ or ''
    dr1_states_window = ('2016' in dr1_doc) or ('144' in dr1_doc)
    e0_has_window_field = any(k in e0 for k in ('window', 'max_depth', 'expiry'))

    forge = dr1.xpub_forgery_check()
    require(forge['xpub_path_equals_seed_path'] == forge['children_checked'], forge)

    rows = []
    for off in OFFSETS:
        rows.append({
            'return_offset_blocks': off,
            'return_offset_years': round(off / BLOCKS_PER_YEAR, 3),
            'precrqc_e0_best_case': policy_precrqc(off, lo, hi),
            'undisclosed_key_unexposed': policy_undisclosed(off, lo, hi, exposed=False),
            'undisclosed_key_exposed': policy_undisclosed(off, lo, hi, exposed=True),
        })
    n = len(rows)
    pre = sum(r['precrqc_e0_best_case'] for r in rows)
    unexp = sum(r['undisclosed_key_unexposed'] for r in rows)
    exp_ = sum(r['undisclosed_key_exposed'] for r in rows)
    max_pre_offset = max(r['return_offset_blocks'] for r in rows if r['precrqc_e0_best_case'])
    require(pre == 3 and max_pre_offset == 2015, ('pre-CRQC recoveries', pre, max_pre_offset))
    require(unexp == n and exp_ == 1, ('replacement', unexp, exp_))
    dormant_rows = [r for r in rows if r['return_offset_blocks'] >= BLOCKS_PER_YEAR]
    require(not any(r['precrqc_e0_best_case'] for r in dormant_rows), 'dormant pre-CRQC recovery')

    z = z3_checks(lo, hi)
    expect = {
        'precrqc_commitment_opens_at_or_after_hq_plus_2016': 'unsat',
        'precrqc_commitment_opens_at_hq_plus_2015': 'sat',
        'same_chain_two_crqc_heights_disagree': 'sat',
        'secret_lead_attacker_commit_admitted_under_flag': 'sat',
        'undisclosed_attacker_opens_by_owner_delay_le_143': 'unsat',
        'undisclosed_attacker_opens_by_owner_delay_144': 'sat',
    }
    require(z == expect, ('z3', z))

    report = {
        'schema': 'sitoshi/redteam-dormant-dr1-precrqc-window/1',
        'target': 'Turn 840 DR-1 evidence class E0 (pre-CRQC CR-R4 commitment) under frozen CR-F1',
        'crf1_window_blocks': [lo, hi],
        'dr1_text_states_crf1_window': dr1_states_window,
        'dr1_e0_table_has_window_field': e0_has_window_field,
        'dr1_e0_tx_weight_wu': e0['tx_weight'],
        'return_rows': rows,
        'recovered': {'precrqc_e0_best_case': '%d/%d' % (pre, n),
                      'undisclosed_key_unexposed': '%d/%d' % (unexp, n),
                      'undisclosed_key_exposed': '%d/%d' % (exp_, n)},
        'precrqc_last_recoverable_offset_blocks': max_pre_offset,
        'bip84_xpub_derivable_pubkeys': '%d/%d' % (forge['xpub_path_equals_seed_path'],
                                                   forge['children_checked']),
        'z3': z,
        'proposed_dr1_e0_replacement': ('E0*: a CR-F1 commitment that confirms while the protected key is '
                                        'undisclosed on chain, in exported xpubs and in PSBT fields, funded '
                                        'by a sponsor or a fresh key, and opened within 143 blocks of '
                                        'maturity. Drop the pre-CRQC qualifier: consensus cannot evaluate '
                                        'it, and CR-F1 expiry stops it from ever covering a dormant owner.'),
        'scope': ('Offline height model. The owner opens immediately at maturity; the attacker needs 1 '
                  'block of CRQC latency on exposed keys; same-height openings are a fee auction the owner '
                  'loses (Turn 842). Pre-CRQC row is DR-1 best case (commit at hq-1). No funds at risk; '
                  'consensus, R6.20, v0.6 and v0.7 rule text unchanged.'),
        'source_sha256': sha(Path(__file__)),
        'dr1_source_sha256': sha(DR1),
        'crf_source_sha256': sha(CRF),
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.time() - t0, 2),
        'result': 'PASS',
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS Red-Team DR-1 pre-CRQC window: E0 best case %d/%d (last offset %d blocks); '
          'undisclosed-key replacement %d/%d unexposed, %d/%d exposed; xpub-derivable %d/%d; z3 ok; %.2fs'
          % (pre, n, max_pre_offset, unexp, n, exp_, n, forge['xpub_path_equals_seed_path'],
             forge['children_checked'], report['wall_seconds']))
    return 0


if __name__ == '__main__':
    sys.exit(main())
