#!/usr/bin/env python3
'''SIT-BIP-0304 R6.9: FE-1 (tapleaf 0xc4) charge of record = 1,636 WU, and freeze (Directive 9).

Evidence: R6.8.1 (T2059) printed R681_ADOPT_FE1_AT_1636_BOTH_REDTEAM_GATES_RELEASED. In one run, Red-Team FE1-G2
released at 1,636 (c_req 1,631, d_max 1.3299% <= G_MIX) and R6.6 -> R666 -> ledger v6 -> F10 released FE-1.
This script reruns neither timing gate (R6.8 timed out doing that). It is static and exact.

Normative text (0 new consensus bytes)
  R6.9-a  The FE-1 disclosure charge is C_FE = 1602 + ceil(1.5*G_MIX/ALPHA_PUB) = 1,636 WU, with
          G_MIX = 1468*ALPHA_PUB - 1. This is the only charge of record.
  R6.9-b  Supersession table. 1,591 (R6.5, R6.5.1, R6.5.2) and 1,625 (R6.7.1 record of R6.7 / FE1-G3 conformance
          minimum) are superseded. 1,631 is FE1-G2's measured c_req and was never a charge. 1,602 stays only as
          the port-budget anchor that ledger v6, R6.5.6, R6.5.9, R6.6 and R6.7 parse (Red-Team FE1-G3 D3). It is
          not a charge.
  R6.9-c  Freeze. SIT-BIP-0304 pricing is frozen for the next release. It reopens only if: port s > 51,092 ps;
          x86 U > 145,706 ps; an unchanged H3 binding delta > G_MIX; or ARM64/RISC-V bounty T-047 measures a
          Keccak grinding gain above G_MIX on a conforming build.
Exit 0 iff every check passes.
'''
import hashlib
import json
import math
import re
import sys
import time
from fractions import Fraction as F
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
DR = ROOT / 'specs' / 'drafts'
SELF = Path(__file__).name
R681 = DR / 'sit_bip_0304_r6_8_1_concurrent_dual_gate_adoption.py'
R671 = DR / 'sit_bip_0304_r6_7_1_trigger_priced_fe1_charge.py'
R67 = DR / 'sit_bip_0304_r6_7_fe1_grind_priced_charge.py'
R6510 = DR / 'sit_bip_0304_r6_5_10_fe1_trigger_price_submission.py'
R656 = DR / 'sit_bip_0304_r6_5_6_mixed_block_freeze.py'
C1 = ROOT / 'implementation' / 'redteam' / 'fe1_c1_charge_of_record_canonicalization.py'

C_FE = 1636
ANCHOR = 1602
BLOCK = 4000000
SUPERSESSION = {1591: 'superseded (R6.5/R6.5.1/R6.5.2)',
                1602: 'port-budget anchor only (ledger v6, FE1-G3 D3)',
                1625: 'superseded (R6.7 / FE1-G3 conformance minimum)',
                1631: 'FE1-G2 measured c_req, never a charge',
                1636: 'CANONICAL charge of record (R6.8.1 released)'}


def log(m):
    print('[0304-r6.9 %5.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None


def const(path, name):
    if not path.exists():
        return None
    t = path.read_text()
    m = re.search(r'^%s\s*=\s*F\((\d+),\s*(\d+)\)' % re.escape(name), t, re.M)
    if m:
        return F(int(m.group(1)), int(m.group(2)))
    m = re.search(r'^%s\s*=\s*([\d_]+)\s*$' % re.escape(name), t, re.M)
    return F(int(m.group(1).replace('_', ''))) if m else None


def zq(x):
    x = F(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def main():
    checks, out = {}, {}
    alpha = const(R67, 'ALPHA_PUB')
    star = const(R67, 'STAR')
    fal_h = const(R656, 'FAL_H')
    c_fal = const(R681, 'C_FALCON')
    t656 = R656.read_text() if R656.exists() else ''
    checks['P1_constants_pinned'] = (
        alpha == F(3459, 5000000) and star == F(550467, 500000) and fal_h == 2306 and c_fal == 1468
        and const(R681, 'C_FE') == C_FE and const(R681, 'C_FE_ANCHOR') == ANCHOR
        and const(R6510, 'C_FE_R6510') == C_FE and const(R671, 'C_FE_R671') == C_FE
        and "'ML-DSA-44': (3256, 1024)" in t656 and "'SLH-DSA-128s': (7859, 496)" in t656)
    if not checks['P1_constants_pinned']:
        print(json.dumps({'checks': checks, 'verdict': 'R69_HOLD_PINS'}, indent=1))
        print('FAIL: 0304-R6.9 | pins')
        sys.exit(1)

    lim = F(6, 5) * fal_h
    g_mix = c_fal * alpha - 1
    head = F(3, 2) * g_mix
    rule = ANCHOR + math.ceil(head / alpha)
    checks['A1_rule_exact_1636'] = rule == C_FE and head / alpha == F(116718, 3459)
    checks['A2_minimal'] = (C_FE - ANCHOR) * alpha >= head and (C_FE - 1 - ANCHOR) * alpha < head
    checks['A3_lim_per_wu_is_alpha'] = lim / BLOCK == alpha
    out.update({'g_mix_pct': float(g_mix * 100), 'head_pct': float(head * 100),
                'room_1636_pct': float((C_FE - ANCHOR) * alpha * 100),
                'room_1635_pct': float((C_FE - 1 - ANCHOR) * alpha * 100)})

    # R6.9-b: every C_FE literal in the 0304 R6 drafts must be in the supersession table.
    lits, unknown = {}, []
    for p in sorted(DR.glob('sit_bip_0304_r6_*.py')):
        if p.name == SELF:
            continue
        vals = sorted({int(v.replace('_', '')) for v in
                       re.findall(r'^C_FE\w*\s*=\s*([\d_]+)\s*$', p.read_text(), re.M)})
        if vals:
            lits[p.name] = vals
            unknown += [(p.name, v) for v in vals if v not in SUPERSESSION]
    checks['B1_no_unknown_c_fe_literal'] = not unknown and len(lits) >= 5
    checks['B2_canonical_present_in_adoption_and_submission'] = (
        C_FE in lits.get(R681.name, []) and C_FE in lits.get(R6510.name, []))
    checks['B3_c1_verdict_template_present'] = C1.exists() and "FE1_C1_CANONICAL_C_FE_" in C1.read_text()
    checks['B4_self_outside_g2_glob'] = not SELF.startswith('sit_bip_0304_r6_5_10')

    # Z3: per-disclosure work at trigger level = 1602*alpha + 1.5*G_MIX (FU); STAR < 1602*alpha is conservative.
    w_fe = ANCHOR * alpha + head
    checks['A4_star_below_anchor_budget'] = star < ANCHOR * alpha
    stock = [(c_fal, F(1)), (3256, fal_h / F(1024)), (7859, fal_h / F(496))]

    def breach(c, stock_on):
        s = z3.Solver()
        n = z3.Int('n_fe')
        ks = [z3.Int('k%d' % i) for i in range(len(stock))]
        f = z3.Int('filler')
        s.add(n >= 0, f >= 0, *[k >= 0 for k in ks])
        if not stock_on:
            s.add(*[k == 0 for k in ks])
        s.add(c * n + sum(w * k for (w, _), k in zip(stock, ks)) + f <= BLOCK)
        work = zq(w_fe) * z3.ToReal(n) + sum(zq(h) * z3.ToReal(k) for (_, h), k in zip(stock, ks))
        s.add(work > zq(lim))
        return str(s.check())

    z = {'Z1_mixed_1636': breach(C_FE, True), 'Z2_fe_only_1635': breach(C_FE - 1, False),
         'Z3_fe_only_1636': breach(C_FE, False)}
    checks['Z_as_expected'] = z == {'Z1_mixed_1636': 'unsat', 'Z2_fe_only_1635': 'sat', 'Z3_fe_only_1636': 'unsat'}
    n35, n36 = BLOCK // (C_FE - 1), BLOCK // C_FE
    out.update({'fe_only_1635': [n35, float(n35 * w_fe)], 'fe_only_1636': [n36, float(n36 * w_fe)],
                'lim_fu': float(lim)})

    fails = [k for k, v in checks.items() if not v]
    verdict = 'R69_FE1_FROZEN_AT_1636_CHARGE_OF_RECORD' if not fails else 'R69_HOLD'
    rep = {'spec': 'SIT-BIP-0304 R6.9', 'c_fe': C_FE, 'anchor': ANCHOR, 'supersession': {str(k): v for k, v in SUPERSESSION.items()},
           'draft_literals': lits, 'unknown_literals': unknown, 'numbers': out, 'z3': z, 'checks': checks,
           'fails': fails, 'verdict': verdict,
           'reopen_triggers': ['port s > 51,092 ps', 'x86 U > 145,706 ps', 'H3 binding delta > G_MIX',
                               'T-047 ARM64/RISC-V grind gain > G_MIX'],
           'sources_sha256': {p.name: sha(p) for p in (R681, R671, R67, R6510, R656, C1)},
           'scope': 'static; timing evidence is the R6.8.1 receipt (T2059), not rerun here',
           'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(rep, indent=1))
    log('literals %s | z3 %s' % (lits, z))
    if fails:
        print('FAIL: 0304-R6.9 | %s | failed %s' % (verdict, fails))
        sys.exit(1)
    print('PASS: 0304-R6.9 | %s | rule 1602+ceil(116718/3459)=%d | room@1636 %.5f%% >= 1.5*G_MIX %.5f%% > room@1635 %.5f%% | z3 %s' % (
        verdict, rule, out['room_1636_pct'], out['head_pct'], out['room_1635_pct'], z))


if __name__ == '__main__':
    main()
