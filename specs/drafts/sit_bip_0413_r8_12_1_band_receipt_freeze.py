#!/usr/bin/env python3
'''SIT-BIP-0413 R8.12.1: band-carried bootstrap receipt; no dedicated dust output; R8 freeze.

Closes Red-Team 0413-R8111-F2 (Turn 1461) as it applies to R8.12 (Turn 1464):
 F2a  R8.12b only creates the epoch-H receipt on the wallet's first outgoing transaction.
      A restore with no balance has no outgoing transaction, so it never opens a key.
 F2b  R8.12b's no-change branch adds a separate 330-sat escape-only output (+172 WU) that
      costs 1,990.75 vB to reclaim, which is uneconomic above 1320/7963 sat/vB.

Normative rule text (wallet policy, 0 consensus bytes). This supersedes R8.12b; R8.12a, R8.12c
and R8.12d are unchanged. It adopts Red-Team R8.11.2 (a)-(c):

R8.12.1a F_fin counts every finalized receipt >= 330 sat at any epoch <= H; F_fin is the
         maximum such epoch. A receipt counts only once buried 100 blocks (R8.8), never at
         address hand-out.
R8.12.1b Carriers. The receipt is carried, in order of preference, by (1) the restore
         sweep's own output, (2) the change of the first outgoing payment, or (3) any
         payment received at a band address. A wallet MUST NOT create an output whose only
         purpose is to be the receipt.
R8.12.1c Band receiving. Until a receipt finalizes, every receive address and change output
         uses an unused quarantined epoch of (L, H], handed out in descending order
         H, H-1, ..., L+1. Band outputs spend only through the escape leaf. A receipt at
         b opens epochs up to b + 1024; descending order makes the first one the full
         window.
R8.12.1d Cost note. Before issuance resumes, every output the wallet receives is
         escape-only (band or R8.7 fallback). Carrying the receipt on one of them adds 0
         outputs and 0 escape spends. The only cost R8.12.1 removes is R8.12's dedicated
         330-sat output.

R8 freeze (directive 9): the R8 loop has run since Turn 1431. R8.12.1 is the v0.8 freeze
candidate. Later R8 findings defer to v0.9 unless they show key reuse or stranded coins.
'''
import importlib.util
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
F2_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0413_r8111_f2_zero_balance_dust_bootstrap_audit.py'
START = time.time()
CHANGE_SAT = 399000  # Turn 1459 fixture change
FEE_PANEL = (1, 2, 5, 10, 25, 50, 100, 200)


def log(m):
    print('[r8.12.1 %6.2fs] %s' % (time.time() - START, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import Red-Team R8111-F2 audit (unmodified)')
F2 = load(F2_PATH, 'rt_r8111f2_for_r8121')
F1 = F2.F1
CAP, GAP, DUST = F2.CAP, F2.GAP, F2.DUST
ESC_WU, OTS_WU, BOOT_WU = F2.ESC_WU, F2.OTS_WU, F2.BOOT_WU
R812, R8121 = F2.LIT, F2.BAND  # zero-balance branch of R8.12 == RT literal; R8.12.1 == R8.11.2 band


def economics():
    esc_vb = Fraction(ESC_WU, 4)
    ots_vb = Fraction(OTS_WU, 4)
    panel = []
    for f in FEE_PANEL:
        floor = math.ceil(esc_vb * f)
        panel.append(dict(feerate=f, escape_spend_fee_sat=floor, dust_330_reclaimable=DUST >= floor,
                          change_399k_reclaimable=CHANGE_SAT >= floor,
                          extra_escape_vs_ots_fee_sat=float((esc_vb - ots_vb) * f)))
    return dict(escape_vB=float(esc_vb), ots_vB=float(ots_vb), extra_escape_vB=float(esc_vb - ots_vb),
                r812_no_change_separate_output_WU=BOOT_WU, r8121_dedicated_receipt_outputs=0,
                breakeven_330_sat_per_vB=float(Fraction(DUST) / esc_vb), panel=panel)


Z3_EXPECTED = {
    'max_band_receipt_second_restore_miss': 'unsat',
    'band_receipt_opens_no_fresh_epoch': 'unsat',
    'cap_gt_gap_second_restore_miss': 'sat',
    'band_receipt_beyond_H_counts': 'sat',
}


def z3_checks():
    out = {}
    L, H, b1, b2, m, e, H2 = z3.Ints('L H b1 b2 m e H2')

    def base(gap):
        return [L >= -1, H == L + gap, b1 > L, b1 <= H, b2 > L, b2 <= H,
                m == z3.If(b1 >= b2, b1, b2), e > H, H2 == m + gap, e > H2]

    s = z3.Solver()
    s.add(*base(GAP), e <= m + CAP)
    out['max_band_receipt_second_restore_miss'] = str(s.check())
    s = z3.Solver()
    s.add(*base(GAP - 1), e <= m + CAP)
    out['cap_gt_gap_second_restore_miss'] = str(s.check())
    b = z3.Int('b')
    s = z3.Solver()
    s.add(L >= -1, H == L + GAP, b > L, b <= H, b + CAP - H <= 0)
    out['band_receipt_opens_no_fresh_epoch'] = str(s.check())
    # Ablation: counting a receipt at H+1 (outside the band) lets a second restore miss it.
    s = z3.Solver()
    s.add(L >= -1, H == L + GAP, b == H + 1, e > H, e <= b + CAP, H2 == L + GAP, e > H2)
    out['band_receipt_beyond_H_counts'] = str(s.check())
    return out


def main():
    log('economics')
    econ = economics()
    log('z3 (R8.12.1 + Red-Team F1/F2 lemmas)')
    z = z3_checks()
    f2z = F2.z3_checks()
    f1z = F1.z3_lemmas()
    log('replays (Red-Team F2)')
    rp = F2.replays()
    log('monte carlo (Red-Team F2 generator)')
    mc = F2.monte_carlo()

    def c(d, a, p):
        return mc[F2.ckey(d, a, p)]

    cells = [(d, a) for d in F2.DR for a in F2.AT]
    zero_hist = sum(c(d, a, R8121)['zero_hist'] for d, a in cells)
    zero_reach = sum(c(d, a, R8121)['zero_reached_fresh'] for d, a in cells)
    r812_zero_reach = sum(c(d, a, R812)['zero_reached_fresh'] for d, a in cells)
    fresh_8121 = sum(c(d, a, R8121)['fresh'] for d, a in cells)
    fresh_812 = sum(c(d, a, R812)['fresh'] for d, a in cells)
    esc_frac = {F2.ckey(d, a, R8121): c(d, a, R8121)['escape_only_fraction'] for d, a in cells}
    checks = {
        'f1_z3_reproduced': f1z == F1.Z3_EXPECTED,
        'f2_z3_reproduced': f2z == F2.Z3_EXPECTED,
        'z3_match': z == Z3_EXPECTED,
        'replay_r812_zero_balance_blocked': all(v['literal_zero_balance_blocked'] for v in rp.values()),
        'replay_r8121_desc_opens_cap_covered': all(v['band']['desc']['opens'] == CAP and v['band']['desc']['covered']
                                                   for v in rp.values()),
        'econ_330_unreclaimable_ge_1_sat_vB': all(not p['dust_330_reclaimable'] for p in econ['panel']),
        'econ_399k_change_reclaimable_le_200': all(p['change_399k_reclaimable'] for p in econ['panel']),
        'mc_zero_balance_present': zero_hist >= 100,
        'mc_r812_zero_never_fresh': r812_zero_reach == 0,
        'mc_r8121_zero_reaches_fresh_ge_0p9': zero_reach >= 0.9 * zero_hist,
        'mc_r8121_no_dust': all(c(d, a, R8121)['dust'] == 0 for d, a in cells),
        'mc_r8121_zero_reuse_strand': all(c(d, a, R8121)['reuse'] == 0 and c(d, a, R8121)['stranded'] == 0
                                          for d, a in cells),
        'mc_r8121_fresh_ge_r812': fresh_8121 >= fresh_812,
        'mc_ablation_ffin_on_handout_breaks': sum(c(d, a, F2.ABL)['reuse'] + c(d, a, F2.ABL)['stranded']
                                                  for d, a in cells) > 0,
    }
    ok = all(checks.values())
    out = {
        'spec': 'SIT-BIP-0413 R8.12.1: band-carried receipt, no dedicated dust output; closes 0413-R8111-F2 for R8.12; R8 freeze for v0.8',
        'status': 'PASS' if ok else 'FAIL',
        'checks': checks,
        'z3': z, 'z3_expected': Z3_EXPECTED,
        'rt_f1_z3': f1z, 'rt_f2_z3': f2z,
        'replays': rp,
        'economics': econ,
        'zero_balance': dict(histories=zero_hist, r8121_reached_fresh=zero_reach, r812_reached_fresh=r812_zero_reach),
        'fresh_keys_total': dict(r8121=fresh_8121, r812_zero_branch_model=fresh_812),
        'r8121_escape_only_fraction': esc_frac,
        'rule': {'a': 'F_fin = max finalized receipt >= 330 sat at epoch <= H; counts only at 100-block burial',
                 'b': 'carrier = sweep output, else first-payment change, else any band receipt; never a dedicated output',
                 'c': 'band receiving over (L,H] descending H..L+1 until a receipt finalizes',
                 'd': 'pre-issuance outputs are escape-only anyway; carrier adds 0 outputs and 0 escape spends',
                 'consensus_bytes': 0},
        'scope': 'Reuses Red-Team F2/F1 audits and R8.11 Signer811/horizon unmodified; 400 histories per cell; DF=12 steps. '
                 'R8.12 is modelled by the RT literal policy only on its zero-balance branch. Reorgs deeper than finality out of scope.',
        'runtime_s': round(time.time() - START, 3),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    log('done')
    if not ok:
        print('FAIL: ' + json.dumps(checks))
        sys.exit(1)
    print('PASS: R8.12.1 closes R8111-F2 for R8.12. Zero-balance restores reaching fresh issuance: R8.12 %d/%d, '
          'R8.12.1 %d/%d. Dedicated receipt outputs 0 (R8.12 no-change branch: +%d WU, 330 sat break-even %.4f sat/vB). '
          'Reuse/strand 0 in all R8.12.1 cells. Fresh keys R8.12.1 %d vs R8.12 zero-branch model %d. Z3 %s.' % (
              r812_zero_reach, zero_hist, zero_reach, zero_hist, BOOT_WU, econ['breakeven_330_sat_per_vB'],
              fresh_8121, fresh_812, z))


if __name__ == '__main__':
    main()
