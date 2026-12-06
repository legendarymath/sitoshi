#!/usr/bin/env python3
'''SIT-BIP-0413 R8.12.2: chain-defined band use and wrap-around hand-out (adopts Red-Team R8.12.1e).

Closes Red-Team 0413-R8121-F3 (Turn 1475). R8.12.1c hands out the 1,024 quarantined band
addresses once each. It does not say what happens after the last one. If 'unused' means
'not yet handed out', an attacker can request 1,024 invoices, pay none (0 sat on chain), and
leave the restored wallet unable to open epoch H+1.

Normative rule text (wallet policy, 0 consensus bytes). This replaces R8.12.1c. R8.12.1a,
R8.12.1b and R8.12.1d are unchanged.

R8.12.2a A band epoch b in (L, H] is USED if and only if a funding output for b appears in
         confirmed history or in the wallet's mempool view. Handing out an address does
         not use it.
R8.12.2b Invoice hand-out walks H, H-1, ..., L+1, then wraps back to H, skipping used
         epochs. If every band epoch is used, hand-out returns H.
R8.12.2c Until issuance resumes, the wallet's own sweep or change output always pays H,
         so carrying the receipt on it always opens the full CAP window.
R8.12.2d The hand-out position is a local cache. It is never written to the backup, and
         after any loss it restarts at H. Correctness depends only on R8.12.2a, which a
         restore can rebuild from the chain.
R8.12.2e Key safety: band outputs spend only through the stateless escape leaf, so showing
         one band address to two payers never reuses a one-time key. The cost is privacy,
         and repeats occur only after GAP unfunded hand-outs in one wallet session.

The R8 v0.8 freeze still stands. This is a text-only erratum that Red-Team proposed and
verified.
'''
import importlib.util
import json
import random
import statistics
import sys
import time
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
F3_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0413_r8121_f3_band_invoice_exhaustion_audit.py'
START = time.time()
RESET_P = 0.05
K_PANEL = (0, 512, 1024, 4096)
EXHAUST = (1024, 4096)


def log(m):
    print('[r8.12.2 %6.2fs] %s' % (time.time() - START, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import Red-Team R8121-F3 audit (unmodified)')
F3 = load(F3_PATH, 'rt_r8121f3_for_r8122')
CAP, GAP = F3.CAP, F3.GAP
REC = F3.REC
ORIG_BAND = F3.Band


class ResetBand(ORIG_BAND):
    '''R8.12.2d stress: the local hand-out position is wiped with probability RESET_P
    before each invoice, so hand-out restarts at H.'''
    total_resets = 0

    def __init__(self, policy, L, H):
        super().__init__(policy, L, H)
        self._rng = random.Random((L + 7) * 1000003 + H)

    def invoice(self, signer):
        if self._rng.random() < RESET_P:
            self.i = 0
            ResetBand.total_resets += 1
        return super().invoice(signer)


Z3_EXPECTED = {
    'own_change_at_H_window_below_cap': 'unsat',
    'reset_handout_out_of_band': 'unsat',
}


def z3_checks():
    out = {}
    L, H, b, w, i, r = z3.Ints('L H b w i r')
    base = [L >= -1, H == L + GAP]
    s = z3.Solver()
    s.add(*base)
    s.add(b == H, w == b + CAP - H, w < CAP)
    out['own_change_at_H_window_below_cap'] = str(s.check())
    # A reset sets the position to 0, so any later position r >= 0 still maps into (L, H].
    s = z3.Solver()
    s.add(*base)
    s.add(r >= 0, i == r, b == H - (i % GAP), z3.Or(b <= L, b > H))
    out['reset_handout_out_of_band'] = str(s.check())
    return out


def panel(tag):
    cells = {}
    for k in K_PANEL:
        agg = dict(histories=F3.N_HIST, reached=0, fresh=0, reuse=0, stranded=0, wraps=0,
                   band=0, fallback=0, req=0)
        fw = []
        for n in range(F3.N_HIST):
            h = F3.history(F3.SEED + n, REC, k)
            for f in ('fresh', 'reuse', 'stranded', 'wraps', 'band', 'fallback', 'req'):
                agg[f] += h[f]
            if h['first'] is not None:
                agg['reached'] += 1
                fw.append(h['first_window'])
        agg['median_first_window_epochs'] = statistics.median(fw) if fw else None
        cells['K=%d' % k] = agg
    log('  %s done' % tag)
    return cells


def main():
    log('z3 (R8.12.2 + reproduced Red-Team F3 lemmas)')
    z = z3_checks()
    f3z = F3.z3_checks()
    log('recycle panel (Red-Team generator, persistent hand-out position)')
    base = panel('recycle')
    log('recycle panel with hand-out position resets (R8.12.2d)')
    F3.Band = ResetBand
    try:
        reset = panel('recycle_reset')
    finally:
        F3.Band = ORIG_BAND
    N = F3.N_HIST
    checks = {
        'z3_match': z == Z3_EXPECTED,
        'f3_z3_reproduced': f3z == F3.Z3_EXPECTED,
        'extra_vB_1807p5': float(F3.EXTRA_VB) == 1807.5,
        'recycle_k0_reaches_ge_0p9': base['K=0']['reached'] >= 0.9 * N,
        'recycle_exhausted_reaches_ge_0p9': all(base['K=%d' % k]['reached'] >= 0.9 * N for k in EXHAUST),
        'recycle_no_fallback': all(base['K=%d' % k]['fallback'] == 0 for k in K_PANEL),
        'recycle_zero_reuse_strand': all(base['K=%d' % k]['reuse'] == 0 and base['K=%d' % k]['stranded'] == 0
                                         for k in K_PANEL),
        'reset_exercised': ResetBand.total_resets > 0,
        'reset_exhausted_reaches_ge_0p9': all(reset['K=%d' % k]['reached'] >= 0.9 * N for k in EXHAUST),
        'reset_zero_reuse_strand': all(reset['K=%d' % k]['reuse'] == 0 and reset['K=%d' % k]['stranded'] == 0
                                       for k in K_PANEL),
        'no_attack_no_wraps': base['K=0']['wraps'] == 0,
    }
    ok = all(checks.values())
    out = {
        'spec': 'SIT-BIP-0413 R8.12.2: chain-defined band use + wrap-around hand-out; adopts Red-Team R8.12.1e; closes 0413-R8121-F3',
        'status': 'PASS' if ok else 'FAIL',
        'checks': checks,
        'z3': z, 'z3_expected': Z3_EXPECTED, 'rt_f3_z3': f3z,
        'recycle': base,
        'recycle_with_resets': reset,
        'reset_events': ResetBand.total_resets,
        'rule': {'a': 'band epoch used iff funded in confirmed history or mempool view',
                 'b': 'hand-out H..L+1 then wrap to H, skipping used; all used -> H',
                 'c': 'own sweep/change pays H before resumption (full CAP window)',
                 'd': 'hand-out position is a local cache, never backed up, restarts at H',
                 'e': 'band outputs escape-only: repeated hand-out reuses no one-time key',
                 'consensus_bytes': 0, 'extra_outputs': 0},
        'scope': 'Reuses the Red-Team F3 generator, R8.11 Signer811/horizon and the R811-F1 Ledger unmodified. '
                 'The reset variant wipes the local hand-out position before each invoice with p=0.05. No rollback attacker '
                 '(covered by F1/F2). Privacy cost of repeated addresses is counted as wraps, not priced. Reorgs '
                 'deeper than finality are out of scope.',
        'runtime_s': round(time.time() - START, 3),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    log('done')
    if not ok:
        print('FAIL: ' + json.dumps(checks))
        sys.exit(1)
    print('PASS: R8.12.2 closes R8121-F3. Fresh issuance reached K=1024 %d/%d, K=4096 %d/%d (resets: %d/%d, %d/%d; '
          '%d reset events). Reuse/strand 0 in all cells; fallback 0; wraps at K=0: %d. Z3 %s.' % (
              base['K=1024']['reached'], N, base['K=4096']['reached'], N,
              reset['K=1024']['reached'], N, reset['K=4096']['reached'], N, ResetBand.total_resets,
              base['K=0']['wraps'], z))


if __name__ == '__main__':
    main()
