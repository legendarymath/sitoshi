#!/usr/bin/env python3
'''Red-Team 0413-R8121-F3: 1,024 unpaid invoices exhaust the R8.12.1 band and block a
restored wallet from ever opening a fresh one-time key.

R8.12.1c: until a receipt finalizes, every receive address and change output uses an
unused quarantined epoch of (L, H], handed out H, H-1, ..., L+1. The band holds exactly
GAP = 1024 addresses. The rule does not say what happens once all 1024 are handed out.
A wallet that reads 'unused' as 'not yet handed out' then falls back to R8.7 stateless
receiving, whose receipts never move F_fin.
 F3a  Invoice exhaustion. An attacker requests 1024 invoices (0 sat on chain) and pays
      none. Every later invoice and change output lands on the R8.7 fallback, F_fin stays
      <= L, and H+1 needs F_fin >= L+1, so issuance never resumes. Every later receipt
      is escape-only: (7963-733)/4 = 1807.5 extra vB per spend versus a one-time key.
 F3b  Partial burst. k < 1024 unpaid invoices push the first honest band receipt down to
      H-k, which opens only 1024-k fresh epochs (throughput only, not safety).
 F3c  The literal reading cannot survive a restore: hand-out state is local and is lost
      on the next restore, so 'unused' must be defined from chain history.

Proposed R8.12.1e (wallet policy, 0 consensus bytes, text-only erratum):
 (a) A band epoch is unused iff no funding output for it appears in confirmed history or
     in the wallet's mempool view. Handing out an address does not use it.
 (b) Invoice hand-out walks H, H-1, ..., L+1, then wraps to H, skipping funded epochs.
 (c) Before issuance resumes, the wallet's own sweep or change output always pays epoch H.
Band outputs spend only through the stateless escape leaf, so showing one band address to
two payers never reuses a one-time key. The cost is privacy, and only after 1024 unpaid
invoices.

This audit imports R8.12.1 unmodified (which loads Red-Team F2, F1 and R8.11 unmodified),
reproduces their Z3 lemmas, and runs an independent post-restore generator with an
invoice-burst attacker.
'''
import importlib.util
import json
import random
import statistics
import sys
import time
from fractions import Fraction
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
R8121_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0413_r8_12_1_band_receipt_freeze.py'
START = time.time()
SEED = 41308121
N_HIST = 300
T2 = 400
REQ_P = 0.35
PAY_P = 0.55
SPEND_P = 0.05
HONEST_V = 50000
K_PANEL = (0, 512, 1024, 4096)
LIT, REC, ABL = 'r8121_literal', 'r8121e_recycle', 'abl_recycle_past_H'
POLICIES = (LIT, REC, ABL)
FEES = (1, 10, 50)


def log(m):
    print('[rt-r8121f3 %6.2fs] %s' % (time.time() - START, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import R8.12.1 (unmodified)')
P = load(R8121_PATH, 'r8121_for_rt_r8121f3')
F2 = P.F2
F1 = P.F1
R = F1.R
CAP, GAP, DUST, DF = F1.CAP, F1.GAP, F1.DUST, F1.DF
ESC_WU, OTS_WU = R.ESCAPE_SPEND_WU, R.OTS_SPEND_WU
EXTRA_VB = Fraction(ESC_WU - OTS_WU, 4)


class Band:
    '''Band hand-out under the three policies.'''

    def __init__(self, policy, L, H):
        self.policy = policy
        self.L = L
        self.H = H
        self.order = list(range(H, L, -1))
        self.i = 0
        self.funded = set()
        self.beyond = set()
        self.wraps = 0

    def invoice(self, signer):
        if self.policy == REC:
            for _ in range(GAP):
                b = self.order[self.i % GAP]
                self.i += 1
                if self.i % GAP == 0:
                    self.wraps += 1
                if b not in self.funded:
                    return b
            return self.H
        if self.i < GAP:
            b = self.order[self.i]
            self.i += 1
            return b
        if self.policy == ABL:
            b = self.H + 1 + len(self.beyond)
            self.beyond.add(b)
            if signer.nxt <= b:
                signer.nxt = b + 1
            return b
        return None

    def own(self, signer):
        if self.policy == REC:
            return self.H
        return self.invoice(signer)


Z3_EXPECTED = {
    'literal_exhausted_resume_opens': 'unsat',
    'recycle_handout_out_of_band': 'unsat',
    'partial_burst_window_exceeds_cap_minus_k': 'unsat',
    'partial_burst_window_equals_cap_minus_k': 'sat',
    'recycle_wrap_full_window': 'sat',
    'recycle_receipt_second_restore_miss': 'unsat',
    'past_H_receipt_second_restore_miss': 'sat',
}


def z3_checks():
    out = {}
    L, H, F, e, i, b, k, w, j, H2 = z3.Ints('L H F e i b k w j H2')
    base = [L >= -1, H == L + GAP]
    s = z3.Solver()
    s.add(*base)
    s.add(F >= -1, F <= L, e == H + 1, e - F <= CAP)
    out['literal_exhausted_resume_opens'] = str(s.check())
    s = z3.Solver()
    s.add(*base)
    s.add(i >= 0, b == H - (i % GAP), z3.Or(b <= L, b > H))
    out['recycle_handout_out_of_band'] = str(s.check())
    s = z3.Solver()
    s.add(*base)
    s.add(k >= 0, k < GAP, b == H - k, w == b + CAP - H, w > CAP - k)
    out['partial_burst_window_exceeds_cap_minus_k'] = str(s.check())
    s = z3.Solver()
    s.add(*base)
    s.add(k == 512, b == H - k, w == b + CAP - H, w == CAP - k)
    out['partial_burst_window_equals_cap_minus_k'] = str(s.check())
    s = z3.Solver()
    s.add(*base)
    s.add(i == GAP, b == H - (i % GAP), w == b + CAP - H, w == CAP)
    out['recycle_wrap_full_window'] = str(s.check())
    s = z3.Solver()
    s.add(*base)
    s.add(i >= 0, b == H - (i % GAP), e > H, e <= b + CAP, H2 == b + GAP, e > H2)
    out['recycle_receipt_second_restore_miss'] = str(s.check())
    s = z3.Solver()
    s.add(*base)
    s.add(j >= 0, b == H + 1 + j, e > H, e <= b + CAP, H2 == H, e > H2)
    out['past_H_receipt_second_restore_miss'] = str(s.check())
    return out


def phase1(rng):
    n = rng.randint(0, 40)
    funded = set()
    e = rng.randint(0, 30)
    for _ in range(n):
        funded.add(e)
        e += rng.randint(1, 60)
    return funded


def history(seed, policy, K):
    rng = random.Random(seed)
    funded1 = phase1(rng)
    L = max(funded1) if funded1 else -1
    H = R.horizon(funded1, GAP)
    assert H == L + GAP
    zero = (not funded1) or rng.random() < 0.5
    s = F1.restored_signer(H, L)
    band = Band(policy, L, H)
    led = F1.Ledger()
    st = dict(req=0, fresh=0, band=0, fallback=0, paid_escape=0, paid_fresh=0, first=None,
              first_window=None, sweep_fallback=0)
    for _ in range(K):
        band.invoice(s)
    sweep_t = None if zero else rng.randint(1, 30)
    unsigned = set()
    sigs = set()

    def arrive(t):
        for rid in led.arr.get(t, ()):
            x = led.recs[rid][0]
            if L < x <= H:
                band.funded.add(x)
            elif x > H and x not in band.beyond and x not in sigs:
                unsigned.add(x)

    for t in range(T2):
        arrive(t)
        for rid in led.fin.get(t, ()):
            s.finalize(led.recs[rid][0], led.recs[rid][1])
        for x in sorted(unsigned):
            if rng.random() < SPEND_P:
                sigs.add(x)
                unsigned.discard(x)
        if sweep_t == t:
            b = band.own(s)
            if b is None:
                st['sweep_fallback'] += 1
            else:
                led.add(b, HONEST_V, t + 1)
        if rng.random() < REQ_P:
            st['req'] += 1
            paid = rng.random() < PAY_P
            delay = rng.randint(1, 10)
            x = s.open()
            if x is not None:
                st['fresh'] += 1
                if st['first'] is None:
                    st['first'] = t
                    st['first_window'] = s.Ffin + CAP - H
                if paid:
                    st['paid_fresh'] += 1
                    led.add(x, HONEST_V, t + delay)
            else:
                b = band.invoice(s)
                if b is None:
                    st['fallback'] += 1
                else:
                    st['band'] += 1
                if paid:
                    st['paid_escape'] += 1
                    if b is not None:
                        led.add(b, HONEST_V, t + delay)
    TE = T2 + 10 + DF + 1
    for t in range(T2, TE):
        arrive(t)
    funded2 = set(funded1) | led.funded_at(TE)
    H2 = R.horizon(funded2, GAP)
    st.update(zero=zero, wraps=band.wraps,
              reuse=sum(1 for x in sigs if x > H2),
              stranded=sum(1 for x in funded2 if x > H2))
    return st


def ckey(p, k):
    return '%s|K=%d' % (p, k)


def monte_carlo():
    cells = {}
    for pol in POLICIES:
        for k in K_PANEL:
            agg = dict(histories=N_HIST, zero_hist=0, reached=0, req=0, fresh=0, band=0, fallback=0,
                       paid_escape=0, paid_fresh=0, sweep_fallback=0, reuse=0, stranded=0)
            fw = []
            fs = []
            for i in range(N_HIST):
                h = history(SEED + i, pol, k)
                for f in ('req', 'fresh', 'band', 'fallback', 'paid_escape', 'paid_fresh', 'sweep_fallback',
                          'reuse', 'stranded'):
                    agg[f] += h[f]
                agg['zero_hist'] += 1 if h['zero'] else 0
                if h['first'] is not None:
                    agg['reached'] += 1
                    fw.append(h['first_window'])
                    fs.append(h['first'])
            agg['median_first_window_epochs'] = statistics.median(fw) if fw else None
            agg['median_first_fresh_step'] = statistics.median(fs) if fs else None
            agg['escape_only_fraction'] = round((agg['band'] + agg['fallback']) / float(agg['req']), 4) if agg['req'] else 0.0
            agg['mean_paid_escape_per_history'] = round(agg['paid_escape'] / float(N_HIST), 3)
            cells[ckey(pol, k)] = agg
        log('  %s done' % pol)
    return cells


def main():
    log('z3 (F3 + reproduced F1/F2/R8.12.1 lemmas)')
    z = z3_checks()
    pz = P.z3_checks()
    f2z = F2.z3_checks()
    f1z = F1.z3_lemmas()
    log('monte carlo')
    mc = monte_carlo()

    def c(p, k):
        return mc[ckey(p, k)]

    EX = (1024, 4096)
    econ = dict(escape_spend_WU=ESC_WU, ots_spend_WU=OTS_WU, extra_vB_per_escape_receipt=float(EXTRA_VB),
                extra_sat=dict((str(f), float(EXTRA_VB * f)) for f in FEES),
                attack_onchain_sat=0, attack_invoices=GAP)
    lit_mean = statistics.mean(c(LIT, k)['mean_paid_escape_per_history'] for k in EX)
    checks = {
        'z3_match': z == Z3_EXPECTED,
        'r8121_z3_reproduced': pz == P.Z3_EXPECTED,
        'f2_z3_reproduced': f2z == F2.Z3_EXPECTED,
        'f1_z3_reproduced': f1z == F1.Z3_EXPECTED,
        'econ_extra_1807p5_vB': EXTRA_VB == Fraction(3615, 2),
        'literal_k0_reaches_ge_0p9': c(LIT, 0)['reached'] >= 0.9 * N_HIST,
        'literal_exhausted_never_fresh': all(c(LIT, k)['reached'] == 0 and c(LIT, k)['fresh'] == 0 for k in EX),
        'literal_exhausted_all_fallback': all(c(LIT, k)['band'] == 0 and c(LIT, k)['escape_only_fraction'] == 1.0
                                              for k in EX),
        'recycle_k0_reaches_ge_0p9': c(REC, 0)['reached'] >= 0.9 * N_HIST,
        'recycle_exhausted_reaches_ge_0p9': all(c(REC, k)['reached'] >= 0.9 * N_HIST for k in EX),
        'safe_zero_reuse_strand': all(c(p, k)['reuse'] == 0 and c(p, k)['stranded'] == 0
                                      for p in (LIT, REC) for k in K_PANEL),
        'ablation_past_H_breaks': sum(c(ABL, k)['reuse'] + c(ABL, k)['stranded'] for k in EX) > 0,
    }
    ok = all(checks.values())
    verdict = ('VETO stays on SIT-BIP-0413 v0.8 freeze, one 0-byte blocker. R811-F1 and R8111-F2 are closed by '
               'R8.12.1 (lemmas reproduced). New 0413-R8121-F3: %d unpaid invoices (0 sat) exhaust the band; literal '
               'R8.12.1 reaches fresh issuance in %d/%d and %d/%d histories (K=1024/4096) versus %d/%d with no '
               'attack; escape-only fraction %.4f; mean %.2f paid escape-only receipts per history in %d steps, '
               '+%.1f vB each (%.0f sat at 10 sat/vB). R8.12.1e recycle reaches %d/%d and %d/%d. Reuse/strand 0 for '
               'literal and R8.12.1e in all cells; ablation wrapping past H reuse+strand %d. Partial burst K=512: '
               'median first window literal %s, R8.12.1e %s epochs.') % (
        GAP, c(LIT, 1024)['reached'], N_HIST, c(LIT, 4096)['reached'], N_HIST, c(LIT, 0)['reached'], N_HIST,
        c(LIT, 1024)['escape_only_fraction'], lit_mean, T2, float(EXTRA_VB), float(EXTRA_VB * 10),
        c(REC, 1024)['reached'], N_HIST, c(REC, 4096)['reached'], N_HIST,
        sum(c(ABL, k)['reuse'] + c(ABL, k)['stranded'] for k in EX),
        c(LIT, 512)['median_first_window_epochs'], c(REC, 512)['median_first_window_epochs'])
    out = {
        'finding': '0413-R8121-F3 band invoice exhaustion under R8.12.1c',
        'status': 'PASS' if ok else 'FAIL',
        'checks': checks,
        'z3': z, 'z3_expected': Z3_EXPECTED,
        'r8121_z3': pz, 'rt_f2_z3': f2z, 'rt_f1_z3': f1z,
        'economics': econ,
        'monte_carlo': mc,
        'r8121e': {'a': 'band epoch is unused iff no funding output in confirmed history or mempool view',
                   'b': 'invoice hand-out H, H-1, ..., L+1 then wrap to H, skipping funded epochs',
                   'c': 'own sweep/change before resumption always pays epoch H',
                   'consensus_bytes': 0, 'extra_outputs': 0,
                   'key_safety': 'band outputs are escape-only; repeated hand-out reuses no one-time key'},
        'scope': 'Abstract signer model reusing R8.11 Signer811/horizon and the R811-F1 Ledger unmodified; '
                 'independent generator (not the F2 generator R8.12.1 reused); attacker burst of K unpaid invoices '
                 'at restore; DF=12 steps; no rollback attacker in this panel (covered by F1/F2); funded wallets '
                 'sweep once at t in [1,30]. Reorgs deeper than finality out of scope.',
        'verdict': verdict,
        'runtime_s': round(time.time() - START, 3),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    log('done')
    if not ok:
        print('FAIL: ' + json.dumps(checks))
        sys.exit(1)
    print('PASS: ' + verdict)


if __name__ == '__main__':
    main()
