#!/usr/bin/env python3
'''SIT-BIP-0102 R5.7-g4 (v0.5 display): log a lower-bound vsize for every released copy, then freeze.

Red-Team Turn 600 showed that R5.7-g3 can quote a replacement fee below what Bitcoin Core 28 needs. The
release log held the 805-vB R5.7-h2 quote for a co-signed copy whose real size was 801 vB, so the display
read 321,205 sat while Core first admitted 322,001 sat. This file writes R5.7-g4 as rule text and gates it:

  G1  Turn 577 sizes pin W_est: exactly one weight reproduces 801/802/804/805 vB for the four signing pairs.
  G2  Turn 589/600 boundary: quote-logged N = 321,205, g4 N = 322,001, Core need = 322,001.
  G3  Every device view (device = 3-input or 10-input signer, 4 prior x 4 replacement signing pairs):
      v_lo <= real prior vsize <= quote, and V_lo <= real replacement vsize <= quote V.
  G4  Z3 over every prior fee F and descendant fee D up to 21e6 BTC, three (incremental, floor) policies:
      g4 and fully verified readback never quote below Core; the quote-logged mutant and a mutant that
      drops unverified co-signer inputs from V both do somewhere.
  G5  30,000 seeded multi-copy histories against a truncating Core admission model: g4 never below Core.
  G6  Cost: largest overquote of g4 against Core at prior feerates of 1..1,000 sat/vB.
Scope: arithmetic and Z3 only. Core 28 evidence is Red-Team Turn 600 and Benchmarker Turn 620. R5.4 stays
the adopted v0.4 rule and has no display line.
'''
import contextlib
import hashlib
import importlib.util
import io
import json
import random
import sys
import warnings
from pathlib import Path

from z3 import If, Int, Solver

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SELF = Path(__file__).resolve()
R57_PATH = HERE / 'sit_bip_0102_r57_release_log_screen.py'
RT600_PATH = ROOT / 'implementation' / 'redteam' / 'sweep_0102_r57_logged_vsize_audit.py'
VERIFY = 'python3 specs/drafts/sit_bip_0102_r57_g4_display_freeze.py'
SATS_MAX = 2_100_000_000_000_000
U3 = frozenset(range(3))
ALICE_N, BOB_N = 3, 10
T577_SIZES = {('DEFAULT', 'DEFAULT'): 801, ('DEFAULT', 'ALL'): 804, ('ALL', 'DEFAULT'): 802, ('ALL', 'ALL'): 805}
PAIRS = sorted(T577_SIZES)
POLICIES = ((1000, 1000), (1500, 1000), (1000, 5000))
GRID_SEED = 0x64000631
GRID_CASES = 30000

RULE_TEXT = {
    'R5.7-g4': ('Amends R5.7-g2 and R5.7-g3 (display only). Each release-log entry records v_lo = '
                'ceil((W_est + d)/4) in place of the R5.7-h2 quote. W_est is the weight of the transaction with '
                '64-byte Schnorr signatures. d counts only Schnorr signatures the device produced with a hash type '
                'other than DEFAULT, plus co-signer signatures it has verified against the BIP-341 digest for a '
                'non-DEFAULT hash type. An unverified co-signer input adds 0 to v_lo and 1 to V. The R5.7-g3 '
                'feerate term for each entry is ceil((floor(1000*fee/v_lo) + 1)*V/1000).'),
    'R5.7-g4-readback': ('The device may later raise d for an entry only by verifying further co-signer signatures '
                         'in the final transaction, after checking that its txid equals the R5.3 committed txid. '
                         'A witness size the device has not verified signature by signature is never logged.'),
    'R5.7-g4-migration': ('A log entry written without the g4 size tag is treated as a missing log: the screen '
                          'shows the R5.7-g2 missing-log line (earlier copies unknown, no count).'),
    'unchanged': ('R5.7-h2 V, W, the relay floor, the R5.1 seal, the outside-output flag, R5.7-f, R5.7-i, '
                  'consensus, the R5 witness layout, and R5.4 (adopted v0.4).'),
}


def fail(msg):
    print('FAIL SIT-BIP-0102 R5.7-g4 freeze: ' + str(msg)[:4000])
    sys.exit(1)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


def cdiv(a, b):
    return -(-a // b)


def step(r, v):
    return cdiv(r * v, 1000)


def g3(V, fee, vs):
    return cdiv((fee * 1000 // vs + 1) * V, 1000)


def core_need(Vr, r, m, held):
    '''Smallest fee Core 28 admits for a replacement of vsize Vr against held (fee, vsize, descendant fees).'''
    n = cdiv(m * Vr, 1000)
    if not held:
        return n
    tot = sum(f + d for f, _, d in held)
    return max(n, tot + step(r, Vr), max(g3(Vr, f, v) for f, v, _ in held))


def device_need(draft, Vq, r, m, entries):
    '''R5.7-g2 N plus the R5.7-g3 feerate term, from log entries (outpoints, fee, logged vsize, child fees).'''
    base = draft.need_bound(Vq, r, m, entries)
    if not entries:
        return base
    return max(base, max(g3(Vq, fee, vs) for _, fee, vs, _ in entries))


def derive_w_est():
    hits = []
    for w in range(3000, 3400):
        ok = True
        for (a, b), v in T577_SIZES.items():
            extra = (ALICE_N if a == 'ALL' else 0) + (BOB_N if b == 'ALL' else 0)
            if cdiv(w + extra, 4) != v:
                ok = False
                break
        if ok:
            hits.append(w)
    return hits


def build_cases(w_est):
    out = []
    for role in ('alice', 'bob'):
        own_n, other_n = (ALICE_N, BOB_N) if role == 'alice' else (BOB_N, ALICE_N)
        idx = 0 if role == 'alice' else 1
        for prior in PAIRS:
            own_prior = own_n if prior[idx] == 'ALL' else 0
            v_real = T577_SIZES[prior]
            logs = {'g4': cdiv(w_est + own_prior, 4), 'readback': v_real,
                    'quote': cdiv(w_est + own_prior + other_n, 4)}
            for rep in PAIRS:
                own_rep = own_n if rep[idx] == 'ALL' else 0
                out.append({'role': role, 'prior': list(prior), 'replacement': list(rep), 'v_real': v_real,
                            'V_real': T577_SIZES[rep], 'V_q': cdiv(w_est + own_rep + other_n, 4),
                            'V_lo': cdiv(w_est + own_rep, 4), 'logs': logs})
    return out


def z3_gap(vlog, Vq, vr, Vr, r, m):
    '''sat iff some prior fee F and descendant fee D make the device N fall below Core need.'''
    s = Solver()
    s.set('timeout', 20000)
    F, D = Int('F'), Int('D')
    s.add(F >= 0, F <= SATS_MAX, D >= 0, D <= SATS_MAX)

    def g3e(V, v, tag):
        q, t = Int('q' + tag), Int('t' + tag)
        s.add(q * v <= 1000 * F, 1000 * F < (q + 1) * v)
        s.add(1000 * t >= (q + 1) * V, 1000 * (t - 1) < (q + 1) * V)
        return t

    def mx(first, *rest):
        out = first
        for x in rest:
            out = If(x > out, x, out)
        return out

    q2 = Int('q2')
    s.add(q2 * vlog <= F * Vq, F * Vq < (q2 + 1) * vlog)
    dev = mx(cdiv(m * Vq, 1000), F + D + step(r, Vq), g3e(Vq, vlog, 'd'), q2 + 1)
    core = mx(cdiv(m * Vr, 1000), F + D + step(r, Vr), g3e(Vr, vr, 'c'))
    s.add(dev < core)
    return str(s.check())


class Pool:
    '''Core 28 replacement admission with truncated sat/kvB feerates, conflicts and descendant fees.'''

    def __init__(self, r, m):
        self.r, self.m, self.txs, self.k = r, m, {}, 0

    def ok(self, fee, v, ins):
        if fee < cdiv(self.m * v, 1000):
            return False, []
        conf = [t for t in self.txs.values() if t['ins'] & ins]
        for t in conf:
            if fee * 1000 // v <= t['fee'] * 1000 // t['v']:
                return False, conf
        if conf and fee - sum(t['fee'] + t['desc'] for t in conf) < step(self.r, v):
            return False, conf
        return True, conf

    def submit(self, fee, v, ins):
        good, conf = self.ok(fee, v, ins)
        if not good:
            return None
        for t in conf:
            del self.txs[t['id']]
        self.k += 1
        self.txs[self.k] = {'id': self.k, 'fee': fee, 'v': v, 'ins': ins, 'desc': 0}
        return self.k


def history_grid(draft):
    rng = random.Random(GRID_SEED)
    st = {'cases': 0, 'threshold_mismatch': 0, 'below_core': {'g4': 0, 'readback': 0, 'quote': 0},
          'max_quote_shortfall_sat': 0}
    for _ in range(GRID_CASES):
        r = rng.choice((250, 1000, 1500))
        m = rng.choice((0, 1000, 5000))
        wr, nr = rng.randint(40, 4000), rng.randint(0, 24)
        vq_rep = cdiv(wr + nr, 4)
        vreal_rep = cdiv(wr + rng.randint(0, nr), 4)
        pool = Pool(r, m)
        logs = {'g4': [], 'readback': [], 'quote': []}
        for _ in range(rng.randint(1, 4)):
            if rng.random() < 0.5:
                ins = U3
            else:
                ins = frozenset(x for x in U3 if rng.random() < 0.5) or frozenset([rng.randrange(3)])
            w, n = rng.randint(40, 4000), rng.randint(0, 24)
            vreal = cdiv(w + rng.randint(0, n), 4)
            fee = cdiv(rng.randint(0, 600_000) * vreal, 1000)
            kids = rng.randint(1, 500) if rng.random() < 0.3 else 0
            pid = pool.submit(fee, vreal, ins)
            if pid is not None:
                pool.txs[pid]['desc'] += kids
            logs['g4'].append((ins, fee, cdiv(w, 4), kids))
            logs['readback'].append((ins, fee, vreal, kids))
            logs['quote'].append((ins, fee, cdiv(w + n, 4), kids))
        held = [(t['fee'], t['v'], t['desc']) for t in pool.txs.values()]
        nc = core_need(vreal_rep, r, m, held)
        st['cases'] += 1
        if not pool.ok(nc, vreal_rep, U3)[0] or (nc > 0 and pool.ok(nc - 1, vreal_rep, U3)[0]):
            st['threshold_mismatch'] += 1
        for pol, ent in logs.items():
            nd = device_need(draft, vq_rep, r, m, ent)
            if nd < nc:
                st['below_core'][pol] += 1
                if pol == 'quote':
                    st['max_quote_shortfall_sat'] = max(st['max_quote_shortfall_sat'], nc - nd)
    return st


def overquote(draft, cases):
    res = {'points': 0, 'below_core': 0, 'max_sat': 0, 'max_case': None,
           'max_cosigner_default_prior_sat': 0, 'max_at_400_sat_per_vb': 0}
    for c in cases:
        cos = 1 if c['role'] == 'alice' else 0
        cos_default = c['prior'][cos] == 'DEFAULT'
        for rate in range(1, 1001):
            for k in (0, c['v_real'] // 2, c['v_real'] - 1):
                fee = rate * c['v_real'] + k
                d = device_need(draft, c['V_q'], 1000, 1000, [(U3, fee, c['logs']['g4'], 0)])
                n = core_need(c['V_real'], 1000, 1000, [(fee, c['v_real'], 0)])
                res['points'] += 1
                if d < n:
                    res['below_core'] += 1
                    continue
                gap = d - n
                if gap > res['max_sat']:
                    res['max_sat'] = gap
                    res['max_case'] = {'role': c['role'], 'prior': c['prior'], 'replacement': c['replacement'],
                                       'prior_fee_sat': fee, 'device_n_sat': d, 'core_need_sat': n}
                if cos_default and gap > res['max_cosigner_default_prior_sat']:
                    res['max_cosigner_default_prior_sat'] = gap
                if rate == 400 and k == 0 and gap > res['max_at_400_sat_per_vb']:
                    res['max_at_400_sat_per_vb'] = gap
    return res


def main():
    bad = []
    if not R57_PATH.exists():
        fail('missing %s' % R57_PATH)
    draft = load('sit_bip_0102_r57_draft_for_g4', R57_PATH)
    if not hasattr(draft, 'need_bound'):
        fail('R5.7 draft has no need_bound')

    ws = derive_w_est()
    if ws != [3204]:
        bad.append(['G1 W_est', ws])
    w_est = ws[0] if ws else 3204

    boundary = {
        'quote_logged_n_sat': device_need(draft, 805, 1000, 1000, [(U3, 320400, 805, 0)]),
        'g4_n_sat': device_need(draft, 805, 1000, 1000, [(U3, 320400, 801, 0)]),
        'core_need_sat': core_need(805, 1000, 1000, [(320400, 801, 0)]),
    }
    got = (boundary['quote_logged_n_sat'], boundary['g4_n_sat'], boundary['core_need_sat'])
    if got != (321205, 322001, 322001):
        bad.append(['G2 boundary', boundary])

    cases = build_cases(w_est)
    for c in cases:
        lg = c['logs']
        if not (lg['g4'] <= c['v_real'] <= lg['quote'] and lg['readback'] == c['v_real']
                and c['V_lo'] <= c['V_real'] <= c['V_q']):
            bad.append(['G3 size order', c])

    names = ('g4', 'readback', 'quote', 'mutant_drop_cosigner_from_V')
    tally = {k: {'sat': 0, 'unsat': 0, 'unknown': 0} for k in names}
    first_quote_gap = None
    for c in cases:
        for r, m in POLICIES:
            for pol in ('g4', 'readback', 'quote'):
                res = z3_gap(c['logs'][pol], c['V_q'], c['v_real'], c['V_real'], r, m)
                tally[pol][res] += 1
                if pol == 'quote' and res == 'sat' and first_quote_gap is None:
                    first_quote_gap = {'role': c['role'], 'prior': c['prior'], 'replacement': c['replacement'],
                                       'logged_vb': c['logs']['quote'], 'real_prior_vb': c['v_real'],
                                       'policy': [r, m]}
            res = z3_gap(c['logs']['g4'], c['V_lo'], c['v_real'], c['V_real'], r, m)
            tally['mutant_drop_cosigner_from_V'][res] += 1
    total = len(cases) * len(POLICIES)
    for pol in ('g4', 'readback'):
        if tally[pol]['unsat'] != total:
            bad.append(['G4 %s can quote below Core' % pol, tally[pol]])
    for pol in ('quote', 'mutant_drop_cosigner_from_V'):
        if tally[pol]['sat'] == 0 or tally[pol]['unknown']:
            bad.append(['G4 mutant %s not detected' % pol, tally[pol]])

    grid = history_grid(draft)
    if grid['threshold_mismatch']:
        bad.append(['G5 admission model threshold mismatch', grid['threshold_mismatch']])
    if grid['below_core']['g4'] or grid['below_core']['readback']:
        bad.append(['G5 g4 or readback below Core', grid['below_core']])

    cost = overquote(draft, cases)
    if cost['below_core']:
        bad.append(['G6 g4 below Core at a sampled feerate', cost['below_core']])

    out = {
        'schema': 'sitoshi/sit-bip-0102-r57-g4-display-freeze/1',
        'revision': 'R5.7-g4 (v0.5 display freeze candidate; R5.4 remains adopted v0.4)',
        'rule_text': RULE_TEXT,
        'w_est_wu': w_est,
        'turn577_sizes_vb': {'%s/%s' % k: v for k, v in sorted(T577_SIZES.items())},
        'g2_boundary_turn600': boundary,
        'g4_z3': {'device_views': len(cases), 'policies': [list(p) for p in POLICIES], 'tally': tally,
                  'first_quote_logged_gap': first_quote_gap, 'fee_range_sat': [0, SATS_MAX]},
        'g5_history_grid': dict(grid, seed=GRID_SEED),
        'g6_overquote_1000_1000': cost,
        'reopen_condition': ('a signing history where the g4 display quotes below the fee Core 28 first admits, or '
                             'a log entry whose v_lo exceeds the real vsize of the released copy'),
        'blockers_closed': ['Red-Team Turn 600 R5.7 logged-vsize underquote'],
        'sources': {'r57_draft_sha256': sha(R57_PATH),
                    'redteam_t600_sha256': sha(RT600_PATH) if RT600_PATH.exists() else None},
        'scope': 'Arithmetic and Z3 over the R5.7 draft need_bound; Core 28 evidence from Turns 600 and 620.',
        'verify_cmd': VERIFY,
        'source_sha256': sha(SELF),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    if bad:
        fail(bad)
    print('PASS SIT-BIP-0102 R5.7-g4: W_est %d WU; boundary quote %d / g4 %d / Core %d sat; Z3 %d views x %d '
          'policies g4 unsat %d readback unsat %d, quote mutant sat %d, drop-cosigner mutant sat %d; grid %d '
          'histories g4 below Core 0 (quote %d); max overquote %d sat (co-signer DEFAULT prior %d, at 400 sat/vB %d)'
          % (w_est, got[0], got[1], got[2], len(cases), len(POLICIES), tally['g4']['unsat'],
             tally['readback']['unsat'], tally['quote']['sat'], tally['mutant_drop_cosigner_from_V']['sat'],
             grid['cases'], grid['below_core']['quote'], cost['max_sat'], cost['max_cosigner_default_prior_sat'],
             cost['max_at_400_sat_per_vb']))


if __name__ == '__main__':
    main()
