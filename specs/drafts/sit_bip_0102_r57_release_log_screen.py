#!/usr/bin/env python3
'''SIT-BIP-0102 R5.7 draft for v0.5: count replacements against every earlier copy; quote size from weight.

R5.4 stays ADOPTED for v0.4. R5.6 (Turn 578) has two lines that later turns overtook:
  Turn 574 (Red-Team): the j(m) count starts from the signed fee, but Core judges a replacement against the
    copy it already holds. Red-Team's j(m,P) uses P = the highest fee the device released.
  j(m,P) assumes the earlier copy spends every sweep input, has the same size and has no children. Core 28's
    replacement rules also charge the fees of every conflicting transaction and of their descendants, and
    require a feerate strictly above each direct conflict. This file models those rules and shows j(m,P)
    overstating with partial-input copies, a fee-paying child (Turns 563-571) and a smaller earlier copy.
  Turn 577 (Benchmarker): one sweep, two signers; signed sizes 801 / 804 / 802 / 805 vB.
R5.7 = R5.6 with:
  R5.7-g2: replacement count and clear-check computed from the device release log (replaces the R5.6-g'
           j(m) and C - s lines).
  R5.7-h2: size quote ceil((W_est + n) / 4); never above R5.6-h's V_est + ceil(n / 4).
  R5.7-f, R5.7-i: R5.5-f and R5.6-i unchanged.

Checks (exit 0 only if all hold):
  1. R5.4 freeze hash unchanged; R5.6's j(m) and C - s lines equal R5.7 with an empty log or one full-size copy.
  2. Turn 574's five histories reproduce Red-Team's counts; R5.7 equals Red-Team's j(m,P) on them.
  3. Three hand fixtures (two half copies, a 3,330-sat child, an 805-vB copy) give the stated counts.
  4. 60,000 seeded histories in five modes against a step-by-step mempool model: the held-set count is exact
     everywhere; the R5.7 count never exceeds the model unless an earlier copy pays outside outputs, and that
     case is always flagged; Red-Team's j(m,P) equals R5.7 in the baseline mode and overstates in each of the
     partial-input, mixed-size and child modes.
  5. Turn 577: W_est = 3,204 WU is the only weight consistent with all five measured sizes; quotes for every
     known/unknown mode pair cover and equal the worst case; 8 of 16 floor trials admitted.
  6. Z3: the weight quote is sound, never exceeds R5.6-h, and is strictly smaller for some transactions.
Scope: arithmetic model of Core 28 replacement rules (fee sum over conflicts and their descendants, incremental
fee on the new size, strict feerate over each direct conflict, relay floor). The descendant, partial-input and
mixed-size rules are model-only here and need a Core 28 regtest replay before R5.7 can be adopted.
This file runs no device and no node.
'''
import contextlib
import hashlib
import importlib.util
import io
import json
import random
import sys
import time
import warnings
from pathlib import Path

from z3 import And, Ints, Solver

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SELF = Path(__file__).resolve()
R54_PATH = HERE / 'sit_bip_0102_v04_r54_fee_ceiling_freeze.py'
R54_PIN = '3dd03a8e090f66d7aed34c36666031cef0b1a82a53e197192e49a13c70d8ea79'
R55_PATH = HERE / 'sit_bip_0102_r55_raise_screen.py'
R56_PATH = HERE / 'sit_bip_0102_r56_relay_package_screen.py'
RT574_PATH = ROOT / 'implementation' / 'redteam' / 'sweep_0102_r55_prior_version_audit.py'

VS = 1597
NEW_FEE = 2400
RAISE_CEIL = 9588
U = frozenset(range(3))
MODES = ('baseline', 'partial_inputs', 'mixed_size', 'own_children', 'outside_children')
PER_MODE = 12000
LOG_EXACT_MAX = 16

T574 = [
    ('H1', 1000, 1000, [2400], (4, 4, 4, 4, True)),
    ('H2', 1000, 1000, [2400, 3997], (3, 4, 3, 3, False)),
    ('H3', 1500, 1000, [2400], (3, 3, 3, 3, True)),
    ('H4', 1500, 1000, [2400, 3997], (3, 3, 2, 3, False)),
    ('H5', 1000, 5000, [2400, 3997], (2, 2, 2, 2, False)),
]

T572_EST = 801
T577_SIZES = {('DEFAULT', 'DEFAULT'): 801, ('DEFAULT', 'ALL'): 804, ('ALL', 'DEFAULT'): 802, ('ALL', 'ALL'): 805}
ALICE_N, BOB_N = 3, 10

RULE_TEXT = {
    'R5.7-f': 'RAISE: R5.5-f (Turn 550), unchanged.',
    'R5.7-g2': ('Replaces the R5.6-g-prime j(m) and C - s lines (display only). The device keeps an append-only '
                'release log, stored and sealed with the R5.1 bump-outpoint lock log. For every transaction it '
                'released that spends an outpoint of this sweep, the log records its outpoints, fee and vsize, the '
                'fees of every child the device signed that spends it, and the number of its outputs paying '
                'scripts outside the wallet. For the transaction being signed (vsize V, fee f, ceiling C) and each '
                'displayed pair (r, m): s = ceil(r*V/1000); F = ceil(m*V/1000); k = floor((C - f)/s); W = the '
                'largest sum of (fee + signed child fees) over log entries whose outpoint sets are pairwise '
                'disjoint (the sum over all entries if the log has more than 16); N = max(F, W + s, max over '
                'entries of floor(fee*V/vsize) + 1), and N = F if the log is empty. The screen shows N, whether '
                'f >= N, and at least j = max(0, k + 1 - max(0, ceil((N - f)/s))) of the k + 1 scheduled fees. If '
                'any entry pays outside outputs, it adds: an earlier copy pays E outside outputs; a transaction '
                'spending one of them raises the cost above N. If the log is missing or fails its seal, the screen '
                'shows: earlier copies unknown, no count. These lines never change a decision.'),
    'R5.7-h2': ('Replaces the R5.6-h size. V = ceil((W_est + n)/4). W_est is the weight of the unsigned transaction '
                'with 64-byte Schnorr signatures. n counts every Schnorr signature that may use a hash type other '
                'than DEFAULT, including every input of a co-signer whose mode the device has not verified. ML-DSA '
                'witnesses in the R5 layout are fixed-length and add 0. The R5.6-h withholding rule is unchanged.'),
    'R5.7-i': ('Child spending sweep change: R5.6-i (Turn 571 fixed guard with committed input amounts), unchanged. '
               'Every child the device signs is appended to the R5.7-g2 log.'),
    'unchanged': 'Consensus, the R5 witness layout, the wire format, and R5.1 through R5.4 clauses a-e.',
}


def fail(msg):
    print('FAIL SIT-BIP-0102 R5.7 draft: ' + str(msg)[:4000])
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


def relay_floor(m, v):
    return cdiv(m * v, 1000)


def schedule(fee, C, V, r):
    s = step(r, V)
    return [fee + i * s for i in range((C - fee) // s + 1)]


def j_from_need(fee, C, V, r, need):
    s = step(r, V)
    k = (C - fee) // s
    i0 = max(0, cdiv(need - fee, s))
    return max(0, k + 1 - i0)


def need_bound(V, r, m, entries):
    '''entries: (outpoints, fee, vsize, child fees). R5.7-g2 N.'''
    n = relay_floor(m, V)
    if not entries:
        return n
    s = step(r, V)
    if len(entries) > LOG_EXACT_MAX:
        w = sum(fee + extra for _, fee, _, extra in entries)
    else:
        w = 0
        for mask in range(1, 1 << len(entries)):
            used, tot, ok = frozenset(), 0, True
            for i, (ins, fee, _, extra) in enumerate(entries):
                if mask >> i & 1:
                    if used & ins:
                        ok = False
                        break
                    used = used | ins
                    tot += fee + extra
            if ok and tot > w:
                w = tot
    rate = max(fee * V // vs + 1 for _, fee, vs, _ in entries)
    return max(n, w + s, rate)


class Pool:
    '''Step-by-step model of Core 28 admission for transactions spending sweep outpoints.'''

    def __init__(self, r, m):
        self.r, self.m, self.txs, self.n = r, m, {}, 0

    def submit(self, fee, vsize, inputs):
        if fee < relay_floor(self.m, vsize):
            return None
        conf = [t for t in self.txs.values() if t['inputs'] & inputs]
        if conf:
            tot = sum(t['fee'] + sum(t['desc']) for t in conf)
            if fee - tot < step(self.r, vsize):
                return None
            if any(fee * t['vsize'] <= t['fee'] * vsize for t in conf):
                return None
            for t in conf:
                del self.txs[t['id']]
        self.n += 1
        self.txs[self.n] = {'id': self.n, 'fee': fee, 'vsize': vsize, 'inputs': inputs, 'desc': []}
        return self.n

    def child(self, pid, fee):
        if pid is not None and pid in self.txs:
            self.txs[pid]['desc'].append(fee)

    def held(self):
        return [(t['inputs'], t['fee'], t['vsize'], sum(t['desc'])) for t in self.txs.values()]


def make_copy(fee, vsize, inputs=U, children=(), outside=0):
    return {'inputs': frozenset(inputs), 'fee': fee, 'vsize': vsize, 'children': list(children),
            'outside': outside}


def released_entries(hist):
    return [(c['inputs'], c['fee'], c['vsize'], sum(f for f, own in c['children'] if own)) for c in hist]


def run_case(hist, fee, C, V, r, m):
    pool = Pool(r, m)
    for c in hist:
        pid = pool.submit(c['fee'], c['vsize'], c['inputs'])
        for f, _ in c['children']:
            pool.child(pid, f)
    held = pool.held()
    core = 0
    for f in schedule(fee, C, V, r):
        if pool.submit(f, V, U) is not None:
            core += 1
    nh = need_bound(V, r, m, held)
    nd = need_bound(V, r, m, released_entries(hist))
    return {'core': core, 'need_held': nh, 'need_disp': nd,
            'j_held': j_from_need(fee, C, V, r, nh), 'j_disp': j_from_need(fee, C, V, r, nd),
            'outside': sum(c['outside'] for c in hist), 'signed_clears': fee >= nd}


EXAMPLES = {
    'two disjoint 800-vB copies at 2,400 sat': (
        [make_copy(2400, 800, {0}), make_copy(2400, 800, {1, 2})], 6397, (4, 2, 2)),
    'one 2,400-sat copy with a device-signed 3,330-sat child': (
        [make_copy(2400, VS, children=[(3330, True)])], 7327, (4, 2, 2)),
    'one 805-vB copy at 4,025 sat': (
        [make_copy(4025, 805)], 7986, (3, 2, 2)),
}


def render(fee, C, V, hist):
    entries = released_entries(hist)
    lines = ['fee %d sat, ceiling %d sat, size at most %d vB, %d earlier copies in the release log'
             % (fee, C, V, len(hist))]
    for r in (1000, 1500):
        k = (C - fee) // step(r, V)
        for m in (1000, 5000):
            nd = need_bound(V, r, m, entries)
            lines.append('increment %d, floor %d sat/kvB: replacing what was released needs %d sat; this '
                         'transaction %s; at least %d of %d scheduled fees enter'
                         % (r, m, nd, 'clears it' if fee >= nd else 'does NOT clear it',
                            j_from_need(fee, C, V, r, nd), k + 1))
    outside = sum(c['outside'] for c in hist)
    if outside:
        lines.append('an earlier copy pays %d outside outputs; a transaction spending one of them raises the '
                     'cost above these numbers' % outside)
    return lines


def t574_checks(rt, r55):
    rfee = NEW_FEE + step(1500, VS)
    rows, bad = {}, []
    if rfee != 4796:
        bad.append(['RAISE fee', rfee])
    for hid, r, m, fees, want in T574:
        hist = [make_copy(f, VS) for f in fees]
        res = run_case(hist, rfee, RAISE_CEIL, VS, r, m)
        jf = j_from_need(rfee, RAISE_CEIL, VS, r, relay_floor(m, VS))
        got = (res['core'], jf, res['j_disp'], res['j_held'], res['signed_clears'])
        jr = rt.j_prior(r55, RAISE_CEIL, rfee, VS, r, m, max(fees))
        rows[hid] = {'history_sat': fees, 'incremental': r, 'floor': m, 'model_admitted': got[0],
                     'turn567_j': got[1], 'r57_j': got[2], 'held_j': got[3], 'signed_clears': got[4],
                     'redteam_j_prior': jr, 'need_sat': res['need_disp']}
        if got != want or jr != res['j_disp']:
            bad.append(['Turn 574 row', hid, got, want, jr])
    return bad, rows


def example_checks(rt, r55):
    bad, rows = [], {}
    for name, (hist, want_need, want) in EXAMPLES.items():
        res = run_case(hist, 4796, RAISE_CEIL, VS, 1000, 1000)
        jr = rt.j_prior(r55, RAISE_CEIL, 4796, VS, 1000, 1000, max(c['fee'] for c in hist))
        got = (jr, res['j_disp'], res['core'])
        rows[name] = {'redteam_j_prior': jr, 'r57_j': res['j_disp'], 'model_admitted': res['core'],
                      'need_sat': res['need_disp'], 'held_j': res['j_held']}
        if got != want or res['need_disp'] != want_need or res['j_held'] != res['core']:
            bad.append(['example', name, rows[name], want, want_need])
    return bad, rows


def gen(rng, mode):
    V = rng.randint(1, 40)
    r = rng.choice((250, 1000, 1500, 2000))
    m = rng.choice((0, 250, 1000, 5000))
    hist = []
    for _ in range(rng.randint(0, 4)):
        ins = U
        if mode == 'partial_inputs' and rng.random() < 0.7:
            ins = frozenset(x for x in U if rng.random() < 0.5) or frozenset([rng.randrange(3)])
        vs = rng.randint(1, 40) if mode == 'mixed_size' else V
        outside = 1 if mode == 'outside_children' and rng.random() < 0.6 else 0
        kids = []
        if mode == 'own_children':
            kids = [(rng.randint(1, 300), True) for _ in range(rng.randint(0, 2))]
        elif outside:
            kids = [(rng.randint(1, 300), False) for _ in range(rng.randint(0, 2))]
        hist.append(make_copy(rng.randint(0, 400), vs, ins, kids, outside))
    fee = rng.randint(0, 400)
    return hist, fee, fee + rng.randint(0, 300), V, r, m


def grid(rt, r55):
    rng = random.Random(574577)
    out = {}
    for mode in MODES:
        st = {'cases': 0, 'held_mismatch': 0, 'r57_over': 0, 'r57_over_unflagged': 0, 'rt_over': 0,
              'rt_vs_r57_mismatch': 0, 'first_rt_over': None, 'first_r57_over': None, 'bad': []}
        for _ in range(PER_MODE):
            hist, fee, C, V, r, m = gen(rng, mode)
            res = run_case(hist, fee, C, V, r, m)
            P = max((c['fee'] for c in hist), default=None)
            jr = rt.j_prior(r55, C, fee, V, r, m, P)
            st['cases'] += 1
            case = {'vsize': V, 'rate': r, 'floor_rate': m, 'fee': fee, 'ceiling': C,
                    'history': [[sorted(c['inputs']), c['fee'], c['vsize'], c['children'], c['outside']]
                                for c in hist],
                    'model_admitted': res['core'], 'r57_j': res['j_disp'], 'redteam_j': jr}
            if res['j_held'] != res['core']:
                st['held_mismatch'] += 1
                st['bad'].append(['held', case])
            if res['j_disp'] > res['core']:
                st['r57_over'] += 1
                if st['first_r57_over'] is None:
                    st['first_r57_over'] = case
                if not res['outside']:
                    st['r57_over_unflagged'] += 1
                    st['bad'].append(['unflagged', case])
            if jr > res['core']:
                st['rt_over'] += 1
                if st['first_rt_over'] is None:
                    st['first_rt_over'] = case
            if jr != res['j_disp']:
                st['rt_vs_r57_mismatch'] += 1
        st['bad'] = st['bad'][:5]
        out[mode] = st
    return out


def grid_bad(g):
    bad = []
    for mode, st in g.items():
        if st['held_mismatch'] or st['r57_over_unflagged']:
            bad.append(['grid soundness', mode, st['held_mismatch'], st['r57_over_unflagged'], st['bad']])
    b = g['baseline']
    if b['rt_vs_r57_mismatch'] or b['rt_over'] or b['r57_over']:
        bad.append(['baseline should equal Red-Team j(m,P)', b['rt_vs_r57_mismatch'], b['rt_over']])
    for mode in ('partial_inputs', 'mixed_size', 'own_children'):
        if g[mode]['rt_over'] == 0:
            bad.append(['Red-Team j(m,P) never overstated in mode', mode])
    return bad


def r56_consistency(r56):
    st = {'cases': 0, 'mismatch': 0}
    for V in (1, 7, 40, VS):
        for r in (250, 1000, 1500):
            for C in (13, 50, 4000, 9588):
                for P in range(0, C + 1, max(1, C // 60)):
                    st['cases'] += 1
                    a = need_bound(V, r, 0, [(U, P, V, 0)]) <= C
                    b = P <= r56.replaceable_prior(C, V, r)
                    if a != b:
                        st['mismatch'] += 1
                for fee in range(0, C + 1, max(1, C // 20)):
                    for m in (0, 1000, 5000):
                        st['cases'] += 1
                        if j_from_need(fee, C, V, r, relay_floor(m, V)) != r56.j_closed(fee, C, V, r, m):
                            st['mismatch'] += 1
    return st


def weight_quote(w_est, n):
    return cdiv(w_est + n, 4)


def n_for(a, b):
    return (ALICE_N if a != 'DEFAULT' else 0) + (BOB_N if b != 'DEFAULT' else 0)


def t577_checks(r56):
    bad = []
    cands = [w for w in range(4 * T572_EST - 3, 4 * T572_EST + 1)
             if all(weight_quote(w, n_for(a, b)) == v for (a, b), v in T577_SIZES.items())]
    if cands != [3204]:
        return [['Turn 577 weight', cands]], {}
    W = cands[0]
    quotes = {}
    for a in ('DEFAULT', 'ALL', 'unknown'):
        for b in ('DEFAULT', 'ALL', 'unknown'):
            n = n_for(a, b)
            q = weight_quote(W, n)
            q56 = r56.vsize_hi(T572_EST, n)
            real = sorted(v for (x, y), v in T577_SIZES.items() if a in (x, 'unknown') and b in (y, 'unknown'))
            quotes[a + '/' + b] = {'n': n, 'quote_vb': q, 'r56h_vb': q56, 'floor_5sat_sat': relay_floor(5000, q),
                                   'realizable_vb': real}
            if max(real) != q or q > q56:
                bad.append(['Turn 577 quote', a, b, quotes[a + '/' + b]])
    admitted = trials = 0
    for (a, b), v in T577_SIZES.items():
        for _order in ('alice_first', 'bob_first'):
            f = relay_floor(5000, weight_quote(W, n_for(a, b)))
            for fee in (f, f - 1):
                trials += 1
                admitted += int(fee >= relay_floor(5000, v))
    if (admitted, trials) != (8, 16):
        bad.append(['Turn 577 trials', admitted, trials])
    if r56.vsize_hi(801, 13) != 805 or weight_quote(W, 13) != 805:
        bad.append(['Turn 572 size', r56.vsize_hi(801, 13), weight_quote(W, 13)])
    return bad, {'w_est_wu': W, 'quotes': quotes, 'floor_trials': {'admitted': admitted, 'trials': trials}}


def z3_checks():
    W, n, d, A, Ad, V, c = Ints('W n d A Ad V c')
    base = And(W > 0, n >= 0, d >= 0, d <= n, 4 * A >= W + n, 4 * (A - 1) < W + n,
               4 * Ad >= W + d, 4 * (Ad - 1) < W + d, 4 * V >= W, 4 * (V - 1) < W, 4 * c >= n, 4 * (c - 1) < n)
    tests = [('signed size can exceed the R5.7-h2 quote', Ad > A, 'unsat'),
             ('R5.7-h2 quote can exceed R5.6-h', A > V + c, 'unsat'),
             ('R5.7-h2 quote strictly below R5.6-h for some transaction', A < V + c, 'sat'),
             ('Turn 577 weight 3,204 WU with 13 inputs quotes other than 805 vB', And(W == 3204, n == 13, A != 805),
              'unsat')]
    out = []
    for name, extra, want in tests:
        s = Solver()
        s.add(base, extra)
        got = str(s.check())
        out.append({'name': name, 'result': got, 'expected': want})
    return out


def main():
    t0 = time.time()
    r54 = sha(R54_PATH)
    if r54 != R54_PIN:
        fail('R5.4 freeze changed: ' + r54)
    for p in (R55_PATH, R56_PATH, RT574_PATH):
        if not p.exists():
            fail('missing ' + str(p))
    r55 = load('arch_r57_r55', R55_PATH)
    r56 = load('arch_r57_r56', R56_PATH)
    rt = load('arch_r57_rt574', RT574_PATH)
    bad = []
    cons = r56_consistency(r56)
    if cons['mismatch']:
        bad.append(['R5.6 consistency', cons])
    b, t574 = t574_checks(rt, r55)
    bad += b
    b, examples = example_checks(rt, r55)
    bad += b
    g = grid(rt, r55)
    bad += grid_bad(g)
    b, t577 = t577_checks(r56)
    bad += b
    z = z3_checks()
    if any(x['result'] != x['expected'] for x in z):
        bad.append(['z3', z])
    if bad:
        fail(json.dumps(bad, default=str))
    child_hist = EXAMPLES['one 2,400-sat copy with a device-signed 3,330-sat child'][0]
    report = {
        'schema': 'sitoshi/sit-bip-0102-r57-draft/1',
        'status': 'v0.5 candidate; R5.4 stays ADOPTED for v0.4; supersedes R5.6-g-prime and R5.6-h, keeps R5.5-f, R5.6-i',
        'rule_text': RULE_TEXT,
        'r54_sha256': r54, 'r55_sha256': sha(R55_PATH), 'r56_sha256': sha(R56_PATH),
        'redteam_574_sha256': sha(RT574_PATH),
        'r56_consistency': cons,
        'turn574_rows': t574,
        'model_fixtures': examples,
        'grid': g,
        'turn577': t577,
        'z3': z,
        'render_raise_after_child': render(4796, RAISE_CEIL, VS, child_hist),
        'carried': ['Core 28 regtest replay of the three model fixtures (partial inputs, signed child, smaller copy) '
                    'before R5.7 moves to ADOPTED',
                    'Red-Team independent replay of R5.7-g2 and R5.7-h2',
                    'outside-output spenders can raise the cost above N; the screen flags it but cannot bound it',
                    'release log storage shares the R5.1 lock log seal; log loss shows no count'],
        'reopen_clause': ('Reopen if a Turn 574 or 577 number fails to reproduce, if the held-set count disagrees with '
                          'the mempool model, if an unflagged overstatement appears, or if Core 28 regtest disagrees '
                          'with the model on any fixture.'),
        'verify_cmd': 'python3 specs/drafts/sit_bip_0102_r57_release_log_screen.py',
        'self_sha256': sha(SELF),
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    total = sum(st['cases'] for st in g.values())
    print('PASS SIT-BIP-0102 R5.7 draft: Turn 574 5/5 histories, equal to Red-Team j(m,P); 3 model fixtures '
          'j(m,P)=4/4/3 vs model 2/2/2; %d histories, held-set count exact, R5.7 never above model without an '
          'outside-output flag (%d flagged); Red-Team j(m,P) overstated %d/%d/%d (partial/size/child); Turn 577 '
          'W_est %d WU, quotes 801-805 vB, %d/16 floor trials; Z3 quote sound and never above R5.6-h'
          % (total, g['outside_children']['r57_over'], g['partial_inputs']['rt_over'], g['mixed_size']['rt_over'],
             g['own_children']['rt_over'], t577['w_est_wu'], t577['floor_trials']['admitted']))


if __name__ == '__main__':
    main()
