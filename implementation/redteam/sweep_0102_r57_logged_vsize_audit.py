#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0102 R5.7-g2/g3: which vsize does the release log record for a co-signed copy?

R5.7-g2 (Turn 585) logs the outpoints, fee and vsize of every transaction the device released, and R5.7-g3
(Turn 592) turns each entry into the feerate term ceil((floor(1000*fee/vsize) + 1) * V / 1000). At release
time the device holds only its own signatures. R5.7-h2 itself counts every co-signer input whose mode the
device has not verified, so the only size the device knows is the quote ceil((W_est + n)/4), an upper bound.
floor(1000*fee/vsize) falls as vsize grows, so an entry sized at the quote understates the feerate Core
compares against whenever the co-signer actually signed DEFAULT. Turn 592 signed every copy DEFAULT, so its
replay never exercised this.

Fix tested here (R5.7-g4): log v_lo = ceil((W_est + d)/4), where d counts only signatures verified non-DEFAULT,
and use v_lo in the g3 term. The replacement side keeps the quote V. Both moves are in the safe direction.

Checks (exit 0 only if all hold):
  1. Core 28 regtest, 13 Taproot inputs into one output (Turn 577 shape):
     high_default_prior  prior DEFAULT-signed at 400 sat/vB; quote-logged N refused, Core first admits N_core
     low_default_prior   prior DEFAULT-signed at 5 sat/vB; quote-logged N equals N_core (no gap at low rates)
     high_all_prior      prior ALL-signed at 400 sat/vB; v_lo-logged N overquotes (conservative), measured
     Core must agree with a truncating mempool model on every submission; admitted replacements must mine.
  2. 60,000 seeded histories (partial inputs, own child fees, random signing modes): the quote-logged bound
     falls below Core's need in some cases; v_lo-logged and realized-logged bounds never do.
  3. Exhaustive small grid plus 200,000 random cases: the g3 term with v_lo <= v_real and V_quote >= V_real is
     never below Core's term.
  4. Z3: underquote exists for (logged 805, real 801); v_lo = 801 is sound for all 25 real (v, V) pairs in
     801..805; smallest prior fee where the gap opens; Turn 589's 321,205 / 322,001 boundary reproduced.
Scope: Core 28 regtest, policy 1,000/1,000 sat/kvB, one wallet emulates both signers via sighash type, no
device and no PQ witness. R5.4 (v0.4) has no display line and is not affected.
'''
import contextlib
import hashlib
import importlib.util
import io
import json
import os
import random
import shutil
import socket
import subprocess
import sys
import tempfile
import time
import warnings
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path

from z3 import If, Int, Optimize, Solver

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SELF = Path(__file__).resolve()
R57_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0102_r57_release_log_screen.py'
R57C_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0102_r57_core_replay.py'
VERIFY = 'python3 implementation/redteam/sweep_0102_r57_logged_vsize_audit.py'
R = 1000
M = 1000
COIN = 100_000_000
DEPOSIT = 1_000_000
N_IN = 13
WALLET = 'rt57'
GROUPS = (('high_default_prior', 'DEFAULT', 400), ('low_default_prior', 'DEFAULT', 5),
          ('high_all_prior', 'ALL', 400))
U3 = frozenset(range(3))

RULE_G4 = ('R5.7-g4 (display only; amends R5.7-g2/g3): each release-log entry records v_lo = ceil((W_est + d)/4), '
           'where W_est is the weight with 64-byte Schnorr signatures and d counts only signatures the device has '
           'verified to use a hash type other than DEFAULT. The R5.7-g3 feerate term uses v_lo. If the device later '
           'reads back the final signed transaction under the R5.3 txid commitment, it may replace v_lo with the '
           'exact vsize. The replacement size V stays the R5.7-h2 quote. W, the relay floor, the seal and the '
           'outside-output flag are unchanged.')


def fail(msg):
    print('FAIL Red-Team R5.7 logged-vsize audit: ' + str(msg)[:4000])
    sys.exit(1)


def cdiv(a, b):
    return -(-a // b)


def step(r, v):
    return cdiv(r * v, 1000)


def floor_fee(m, v):
    return cdiv(m * v, 1000)


def g3(V, fee, vs):
    return cdiv((fee * 1000 // vs + 1) * V, 1000)


def core_need(V, r, m, held):
    '''Smallest fee Core 28 admits for a replacement of vsize V against held (fee, vsize, descendant fees).'''
    n = floor_fee(m, V)
    if not held:
        return n
    tot = sum(f + d for f, _, d in held)
    return max(n, tot + step(r, V), max(g3(V, f, v) for f, v, _ in held))


def device_need(draft, V, r, m, entries):
    '''R5.7-g2 N with the R5.7-g3 feerate term, from log entries (outpoints, fee, logged vsize, child fees).'''
    base = draft.need_bound(V, r, m, entries)
    if not entries:
        return base
    return max(base, max(g3(V, fee, vs) for _, fee, vs, _ in entries))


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


class Pool:
    '''Core 28 replacement admission with truncated sat/kvB feerates (Turn 592), conflicts and descendants.'''

    def __init__(self, r, m):
        self.r, self.m, self.txs, self.k = r, m, {}, 0

    def ok(self, fee, v, ins):
        if fee < floor_fee(self.m, v):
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
    rng = random.Random(595588)
    st = {'cases': 0, 'feerate_binding_cases': 0, 'pool_threshold_mismatch': 0,
          'below_core_need': {'quote': 0, 'v_lo': 0, 'realized': 0}, 'max_quote_shortfall_sat': 0,
          'first_quote_case': None}
    for _ in range(60000):
        r = rng.choice((250, 1000, 1500))
        m = rng.choice((0, 1000, 5000))
        wr, nr = rng.randint(40, 4000), rng.randint(0, 24)
        vq_rep = cdiv(wr + nr, 4)
        vreal_rep = cdiv(wr + rng.randint(0, nr), 4)
        pool = Pool(r, m)
        logs = {'quote': [], 'v_lo': [], 'realized': []}
        hist = []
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
            logs['quote'].append((ins, fee, cdiv(w + n, 4), kids))
            logs['v_lo'].append((ins, fee, cdiv(w, 4), kids))
            logs['realized'].append((ins, fee, vreal, kids))
            hist.append([sorted(ins), fee, w, n, vreal, kids])
        held = [(t['fee'], t['v'], t['desc']) for t in pool.txs.values()]
        nc = core_need(vreal_rep, r, m, held)
        st['cases'] += 1
        if not pool.ok(nc, vreal_rep, U3)[0] or (nc > 0 and pool.ok(nc - 1, vreal_rep, U3)[0]):
            st['pool_threshold_mismatch'] += 1
        if held:
            other = max(floor_fee(m, vreal_rep), sum(f + d for f, _, d in held) + step(r, vreal_rep))
            if max(g3(vreal_rep, f, v) for f, v, _ in held) > other:
                st['feerate_binding_cases'] += 1
        for pol, ent in logs.items():
            nd = device_need(draft, vq_rep, r, m, ent)
            if nd < nc:
                st['below_core_need'][pol] += 1
                if pol == 'quote':
                    st['max_quote_shortfall_sat'] = max(st['max_quote_shortfall_sat'], nc - nd)
                    if st['first_quote_case'] is None:
                        st['first_quote_case'] = {'incremental': r, 'floor': m, 'replacement_quote_vb': vq_rep,
                                                  'replacement_real_vb': vreal_rep,
                                                  'history_ins_fee_w_n_vreal_kids': hist,
                                                  'device_n_sat': nd, 'core_need_sat': nc}
    return st


def mono_grid():
    st = {'exhaustive_cases': 0, 'random_cases': 0, 'below': 0}
    for F in range(0, 81):
        for v_lo in range(1, 21):
            q_lo = F * 1000 // v_lo
            for v_real in range(v_lo, 21):
                q_re = F * 1000 // v_real
                for V_real in range(1, 21):
                    core = cdiv((q_re + 1) * V_real, 1000)
                    for V_q in range(V_real, 21):
                        st['exhaustive_cases'] += 1
                        if cdiv((q_lo + 1) * V_q, 1000) < core:
                            st['below'] += 1
    rng = random.Random(805801)
    for _ in range(200000):
        V_real = rng.randint(1, 400000)
        V_q = V_real + rng.randint(0, 64)
        v_lo = rng.randint(1, 400000)
        v_real = v_lo + rng.randint(0, 64)
        F = rng.randint(0, 10 ** 9)
        st['random_cases'] += 1
        if g3(V_q, F, v_lo) < g3(V_real, F, v_real):
            st['below'] += 1
    return st


def z3_checks():
    out = []

    def need_expr(s, F, v, V, tag):
        q, t = Int('q_' + tag), Int('t_' + tag)
        s.add(q * v <= 1000 * F, 1000 * F < (q + 1) * v, 1000 * t >= (q + 1) * V, 1000 * (t - 1) < (q + 1) * V)
        a = floor_fee(M, V)
        b = F + step(R, V)
        hi = If(b >= a, b, a)
        return If(t >= hi, t, hi)

    def solver():
        s = Solver()
        F = Int('F')
        s.add(F >= 0, F <= 10 ** 9)
        return s, F

    s, F = solver()
    s.add(need_expr(s, F, 805, 805, 'd') < need_expr(s, F, 801, 805, 'c'))
    out.append({'name': 'log holds the 805-vB quote, co-signer signed DEFAULT (801 vB): device N below Core need',
                'expected': 'sat', 'result': str(s.check())})
    sound = 0
    for vr in range(801, 806):
        for Vr in range(801, 806):
            s, F = solver()
            s.add(need_expr(s, F, 801, 805, 'd') < need_expr(s, F, vr, Vr, 'c'))
            sound += int(str(s.check()) == 'unsat')
    out.append({'name': 'v_lo 801 logged, quote V 805: device N below Core need for a real (v, V) in 801..805',
                'expected': 'unsat x25', 'result': 'unsat x%d' % sound})
    o = Optimize()
    F = Int('F')
    o.add(F >= 0, F <= 10 ** 9)
    o.add(need_expr(o, F, 805, 805, 'd') < need_expr(o, F, 801, 805, 'c'))
    o.minimize(F)
    res = str(o.check())
    fmin = o.model()[F].as_long() if res == 'sat' else None
    out.append({'name': 'smallest 801-vB prior fee where the quote-logged gap opens', 'expected': 'sat',
                'result': res, 'value_sat': fmin})
    for label, v, want in (('device N with an 805-vB log entry', 805, 321205),
                           ('Core need with the real 801-vB prior', 801, 322001)):
        s, F = solver()
        s.add(F == 320400)
        s.add(need_expr(s, F, v, 805, 'x') != want)
        out.append({'name': 'Turn 589 prior 320,400 sat: %s other than %d' % (label, want), 'expected': 'unsat',
                    'result': str(s.check())})
    return out, fmin


def binary(name):
    found = shutil.which(name)
    if found:
        return found
    for root in (Path('/opt'), Path('/workspace'), Path('/tmp'), Path('/usr/local')):
        for path in sorted(root.glob('bitcoin*/bin/' + name)):
            if os.access(path, os.X_OK):
                return str(path)
    raise FileNotFoundError(name)


def sats(value):
    amount = Decimal(str(value)) * COIN
    if amount != amount.to_integral_value():
        fail(['amount', value])
    return int(amount)


def btc(sat):
    return format(Decimal(sat) / COIN, '.8f')


class Node:
    def __init__(self, directory):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        self.base = ['-regtest', '-datadir=' + str(directory), '-rpcport=' + str(port)]
        self.cli = binary('bitcoin-cli')
        self.daemon = binary('bitcoind')

    def call(self, method, *args, wallet=False, check=True):
        cmd = [self.cli, *self.base, '-rpcclienttimeout=30']
        if wallet:
            cmd.append('-rpcwallet=' + WALLET)
        return subprocess.run([*cmd, method, *map(str, args)], text=True, capture_output=True,
                              timeout=40, check=check)

    def raw(self, method, *args, **kwargs):
        res = self.call(method, *args, check=False, **kwargs)
        if res.returncode != 0:
            fail(['rpc', method, res.stderr.strip()[-400:]])
        return res.stdout.strip()

    def obj(self, method, *args, **kwargs):
        return json.loads(self.raw(method, *args, **kwargs), parse_float=Decimal)

    @contextmanager
    def session(self):
        flags = ['-server=1', '-listen=0', '-connect=0', '-discover=0', '-persistmempool=0',
                 '-minrelaytxfee=' + btc(M), '-incrementalrelayfee=' + btc(R),
                 '-fallbackfee=0.00010000', '-printtoconsole=0']
        proc = subprocess.Popen([self.daemon, *self.base, *flags])
        try:
            subprocess.run([self.cli, *self.base, '-rpcwait', '-rpcwaittimeout=30', 'getblockcount'],
                           capture_output=True, check=True, timeout=40)
            yield
        finally:
            if proc.poll() is None:
                try:
                    self.call('stop', check=False)
                    proc.wait(timeout=20)
                finally:
                    if proc.poll() is None:
                        proc.kill()
                        proc.wait()


def addr(node):
    return node.raw('getnewaddress', '', 'bech32m', wallet=True)


def build(node, coins, fee, dest, sighash):
    total = sum(c['sat'] for c in coins)
    if fee <= 0 or total - fee < 10_000:
        fail(['build bounds', fee])
    ins = [{'txid': c['txid'], 'vout': c['vout'], 'sequence': 4294967293} for c in coins]
    unsigned = node.raw('createrawtransaction', json.dumps(ins), json.dumps({dest: btc(total - fee)}))
    prev = [{'txid': c['txid'], 'vout': c['vout'], 'scriptPubKey': c['spk'], 'amount': btc(c['sat'])}
            for c in coins]
    signed = node.obj('signrawtransactionwithwallet', unsigned, json.dumps(prev), sighash, wallet=True)
    if not signed.get('complete'):
        fail(['signing incomplete', sighash, signed.get('errors')])
    tx = node.obj('decoderawtransaction', signed['hex'])
    if total - sum(sats(o['value']) for o in tx['vout']) != fee:
        fail(['fee mismatch', fee])
    want = 64 if sighash == 'DEFAULT' else 65
    lens = sorted({len(v['txinwitness'][0]) // 2 for v in tx['vin']})
    if lens != [want]:
        fail(['signature length', sighash, lens])
    return {'txid': tx['txid'], 'hex': signed['hex'], 'vsize': int(tx['vsize']), 'weight': int(tx['weight']),
            'fee': fee, 'sighash': sighash}


def submit(node, tx):
    res = node.call('sendrawtransaction', tx['hex'], check=False)
    err = res.stderr.strip().splitlines()
    return res.returncode == 0, (err[-1] if err else '')


def refusal_kind(err):
    if 'feerate' in err:
        return 'feerate not above the held copy: ' + err[:200]
    if 'additional fee' in err:
        return 'increment below incremental relay fee: ' + err[:200]
    return err[:200]


def run_group(node, draft, name, coins, mode, rate):
    dest = addr(node)
    d0 = build(node, coins, 10_000, dest, 'DEFAULT')
    a0 = build(node, coins, 10_000, dest, 'ALL')
    w_est = d0['weight']
    v_lo, v_q = cdiv(w_est, 4), cdiv(w_est + N_IN, 4)
    if d0['vsize'] != v_lo or a0['vsize'] != v_q or a0['weight'] != w_est + N_IN:
        fail(['size model', name, d0['weight'], d0['vsize'], a0['weight'], a0['vsize']])
    v_prior = v_lo if mode == 'DEFAULT' else v_q
    fee_prior = rate * v_prior
    prior = build(node, coins, fee_prior, dest, mode)
    if prior['vsize'] != v_prior:
        fail(['prior vsize', name, prior['vsize'], v_prior])
    ok, err = submit(node, prior)
    if not ok:
        fail(['prior refused', name, err])
    ins = frozenset(range(N_IN))
    pool = Pool(R, M)
    pool.submit(fee_prior, v_prior, ins)
    V = v_q
    n_core = core_need(V, R, M, [(fee_prior, v_prior, 0)])
    quotes = {'n_quote_logged_sat': device_need(draft, v_q, R, M, [(ins, fee_prior, v_q, 0)]),
              'n_vlo_logged_sat': device_need(draft, v_q, R, M, [(ins, fee_prior, v_lo, 0)]),
              'n_realized_logged_sat': device_need(draft, v_q, R, M, [(ins, fee_prior, v_prior, 0)])}
    labels = {'quote-logged N': quotes['n_quote_logged_sat'], 'Core need - 1': n_core - 1, 'Core need': n_core}
    trials, admitted, admitted_txid, mismatches = [], None, None, 0
    for fee in sorted(set(labels.values())):
        tx = build(node, coins, fee, dest, 'ALL')
        if tx['vsize'] != V:
            fail(['replacement vsize', name, tx['vsize'], V])
        model = pool.ok(fee, V, ins)[0]
        ok, err = submit(node, tx)
        mismatches += int(ok != model)
        trials.append({'fee_sat': fee, 'labels': [k for k, v in labels.items() if v == fee], 'core_admitted': ok,
                       'model_admitted': model, 'core_reason': None if ok else refusal_kind(err)})
        if ok:
            admitted, admitted_txid = fee, tx['txid']
            break
    if admitted is None:
        fail(['no replacement admitted', name, trials])
    out = {'prior_signing': mode, 'prior_rate_sat_per_vb': rate, 'w_est_wu': w_est, 'v_lo_vb': v_lo,
           'quote_vb': v_q, 'prior_vsize_vb': v_prior, 'prior_fee_sat': fee_prior, 'prior_txid': prior['txid'],
           'replacement_signing': 'ALL', 'replacement_vsize_vb': V, 'n_core_sat': n_core,
           'first_admitted_fee_sat': admitted, 'admitted_txid': admitted_txid,
           'refused_fees_sat': [t['fee_sat'] for t in trials if not t['core_admitted']],
           'model_mismatches': mismatches, 'trials': trials}
    out.update(quotes)
    return out


def core_replay(draft):
    with tempfile.TemporaryDirectory(prefix='sitoshi-rt57-') as d:
        node = Node(d)
        with node.session():
            info = node.obj('getnetworkinfo')
            mp = node.obj('getmempoolinfo')
            if not (280000 <= info['version'] < 290000):
                fail(['not Core 28', info['subversion']])
            policy = (sats(info['relayfee']), sats(info['incrementalfee']), sats(mp['mempoolminfee']))
            if policy != (M, R, M):
                fail(['policy', policy])
            node.raw('createwallet', WALLET)
            miner = addr(node)
            node.raw('generatetoaddress', 101, miner)
            dep = [addr(node) for _ in range(N_IN * len(GROUPS))]
            funding = node.raw('sendmany', '', json.dumps({a: btc(DEPOSIT) for a in dep}), wallet=True)
            node.raw('generatetoaddress', 1, miner)
            utx = node.obj('listunspent', 1, 9999999, json.dumps(dep), wallet=True)
            by_addr = {u['address']: u for u in utx if u['txid'] == funding}
            if len(by_addr) != len(dep) or any(sats(u['amount']) != DEPOSIT for u in by_addr.values()):
                fail('funding coins')
            coins = [{'txid': by_addr[a]['txid'], 'vout': int(by_addr[a]['vout']),
                      'spk': by_addr[a]['scriptPubKey'], 'sat': DEPOSIT} for a in dep]
            groups = {}
            for i, (name, mode, rate) in enumerate(GROUPS):
                groups[name] = run_group(node, draft, name, coins[N_IN * i:N_IN * (i + 1)], mode, rate)
            node.raw('generatetoaddress', 1, miner)
            blk = node.obj('getblock', node.raw('getbestblockhash'))
            mined = set(blk['tx'])
            for g in groups.values():
                g['admitted_replacement_mined'] = g['admitted_txid'] in mined
            return info['subversion'], groups


def main():
    t0 = time.time()
    for p in (R57_PATH, R57C_PATH):
        if not p.exists():
            fail('missing ' + str(p))
    draft = load('rt57_r57_draft', R57_PATH)
    bad = []
    grid = history_grid(draft)
    if grid['pool_threshold_mismatch']:
        bad.append(['pool threshold', grid['pool_threshold_mismatch']])
    if grid['below_core_need']['quote'] == 0:
        bad.append('quote-logged bound never fell below Core need in the grid')
    if grid['below_core_need']['v_lo'] or grid['below_core_need']['realized']:
        bad.append(['v_lo or realized bound below Core need', grid['below_core_need']])
    mono = mono_grid()
    if mono['below']:
        bad.append(['g3 monotonicity', mono])
    z, fmin = z3_checks()
    for x in z:
        if x['result'] != x['expected']:
            bad.append(['z3', x])
    if fmin is None or not (160000 < fmin < 162500):
        bad.append(['z3 minimum fee out of range', fmin])
    elif not core_need(805, R, M, [(fmin, 805, 0)]) < core_need(805, R, M, [(fmin, 801, 0)]):
        bad.append(['z3 minimum fee does not reproduce in integers', fmin])
    version, groups = core_replay(draft)
    for name, g in groups.items():
        if g['model_mismatches']:
            bad.append(['Core vs model', name, g['trials']])
        if g['first_admitted_fee_sat'] != g['n_core_sat'] or (g['n_core_sat'] - 1) not in g['refused_fees_sat']:
            bad.append(['boundary', name, g['first_admitted_fee_sat'], g['n_core_sat'], g['refused_fees_sat']])
        if g['n_vlo_logged_sat'] < g['n_core_sat']:
            bad.append(['v_lo bound below Core need', name])
        if not g['admitted_replacement_mined']:
            bad.append(['admitted replacement not mined', name])
    hi, lo, al = groups['high_default_prior'], groups['low_default_prior'], groups['high_all_prior']
    if not (hi['n_quote_logged_sat'] < hi['n_core_sat'] and hi['n_quote_logged_sat'] in hi['refused_fees_sat']):
        bad.append(['high DEFAULT prior: quote-logged N should be refused', hi['n_quote_logged_sat'], hi['n_core_sat']])
    turn589 = None
    if hi['v_lo_vb'] == 801 and hi['quote_vb'] == 805:
        turn589 = (hi['prior_fee_sat'], hi['n_quote_logged_sat'], hi['n_core_sat']) == (320400, 321205, 322001)
        if not turn589:
            bad.append(['Turn 589 numbers', hi['prior_fee_sat'], hi['n_quote_logged_sat'], hi['n_core_sat']])
    if lo['n_quote_logged_sat'] != lo['n_core_sat']:
        bad.append(['low-rate prior should show no gap', lo['n_quote_logged_sat'], lo['n_core_sat']])
    if not (al['n_vlo_logged_sat'] > al['n_core_sat'] and al['n_quote_logged_sat'] == al['n_core_sat']):
        bad.append(['ALL prior: v_lo should overquote, quote exact', al['n_vlo_logged_sat'], al['n_core_sat']])
    if bad:
        fail(json.dumps(bad, default=str))
    gap = hi['n_core_sat'] - hi['n_quote_logged_sat']
    over = al['n_vlo_logged_sat'] - al['n_core_sat']
    reason = [t['core_reason'] for t in hi['trials'] if t['fee_sat'] == hi['n_quote_logged_sat']][0]
    report = {
        'schema': 'sitoshi/redteam-0102-r57-logged-vsize/1',
        'target': 'SIT-BIP-0102 R5.7-g2 (Turn 585) with the R5.7-g3 feerate term (Turn 592)',
        'core': version, 'policy_sat_per_kvb': {'incremental': R, 'min_relay': M},
        'r57_sha256': sha(R57_PATH), 'r57_core_replay_sha256': sha(R57C_PATH), 'self_sha256': sha(SELF),
        'core_groups': groups, 'turn589_boundary_reproduced': turn589,
        'history_grid': grid, 'monotonicity_grid': mono, 'z3': z,
        'gap_opens_at_prior_fee_sat': fmin, 'gap_opens_at_sat_per_vb': round(fmin / 801, 2),
        'rule_text': {'R5.7-g4': RULE_G4},
        'verdict': ('UNDERQUOTED: with the log sized at the R5.7-h2 quote, R5.7 showed %d sat for a prior Core holds at '
                    '%d vB; Core refused it and first admitted %d (%d sat gap). R5.7-g4 (v_lo log) never fell below '
                    'Core need in Core, grid or Z3; its cost was %d sat on an ALL-signed prior.'
                    % (hi['n_quote_logged_sat'], hi['prior_vsize_vb'], hi['n_core_sat'], gap, over)),
        'veto_status': {
            'r57_adoption_blockers': [
                'R5.7-g2 must say which vsize a log entry holds. The quote is unsafe for the g3 term: adopt R5.7-g4 '
                '(log v_lo, upgrade to exact vsize only after txid-committed readback)',
                'Turn 592 freeze must be reopened under its own reopen clause: its replay signed every copy DEFAULT '
                'and never varied the earlier copy against its logged size'],
            'v0_4': 'unaffected: R5.4 is frozen and has no fee-bump display',
            'v0_4_open_blockers': []},
        'scope': ('Core 28 regtest, 13 Taproot key-path inputs to one output, one wallet emulating both signers via '
                  'DEFAULT/ALL sighash, policy 1,000/1,000 sat/kvB; no device and no PQ witness.'),
        'verify_cmd': VERIFY,
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS Red-Team R5.7 logged-vsize audit: Core 28 13-input sweep v_lo %d / quote %d vB; 400 sat/vB DEFAULT '
          'prior %d sat: quote-logged N=%d refused (%s), Core first admitted %d (gap %d sat); 5 sat/vB prior: N=%d '
          'both; ALL prior: v_lo N=%d vs Core %d (overquote %d); grid %d histories, quote-logged below Core %d, '
          'v_lo 0, realized 0; Z3 gap opens at %d sat (%.1f sat/vB); adopt R5.7-g4'
          % (hi['v_lo_vb'], hi['quote_vb'], hi['prior_fee_sat'], hi['n_quote_logged_sat'], reason[:40],
             hi['n_core_sat'], gap, lo['n_core_sat'], al['n_vlo_logged_sat'], al['n_core_sat'], over,
             grid['cases'], grid['below_core_need']['quote'], fmin, fmin / 801))


if __name__ == '__main__':
    main()
