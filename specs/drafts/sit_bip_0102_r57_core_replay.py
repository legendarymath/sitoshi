#!/usr/bin/env python3
'''SIT-BIP-0102 R5.7 Core 28 replay and v0.5 display freeze.

Turn 585 drafted R5.7-g2: the device computes the fee a replacement needs from its sealed release log,
N = max(F, W + s, max over entries of floor(fee*V/vsize) + 1), where W is the largest fee-plus-child-fee sum
over earlier copies with disjoint inputs. Its partial-input, child and size-change rules were model-only.
This file replays them on Bitcoin Core 28 regtest.

Core 28 compares feerates as CFeeRate(fee, vsize), which truncates to whole sat/kvB before the strict
comparison. If so, R5.7-g2's exact-rational feerate term can quote 1 sat less than Core requires when that
term binds. Candidate R5.7-g3 replaces it with ceil((floor(1000*fee/vsize) + 1) * V / 1000).

Four groups of three confirmed 1,000,000-sat Taproot deposits, each with its own history:
  control   one earlier copy of the same shape as the replacement   (R5.7 equals Red-Team j(m,P))
  disjoint  two earlier copies spending {0} and {1, 2}              (fee sum over both copies)
  child     one earlier copy plus a 3,330-sat child on its change   (descendant fees)
  rate      one smaller, higher-feerate earlier copy                (feerate term binds)
Each replacement (3 inputs, 10 x 100,000-sat outputs plus change) is submitted in ascending order at the
Red-Team threshold max(F, P + s), at R5.7-g2 N2 - 1 and N2, and at R5.7-g3 N3 - 1 and N3.
Exit 0 only if Core agrees with one mempool model (truncating or exact feerates) on every submission,
the first admitted fee in every group is that model's N with N - 1 refused, Red-Team's threshold is
refused in the disjoint and child groups, and the integer grid confirms the g3 term is the exact threshold.
Scope: standard Taproot key-path fixture, incremental and relay floor 1,000 sat/kvB, no device, no PQ
witness. The R5 ML-DSA witness is fixed-length (R5.7-h2), so only vsize enters these rules.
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

HERE = Path(__file__).resolve().parent
SELF = Path(__file__).resolve()
R57_PATH = HERE / 'sit_bip_0102_r57_release_log_screen.py'
VERIFY = 'python3 specs/drafts/sit_bip_0102_r57_core_replay.py'
R = 1000
M = 1000
COIN = 100_000_000
DEPOSIT = 1_000_000
RECV = 100_000
CHILD_FEE = 3330
N_RECV = 10
WALLET = 'arch57'
GROUPS = ('control', 'disjoint', 'child', 'rate')

RULE_G3 = ('R5.7-g3 (display only): replaces the feerate term of R5.7-g2. For each release-log entry with fee e '
           'and vsize v, q = floor(1000*e/v) and the term is ceil((q + 1)*V/1000): the smallest fee whose '
           'feerate, truncated to whole sat/kvB as Core 28 CFeeRate does, is strictly above the entry. W, the '
           'relay floor, the seal and the outside-output flag of R5.7-g2 are unchanged.')


def fail(msg):
    print('FAIL SIT-BIP-0102 R5.7 Core replay: ' + str(msg)[:4000])
    sys.exit(1)


def cdiv(a, b):
    return -(-a // b)


def step(v):
    return cdiv(R * v, 1000)


def relay_floor(v):
    return cdiv(M * v, 1000)


def rate_g2(V, fee, vs):
    return fee * V // vs + 1


def rate_g3(V, fee, vs):
    return cdiv((fee * 1000 // vs + 1) * V, 1000)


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


def sats(value):
    amount = Decimal(str(value)) * COIN
    if amount != amount.to_integral_value():
        fail(['amount', value])
    return int(amount)


def btc(sat):
    return format(Decimal(sat) / COIN, '.8f')


def rate_grid():
    st = {'exhaustive_cases': 0, 'random_cases': 0, 'not_threshold': 0, 'g3_below_g2': 0, 'g3_above_g2': 0}

    def check(V, fo, vo):
        q = fo * 1000 // vo
        t = rate_g3(V, fo, vo)
        if not (t * 1000 // V > q and (t - 1) * 1000 // V <= q):
            st['not_threshold'] += 1
        g2 = rate_g2(V, fo, vo)
        if t < g2:
            st['g3_below_g2'] += 1
        elif t > g2:
            st['g3_above_g2'] += 1

    for V in range(1, 61):
        for vo in range(1, 61):
            for fo in range(0, 241):
                check(V, fo, vo)
                st['exhaustive_cases'] += 1
    rng = random.Random(586)
    for _ in range(100000):
        check(rng.randint(1, 400000), rng.randint(0, 10 ** 7), rng.randint(1, 400000))
        st['random_cases'] += 1
    return st


def binary(name):
    found = shutil.which(name)
    if found:
        return found
    for root in (Path('/opt'), Path('/workspace'), Path('/tmp'), Path('/usr/local')):
        for path in sorted(root.glob('bitcoin*/bin/' + name)):
            if os.access(path, os.X_OK):
                return str(path)
    raise FileNotFoundError(name)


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


class Fixture:
    def __init__(self, node):
        self.node = node

    def addr(self):
        return self.node.raw('getnewaddress', '', 'bech32m', wallet=True)

    def build(self, coins, n_recv, fee, recv, change):
        total = sum(c['sat'] for c in coins)
        amount = total - n_recv * RECV - fee
        if fee <= 0 or amount < 1000:
            fail(['build bounds', fee, amount])
        outs = {a: btc(RECV) for a in recv[:n_recv]}
        outs[change] = btc(amount)
        ins = [{'txid': c['txid'], 'vout': c['vout'], 'sequence': 4294967293} for c in coins]
        unsigned = self.node.raw('createrawtransaction', json.dumps(ins), json.dumps(outs))
        prev = [{'txid': c['txid'], 'vout': c['vout'], 'scriptPubKey': c['spk'], 'amount': btc(c['sat'])}
                for c in coins]
        signed = self.node.obj('signrawtransactionwithwallet', unsigned, json.dumps(prev), wallet=True)
        if not signed.get('complete'):
            fail(['signing incomplete', signed.get('errors')])
        tx = self.node.obj('decoderawtransaction', signed['hex'])
        if total - sum(sats(o['value']) for o in tx['vout']) != fee:
            fail(['fee mismatch', fee])
        cv = [o for o in tx['vout'] if o['scriptPubKey'].get('address') == change]
        if len(cv) != 1:
            fail('change output')
        o = cv[0]
        return {'txid': tx['txid'], 'hex': signed['hex'], 'vsize': int(tx['vsize']), 'fee': fee,
                'inputs': frozenset('%s:%d' % (c['txid'], c['vout']) for c in coins),
                'change': {'txid': tx['txid'], 'vout': int(o['n']), 'spk': o['scriptPubKey']['hex'],
                           'sat': sats(o['value'])}}


class Model:
    '''Core 28 admission for transactions spending one group's sweep outpoints.'''

    def __init__(self, truncated):
        self.truncated = truncated
        self.held = {}

    def check(self, fee, vsize, inputs):
        if fee < relay_floor(vsize):
            return False, 'relay floor'
        conf = [t for t in self.held.values() if t['inputs'] & inputs]
        for t in conf:
            if self.truncated:
                worse = fee * 1000 // vsize <= t['fee'] * 1000 // t['vsize']
            else:
                worse = fee * t['vsize'] <= t['fee'] * vsize
            if worse:
                return False, 'feerate not above a direct conflict'
        if conf:
            total = sum(t['fee'] + sum(t['desc']) for t in conf)
            if fee - total < step(vsize):
                return False, 'increase below incremental relay over conflicts and descendants'
        return True, None

    def add(self, tx):
        for k in [k for k, t in self.held.items() if t['inputs'] & tx['inputs']]:
            del self.held[k]
        self.held[tx['txid']] = {'fee': tx['fee'], 'vsize': tx['vsize'], 'inputs': tx['inputs'], 'desc': []}

    def child(self, pid, fee):
        self.held[pid]['desc'].append(fee)

    def entries(self):
        return [(t['inputs'], t['fee'], t['vsize'], sum(t['desc'])) for t in self.held.values()]


def submit(node, tx):
    res = node.call('sendrawtransaction', tx['hex'], check=False)
    err = res.stderr.strip().splitlines()
    return res.returncode == 0, (err[-1] if err else '')


def run_group(fx, name, coins, recv, draft, tally):
    node = fx.node
    chg = fx.addr()
    tr, ex = Model(True), Model(False)
    V = fx.build(coins, N_RECV, 5000, recv, chg)['vsize']

    def at_rate(cs, n):
        p = fx.build(cs, n, 1000, recv, chg)
        t = fx.build(cs, n, cdiv(11 * p['vsize'], 10), recv, chg)
        if t['vsize'] != p['vsize']:
            fail(['vsize drift', name])
        return t

    hist, children = [], []
    if name == 'control':
        hist.append(at_rate(coins, N_RECV))
    elif name == 'disjoint':
        hist.append(at_rate(coins[:1], 1))
        hist.append(at_rate(coins[1:], 1))
    elif name == 'child':
        c = at_rate(coins, 1)
        hist.append(c)
        children.append((c['txid'], c['change']))
    else:
        p = fx.build(coins, 1, 1000, recv, chg)
        vs = p['vsize']
        pick = None
        for f in range(cdiv(11 * vs, 10), 40 * vs):
            g2 = draft.need_bound(V, R, M, [(p['inputs'], f, vs, 0)])
            if rate_g3(V, f, vs) > g2:
                pick = f
                break
        if pick is None:
            fail('rate group: no fee where the g3 term exceeds R5.7-g2')
        hist.append(fx.build(coins, 1, pick, recv, chg))

    rows = []
    for t in hist:
        if not (tr.check(t['fee'], t['vsize'], t['inputs'])[0] and ex.check(t['fee'], t['vsize'], t['inputs'])[0]):
            fail(['history model refusal', name])
        ok, err = submit(node, t)
        if not ok:
            fail(['history refused by Core', name, t['fee'], t['vsize'], err])
        tr.add(t)
        ex.add(t)
        rows.append({'role': 'earlier copy', 'txid': t['txid'], 'fee_sat': t['fee'], 'vsize': t['vsize'],
                     'sweep_inputs': len(t['inputs'])})
    for pid, coin in children:
        node.call('syncwithvalidationinterfacequeue', check=False)
        kid = fx.build([coin], 0, CHILD_FEE, recv, fx.addr())
        ok, err = submit(node, kid)
        if not ok:
            fail(['child refused by Core', name, err])
        tr.child(pid, kid['fee'])
        ex.child(pid, kid['fee'])
        rows.append({'role': 'device-signed child of the earlier copy', 'txid': kid['txid'],
                     'fee_sat': kid['fee'], 'vsize': kid['vsize']})
    pool = set(node.obj('getrawmempool'))
    if not {r['txid'] for r in rows} <= pool:
        fail(['history not in mempool', name])

    entries = tr.entries()
    F, s = relay_floor(V), step(V)
    P = max(e[1] for e in entries)
    n_rt = max(F, P + s)
    n_g2 = draft.need_bound(V, R, M, entries)
    n_g3 = max(n_g2, max(rate_g3(V, e[1], e[2]) for e in entries))
    names = (('redteam_max_F_P_plus_s', n_rt), ('r57_g2_minus_1', n_g2 - 1), ('r57_g2', n_g2),
             ('r57_g3_minus_1', n_g3 - 1), ('r57_g3', n_g3))
    trials, admitted = [], None
    for fee in sorted({v for _, v in names}):
        tx = fx.build(coins, N_RECV, fee, recv, chg)
        if tx['vsize'] != V:
            fail(['replacement vsize drift', name, tx['vsize'], V])
        p_tr, why_tr = tr.check(fee, V, tx['inputs'])
        p_ex, why_ex = ex.check(fee, V, tx['inputs'])
        ok, err = submit(node, tx)
        tally['submissions'] += 1
        tally['truncated_match'] += int(ok == p_tr)
        tally['exact_match'] += int(ok == p_ex)
        tally['discriminating'] += int(p_tr != p_ex)
        trials.append({'fee_sat': fee, 'labels': [k for k, v in names if v == fee], 'core_admitted': ok,
                       'core_reason': None if ok else err, 'truncated_model': p_tr, 'truncated_reason': why_tr,
                       'exact_model': p_ex, 'exact_reason': why_ex})
        if ok:
            tr.add(tx)
            ex.add(tx)
            admitted = fee
            break
    if admitted is None:
        fail(['no replacement admitted', name, trials])
    refused = {t['fee_sat'] for t in trials if not t['core_admitted']}
    return {'replacement_vsize': V, 'relay_floor_sat': F, 'increment_sat': s, 'history': rows,
            'P_highest_released_fee_sat': P, 'n_redteam_sat': n_rt, 'n_g2_sat': n_g2, 'n_g3_sat': n_g3,
            'first_admitted_fee_sat': admitted, 'refused_fees_sat': sorted(refused),
            'redteam_threshold_refused': n_rt in refused, 'trials': trials}


def main():
    t0 = time.time()
    if not R57_PATH.exists():
        fail('missing ' + str(R57_PATH))
    draft = load('arch_r57_core_draft', R57_PATH)
    grid = rate_grid()
    if grid['not_threshold'] or grid['g3_below_g2'] or not grid['g3_above_g2']:
        fail(['rate grid', grid])
    tally = {'submissions': 0, 'truncated_match': 0, 'exact_match': 0, 'discriminating': 0}
    with tempfile.TemporaryDirectory(prefix='sitoshi-r57-core-') as d:
        node = Node(d)
        with node.session():
            info = node.obj('getnetworkinfo')
            mp = node.obj('getmempoolinfo')
            if not (280000 <= info['version'] < 290000):
                fail(['not Core 28', info['subversion']])
            policy = (sats(info['relayfee']), sats(info['incrementalfee']), sats(mp['mempoolminfee']))
            if policy != (M, R, M):
                fail(['policy', policy])
            fx = Fixture(node)
            node.raw('createwallet', WALLET)
            miner = fx.addr()
            node.raw('generatetoaddress', 101, miner)
            dep = [fx.addr() for _ in range(3 * len(GROUPS))]
            funding = node.raw('sendmany', '', json.dumps({a: btc(DEPOSIT) for a in dep}), wallet=True)
            node.raw('generatetoaddress', 1, miner)
            utx = node.obj('listunspent', 1, 9999999, json.dumps(dep), wallet=True)
            by_addr = {u['address']: u for u in utx if u['txid'] == funding}
            if len(by_addr) != len(dep) or any(sats(u['amount']) != DEPOSIT for u in by_addr.values()):
                fail('funding coins')
            coins = [{'txid': by_addr[a]['txid'], 'vout': int(by_addr[a]['vout']),
                      'spk': by_addr[a]['scriptPubKey'], 'sat': DEPOSIT} for a in dep]
            recv = [fx.addr() for _ in range(N_RECV)]
            groups = {}
            for i, name in enumerate(GROUPS):
                groups[name] = run_group(fx, name, coins[3 * i:3 * i + 3], recv, draft, tally)
            version = info['subversion']
    n = tally['submissions']
    if tally['truncated_match'] == n:
        core_model = 'truncated'
    elif tally['exact_match'] == n:
        core_model = 'exact'
    else:
        fail(['Core matched neither mempool model', tally, groups])
    if not tally['discriminating']:
        fail(['no submission separated the two feerate models', tally])
    key = 'n_g3_sat' if core_model == 'truncated' else 'n_g2_sat'
    bad = []
    for name, g in groups.items():
        if g['first_admitted_fee_sat'] != g[key] or (g[key] - 1) not in g['refused_fees_sat']:
            bad.append(['boundary', name, g['first_admitted_fee_sat'], g[key], g['refused_fees_sat']])
    c, dj, ch, rt = groups['control'], groups['disjoint'], groups['child'], groups['rate']
    if not (c['n_redteam_sat'] == c['n_g2_sat'] == c['n_g3_sat']):
        bad.append(['control: R5.7 should equal Red-Team j(m,P)', c['n_redteam_sat'], c['n_g2_sat'], c['n_g3_sat']])
    for name, g in (('disjoint', dj), ('child', ch)):
        if not g['redteam_threshold_refused'] or g['n_redteam_sat'] >= g[key]:
            bad.append([name + ': Red-Team threshold should be refused', g['n_redteam_sat'], g[key]])
    child_need = ch['history'][0]['fee_sat'] + CHILD_FEE + ch['increment_sat']
    if ch[key] != child_need:
        bad.append(['child: N should be copy fee + 3,330 + s', ch[key], child_need])
    if not rt['n_g2_sat'] < rt['n_g3_sat']:
        bad.append(['rate: g3 should exceed g2', rt['n_g2_sat'], rt['n_g3_sat']])
    if bad:
        fail(json.dumps(bad, default=str))
    if core_model == 'truncated':
        verdict = ('Core 28 matched the truncating model on %d/%d submissions; R5.7-g2 quoted %d sat where Core '
                   'required %d in the rate group; adopt R5.7-g3' % (n, n, rt['n_g2_sat'], rt['n_g3_sat']))
        frozen = ['R5.5-f', 'R5.6-i', 'R5.7-g2 with the R5.7-g3 feerate term', 'R5.7-h2']
    else:
        verdict = ('Core 28 matched the exact-feerate model on %d/%d submissions; R5.7-g2 is exact as written; '
                   'R5.7-g3 is not needed' % (n, n))
        frozen = ['R5.5-f', 'R5.6-i', 'R5.7-g2', 'R5.7-h2']
    report = {
        'schema': 'sitoshi/sit-bip-0102-r57-core-replay/1',
        'core': version, 'policy_sat_per_kvb': {'incremental': R, 'min_relay': M},
        'r57_sha256': sha(R57_PATH), 'self_sha256': sha(SELF),
        'rate_grid': grid, 'tally': tally, 'core_feerate_model': core_model,
        'groups': groups,
        'rule_text': {'R5.7-g3': RULE_G3} if core_model == 'truncated' else {},
        'verdict': verdict,
        'freeze': {'frozen_for_v0.5': frozen,
                   'loop_closed': ('0102 display revisions R5.5-g (Turn 557) through this replay; under '
                                   'directive 9 no further display-line revision before v0.5 unless the '
                                   'reopen clause fires'),
                   'remaining_before_adoption': ['Red-Team independent replay of the frozen display rules'],
                   'v0_4': 'R5.4 unchanged and ADOPTED'},
        'reopen_clause': ('Reopen if Core 28 disagrees with the chosen mempool model on any submission, if any '
                          'group admits a fee below the frozen N, or if Red-Team finds a released history '
                          'whose displayed count exceeds what Core admits without the outside-output flag.'),
        'scope': ('Core 28 regtest, standard Taproot key-path fixture, DEFAULT signatures, policy 1,000/1,000 '
                  'sat/kvB; no device and no PQ witness.'),
        'verify_cmd': VERIFY,
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS SIT-BIP-0102 R5.7 Core 28 replay: %d submissions, Core matched the %s model on all; control N=%d '
          '(= Red-Team); disjoint N=%d vs Red-Team %d refused; child N=%d = copy + 3,330 + s, Red-Team %d refused; '
          'rate g2=%d g3=%d, first admitted %d; g3 term exact on %d+%d integer cases; display frozen for v0.5'
          % (n, core_model, c[key], dj[key], dj['n_redteam_sat'], ch[key], ch['n_redteam_sat'],
             rt['n_g2_sat'], rt['n_g3_sat'], rt['first_admitted_fee_sat'], grid['exhaustive_cases'],
             grid['random_cases']))


if __name__ == '__main__':
    main()
