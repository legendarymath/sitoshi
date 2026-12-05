#!/usr/bin/env python3
'''Red-Team audit: SIT-BIP-0102 R5.5 fee screen sized from the unsigned PSBT.

Turn 572 measured Core 28's unsigned estimate for a 13-input Taproot sweep at 801 vB. Signed with
SIGHASH_DEFAULT the transaction is 801 vB; signed with SIGHASH_ALL every Schnorr signature carries a
65th byte and the transaction is 805 vB. The R5.5-g line and Red-Team's j(m) / j(m,P) bounds (Turns 567
and 574) take vsize as an input. If a device evaluates them at the pre-sign estimate, a fee exactly at
the displayed relay floor, and the BIP125 step built from it, are both short once the larger witness is
attached.

Proposed fix R5.5-g-triple-prime: evaluate the floor, the step, the schedule and j(m,P) at
v_hi = v_est + ceil(n_var / 4), where n_var counts the extra witness bytes the signer may still add
(one per Taproot key-path input that might carry an explicit hash type), and refuse to release a
signature whose finalized vsize exceeds v_hi.

The script fails only if the harness is unsound: Core 28 disagrees with the BIP125 model, a Z3 lemma
does not hold, a signed size exceeds v_hi, or the v_hi bound overstates any case. The overstatement of
the estimate-sized screen is reported, not asserted.
Scope: standard Taproot regtest on Core 28; simulated device; PQ witnesses and physical display not measured.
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
import warnings
from decimal import Decimal
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs' / 'drafts' / 'sit_bip_0102_r55_raise_screen.py'
VERIFY = 'python3 implementation/redteam/sweep_0102_r55_presign_vsize_audit.py'
COIN = 100_000_000
N_IN = 13
DEPOSIT = 1_000_000
R_INC = 1000
M_FLOOR = 5000
WALLET = 'rtvsize'
TRIALS = [
    ('E-DEFAULT', 'estimate', 'DEFAULT'),
    ('E-ALL', 'estimate', 'ALL'),
    ('H-ALL', 'v_hi', 'ALL'),
    ('H-DEFAULT', 'v_hi', 'DEFAULT'),
]


def fail(msg):
    print('FAIL 0102 R5.5 pre-sign vsize audit: ' + str(msg)[:4000])
    sys.exit(1)


def require(cond, msg):
    if not cond:
        fail(msg)


def cdiv(a, b):
    return -(-a // b)


def sat(value):
    amount = Decimal(str(value)) * COIN
    require(amount == amount.to_integral_value(), ['fractional satoshi', value])
    return int(amount)


def btc(value):
    return format(Decimal(value) / COIN, '.8f')


def load_draft():
    spec = importlib.util.spec_from_file_location('rt_r55_draft_vsize', str(DRAFT))
    mod = importlib.util.module_from_spec(spec)
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


def schedule(D, C, fee, v, r):
    s = D.increment(r, v)
    k = D.bumps_bought(C, fee, v, r)
    return [fee + i * s for i in range(k + 1)]


def j_bound(D, C, fee, v, r, m, P):
    s = D.increment(r, v)
    k = D.bumps_bought(C, fee, v, r)
    need = cdiv(m * v, 1000)
    if P is not None:
        need = max(need, P + s)
    i0 = max(0, cdiv(need - fee, s))
    return max(0, k + 1 - i0)


def admit(held, fee, v, r, m):
    if fee < cdiv(m * v, 1000):
        return False
    return held is None or (fee > held and fee - held >= cdiv(r * v, 1000))


# ---------------------------------------------------------------- Z3 lemmas

def ceil_rel(c, x, d=1000):
    return z3.And(d * c >= x, d * (c - 1) < x)


def prove(name, constraints, expect):
    solver = z3.Solver()
    solver.set('timeout', 30000)
    solver.add(*constraints)
    res = str(solver.check())
    require(res == expect, ['z3', name, res, 'expected', expect])
    return {'name': name, 'result': res}


def z3_checks():
    I = z3.Int
    out = []
    for rate in (250, 1000, 1500, 2000, 5000):
        v, vh, c, ch = I('v'), I('vh'), I('c'), I('ch')
        held, P, fee = I('held'), I('P'), I('fee')
        base = [v >= 1, v <= vh, vh <= 4_000_000, ceil_rel(c, rate * v), ceil_rel(ch, rate * vh)]
        out.append(prove('rate %d: threshold at v_hi covers every vsize <= v_hi' % rate,
                         base + [ch < c], 'unsat'))
        out.append(prove('rate %d: entry >= P + step(v_hi) clears the BIP125 step over any held <= P' % rate,
                         base + [held <= P, fee >= P + ch, fee - held < c], 'unsat'))
    ve, va, fe, fa = I('ve'), I('va'), I('fe'), I('fa')
    out.append(prove('a fee at the estimate floor can miss the floor of a 1-vB-larger signed tx (5 sat/vB)',
                     [ve >= 1, ve <= 4_000_000, va == ve + 1, ceil_rel(fe, 5000 * ve),
                      ceil_rel(fa, 5000 * va), fe < fa], 'sat'))
    out.append(prove('Turn 572 sizes: 5 sat/vB floor is 20 sat higher at 805 vB than at 801 vB',
                     [ceil_rel(fe, 5000 * 801), ceil_rel(fa, 5000 * 805), fa - fe != 20], 'unsat'))
    w, n, q, w2, v2 = I('w'), I('n'), I('q'), I('w2'), I('v2')
    out.append(prove('v_hi = v_est + ceil(n/4) bounds a witness up to n WU longer',
                     [w >= 1, w <= 16_000_000, ceil_rel(ve, w, 4), n >= 0, n <= 100_000, ceil_rel(q, n, 4),
                      w2 >= w, w2 <= w + n, ceil_rel(v2, w2, 4), v2 > ve + q], 'unsat'))
    return out


# ---------------------------------------------------------------- random grid

def grid(D):
    rng = random.Random(575)
    st = {'cases': 0, 'fixed_over': 0, 'estimate_over': 0, 'first_estimate_over': None,
          'j_increases_with_vsize': 0, 'first_increase': None, 'bad': []}
    for _ in range(60000):
        vh = rng.randint(2, 60)
        vlo = vh - rng.randint(0, min(4, vh - 1))
        r = rng.choice((250, 1000, 1500, 2000))
        m = rng.choice((0, 250, 1000, 5000))
        hist = rng.sample(range(0, 500), rng.randint(0, 3))
        fee = rng.randint(0, 500)
        C = fee + rng.randint(0, 300)
        held = None
        for f in hist:
            if admit(held, f, rng.randint(vlo, vh), r, m):
                held = f
        P = max(hist) if hist else None
        st['cases'] += 1
        # fixed screen: schedule and thresholds at v_hi; every broadcast at any size in [vlo, vh]
        h, core = held, 0
        for f in schedule(D, C, fee, vh, r):
            if admit(h, f, rng.randint(vlo, vh), r, m):
                h, core = f, core + 1
        jf = j_bound(D, C, fee, vh, r, m, P)
        if jf > core:
            st['fixed_over'] += 1
            st['bad'].append([vh, vlo, r, m, hist, fee, C, core, jf])
        # estimate screen: computed at vlo, every broadcast actually at vh
        h, core_e = held, 0
        for f in schedule(D, C, fee, vlo, r):
            if admit(h, f, vh, r, m):
                h, core_e = f, core_e + 1
        je = j_bound(D, C, fee, vlo, r, m, P)
        if je > core_e:
            st['estimate_over'] += 1
            if st['first_estimate_over'] is None:
                st['first_estimate_over'] = {'v_screen': vlo, 'v_signed': vh, 'rate': r, 'floor_rate': m,
                                             'history': hist, 'fee': fee, 'ceiling': C, 'core': core_e,
                                             'j_estimate': je}
        if vlo < vh:
            a = j_bound(D, C, fee, vlo, r, m, None)
            b = j_bound(D, C, fee, vlo + 1, r, m, None)
            if b > a:
                st['j_increases_with_vsize'] += 1
                if st['first_increase'] is None:
                    st['first_increase'] = {'v': vlo, 'rate': r, 'floor_rate': m, 'fee': fee, 'ceiling': C,
                                            'j_v': a, 'j_v_plus_1': b}
    st['bad'] = st['bad'][:5]
    return st


# ---------------------------------------------------------------- Core 28

def binary(name):
    found = shutil.which(name)
    if found:
        return found
    for root in (Path('/opt'), Path('/root'), Path('/workspace'), Path('/usr/local'), Path('/tmp')):
        for path in sorted(root.glob('bitcoin*/bin/' + name)):
            if os.access(path, os.X_OK):
                return str(path)
    raise FileNotFoundError(name)


class Node:
    def __init__(self, datadir):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        base = ['-regtest', '-datadir=' + datadir, '-rpcport=' + str(port)]
        self.cli = [binary('bitcoin-cli'), *base, '-rpcclienttimeout=30']
        self.proc = subprocess.Popen([binary('bitcoind'), *base, '-server=1', '-listen=0', '-connect=0',
                                      '-dnsseed=0', '-discover=0', '-persistmempool=0', '-printtoconsole=0',
                                      '-minrelaytxfee=' + btc(M_FLOOR), '-incrementalrelayfee=' + btc(R_INC),
                                      '-fallbackfee=0.00010000'])

    def call(self, method, *args, wallet=False, wait=False):
        cmd = list(self.cli)
        if wait:
            cmd += ['-rpcwait', '-rpcwaittimeout=30']
        if wallet:
            cmd.append('-rpcwallet=' + WALLET)
        params = [a if isinstance(a, str) else json.dumps(a) for a in args]
        return subprocess.run([*cmd, method, *params], capture_output=True, text=True, timeout=60)

    def rpc(self, method, *args, **kw):
        res = self.call(method, *args, **kw)
        if res.returncode:
            raise RuntimeError('%s failed: %s' % (method, res.stderr.strip()))
        out = res.stdout.strip()
        try:
            return json.loads(out, parse_float=Decimal)
        except json.JSONDecodeError:
            return out

    def close(self):
        if self.proc.poll() is None:
            try:
                self.call('stop')
                self.proc.wait(timeout=20)
            except Exception:
                pass
            if self.proc.poll() is None:
                self.proc.kill()
                self.proc.wait()


def fund(node, sets):
    node.rpc('createwallet', WALLET)
    miner = node.rpc('getnewaddress', '', 'bech32m', wallet=True)
    node.rpc('generatetoaddress', 101, miner)
    deposits = {node.rpc('getnewaddress', '', 'bech32m', wallet=True): btc(DEPOSIT) for _ in range(N_IN * sets)}
    funding = node.rpc('sendmany', '', deposits, wallet=True)
    node.rpc('generatetoaddress', 1, miner)
    raw = node.rpc('gettransaction', funding, wallet=True)['hex']
    outs = node.rpc('decoderawtransaction', raw)['vout']
    vouts = sorted(o['n'] for o in outs
                   if o['scriptPubKey'].get('address') in deposits and sat(o['value']) == DEPOSIT)
    require(len(vouts) == N_IN * sets, ['funding outputs', len(vouts)])
    groups = []
    for i in range(sets):
        group = [{'txid': funding, 'vout': n, 'sequence': 4294967293} for n in vouts[i * N_IN:(i + 1) * N_IN]]
        for coin in group:
            info = node.rpc('gettxout', funding, coin['vout'])
            require(info['scriptPubKey']['type'] == 'witness_v1_taproot' and info['confirmations'] >= 1,
                    ['prevout', coin['vout']])
        groups.append(group)
    return funding, groups


def build(node, inputs, dest, fee):
    blank = node.rpc('createpsbt', inputs, [{dest: btc(N_IN * DEPOSIT - fee)}])
    return node.rpc('walletprocesspsbt', blank, False, 'DEFAULT', True, False, wallet=True)['psbt']


def sign(node, psbt, mode, fee):
    signed = node.rpc('walletprocesspsbt', psbt, True, mode, True, False, wallet=True)
    final = node.rpc('finalizepsbt', signed['psbt'])
    require(final['complete'], [mode, fee, 'incomplete'])
    tx = node.rpc('decoderawtransaction', final['hex'])
    widths = {len(bytes.fromhex(vin['txinwitness'][0])) for vin in tx['vin']}
    require(len(tx['vin']) == N_IN and widths == {64 if mode == 'DEFAULT' else 65},
            [mode, 'witness widths', sorted(widths)])
    require(N_IN * DEPOSIT - sum(sat(o['value']) for o in tx['vout']) == fee, [mode, 'fee', fee])
    return {'mode': mode, 'fee_sat': fee, 'txid': tx['txid'], 'wtxid': tx['hash'], 'hex': final['hex'],
            'vsize': tx['vsize'], 'weight': tx['weight']}


def run(node, D):
    info = node.rpc('getnetworkinfo', wait=True)
    require(280000 <= info['version'] < 290000, ['not Core 28', info.get('subversion')])
    require(node.rpc('getblockchaininfo')['chain'] == 'regtest', 'regtest required')
    require((sat(info['relayfee']), sat(info['incrementalfee'])) == (M_FLOOR, R_INC),
            ['policy', str(info['relayfee']), str(info['incrementalfee'])])
    funding, groups = fund(node, len(TRIALS) + 1)
    probe_dest = node.rpc('getnewaddress', '', 'bech32m', wallet=True)
    probe = build(node, groups[-1], probe_dest, 20_000)
    est = node.rpc('analyzepsbt', probe).get('estimated_vsize')
    size = {mode: sign(node, probe, mode, 20_000) for mode in ('DEFAULT', 'ALL')}
    require(size['ALL']['weight'] - size['DEFAULT']['weight'] == N_IN, 'ALL minus DEFAULT witness delta')
    v_est = est if isinstance(est, int) and est > 0 else size['DEFAULT']['vsize']
    v_hi = v_est + cdiv(N_IN, 4)
    require(size['ALL']['vsize'] <= v_hi and size['DEFAULT']['vsize'] <= v_hi,
            ['v_hi broken', v_est, v_hi, size['DEFAULT']['vsize'], size['ALL']['vsize']])
    screens = {}
    for kind, v in (('estimate', v_est), ('v_hi', v_hi)):
        fee0 = cdiv(M_FLOOR * v, 1000)
        step = D.increment(R_INC, v)
        C = fee0 + 2 * step
        sched = schedule(D, C, fee0, v, R_INC)
        require(len(sched) == 3, ['schedule length', kind, sched])
        screens[kind] = {'vsize': v, 'first_fee_sat': fee0, 'step_sat': step, 'ceiling_sat': C,
                         'fees_sat': sched, 'shown_j': j_bound(D, C, fee0, v, R_INC, M_FLOOR, None)}
    rows = []
    for (tid, kind, mode), inputs in zip(TRIALS, groups):
        sc = screens[kind]
        dest = node.rpc('getnewaddress', '', 'bech32m', wallet=True)
        txs = [sign(node, build(node, inputs, dest, f), mode, f) for f in sc['fees_sat']]
        require(all(t['vsize'] == size[mode]['vsize'] for t in txs), ['vsize drift', tid])
        versions = {t['txid'] for t in txs}
        require(len(versions) == len(txs), ['duplicate txids', tid])
        held, held_txid, log = None, None, []
        for t in txs:
            res = node.call('sendrawtransaction', t['hex'])
            ok = res.returncode == 0
            model = admit(held, t['fee_sat'], t['vsize'], R_INC, M_FLOOR)
            err = res.stderr.strip().splitlines()
            require(ok == model, ['Core disagrees with BIP125 model', tid, t['fee_sat'], held, ok, err[-1:]])
            if ok:
                held, held_txid = t['fee_sat'], t['txid']
            pool = set(node.rpc('getrawmempool'))
            require(pool & versions == (set() if held_txid is None else {held_txid}), ['mempool contents', tid])
            log.append({'fee_sat': t['fee_sat'], 'admitted': ok, 'reason': None if ok else (err[-1] if err else '')})
        core = sum(1 for x in log if x['admitted'])
        if kind == 'v_hi':
            require(sc['shown_j'] <= core, ['v_hi bound overstated on Core', tid, sc['shown_j'], core])
        rows.append({'trial': tid, 'screen': kind, 'signing_mode': mode, 'screen_vsize': sc['vsize'],
                     'signed_vsize': txs[0]['vsize'], 'fees_sat': sc['fees_sat'], 'submissions': log,
                     'shown_j': sc['shown_j'], 'core_accepted': core,
                     'signed_first_fee_relays': log[0]['admitted'], 'txids': [t['txid'] for t in txs]})
    return {'subversion': info['subversion'], 'funding_txid': funding, 'estimated_vsize_core': est,
            'v_est': v_est, 'v_hi': v_hi,
            'probe_vsize': {k: size[k]['vsize'] for k in size}, 'probe_weight': {k: size[k]['weight'] for k in size},
            'screens': screens, 'trials': rows, 'regtest_tip': node.rpc('getbestblockhash')}


def main():
    D = load_draft()
    pins = (D.increment(1000, 1597), D.increment(1500, 1597), D.bumps_bought(4000, 2400, 1597, 1000))
    require(pins == (1597, 2396, 1), ['draft constants', pins])
    require(D.increment(R_INC, 801) == 801 and D.increment(R_INC, 805) == 805, 'draft increment at 801/805 vB')
    proofs = z3_checks()
    g = grid(D)
    require(g['fixed_over'] == 0, ['grid: v_hi bound overstated', g])
    with tempfile.TemporaryDirectory(prefix='sitoshi-rt-vsize-') as directory:
        node = Node(directory)
        try:
            core = run(node, D)
        finally:
            node.close()
    over = [r['trial'] for r in core['trials'] if r['shown_j'] > r['core_accepted']]
    if over:
        verdict = ('OVERSTATED: a screen sized at the %d-vB pre-sign estimate shows more relayable fees than Core 28 '
                   'admits in %s; the v_hi=%d screen never overstated (%d Core trials, %d grid cases)'
                   % (core['v_est'], ','.join(over), core['v_hi'], len(core['trials']), g['cases']))
        blockers = ['R5.5 display quantities (floor, step, schedule, j(m,P)) must be evaluated at '
                    'v_hi = v_est + ceil(n_var/4), and the device must refuse to release a signature whose '
                    'finalized vsize exceeds v_hi (R5.5-g-triple-prime) before R5.5 moves to ADOPTED']
    else:
        verdict = 'NO OVERSTATEMENT: estimate-sized screen matched Core in all %d trials' % len(core['trials'])
        blockers = []
    report = {
        'schema': 'sitoshi/redteam/sweep-0102-r55-presign-vsize/1',
        'target': 'SIT-BIP-0102 R5.5-g (Turn 557) with Red-Team j(m) and j(m,P) (Turns 567, 574) '
                  'evaluated at the unsigned PSBT size (Turn 572)',
        'draft_sha256': hashlib.sha256(DRAFT.read_bytes()).hexdigest(),
        'policy': {'min_relay_sat_per_kvb': M_FLOOR, 'incremental_sat_per_kvb': R_INC},
        'z3': proofs, 'grid': g, 'core': core, 'overstated_trials': over, 'verdict': verdict,
        'veto_status': {'r55_adoption_blockers': blockers,
                        'v0_4': 'unaffected: R5.4 is frozen and has no R5.5-g display',
                        'v0_4_open_blockers': []},
        'scope': 'Core 28 regtest, 13-input standard Taproot key-path sweeps signed with DEFAULT and ALL; '
                 'simulated device; PQ witnesses and physical display not measured.',
        'verify_cmd': VERIFY,
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS 0102 R5.5 pre-sign vsize audit: Z3 %d checks; grid %d cases, v_hi bound overstated 0, '
          'estimate bound overstated %d; %d Core 28 trials; %s'
          % (len(proofs), g['cases'], g['estimate_over'], len(core['trials']), verdict))


if __name__ == '__main__':
    main()
