#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0102 R5.7-g4o-sigma and Turn 716's sigma-m: an unconfirmed child of the original.

Turn 716's lemma L1 bounds a congested peer's mempoolminfee by max(minrelay, q + incr), where q is the original
sweep's own feerate. Its proof assumes the original has no descendants. Core 28 trims by descendant score, the
larger of a transaction's own feerate and its feerate with descendants, so a high-fee child (a CPFP by the wallet,
a recipient or a co-signer) keeps a low-feerate original in a trimmed mempool while the floor rises above q + incr.
BIP125 rule 3 also makes the replacement pay the child's fee. Neither term is visible to an offline signer.

  D1  Core 28 regtest, -maxmempool=5, default relay. Four 1,500-output fillers at 8 sat/vB, a 2-input Taproot
      original at 2 sat/vB and a 1-in-1-out child that lifts the package to 10 sat/vB. getmempoolentry must report
      descendantcount 2 and the exact descendant fees and size.
  D2  Uncongested (floor 1,000 sat/kvB): for a same-size (2 -> 2) and a grown (2 -> 6) replacement, find Core's
      minimum to 1 sat; it must equal max(minrelay*V, minfee*V, Dfee + incr*V, (q+1)*V), each rounded up.
  D3  Add 30 sat/vB fillers until the peer trims. Require a low filler evicted, the original and its child kept,
      mempoolminfee > q + incr (L1 broken) and mempoolminfee <= max(minrelay, max(q, q_d) + incr) (L1', q_d the
      truncated descendant feerate). Repeat D2 at the raised floor.
  D4  On all 4 rows frozen sigma (SHA-256 pinned) and sigma-m must be refused; sigma-m plus the rule-3 term must be
      refused on the congested grown row; sigma-d must be admitted on all 4. sigma-d fed an underreported readback
      (no descendants) must equal sigma-m and be refused.
  D5  Integer grid: sigma-d never below Core for any floor L1' allows; sigma-d == sigma-m without descendants;
      sigma-m and sigma-m+rule3 fall below Core at some L1' floor.
sigma-d: s = max(q, floor(1000*Dfee/Dsize)); need = max(ceil(max(1000,i)*V/1000), Dfee + ceil(i*V/1000),
ceil((q+1)*V/1000), ceil((s+i)*V/1000)), with (Dfee, Dsize) from the coordinator's getmempoolentry readback.
Fee display only: an underquote delays the bump and loses no funds; an overreported readback overpays, so the
descendant component must be displayed separately under the R5.4 absolute cap. prioritisetransaction is out of
scope. Consensus, R5.4 (v0.4), R8 and R9.1 are unaffected.
'''
import hashlib
import importlib.util
import json
import os
import secrets
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from base64 import b64encode
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[2]
SIGMA = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_v05_freeze.py'
SIGMA_SHA = '2f1ceae9558c613d841d0f2f81d1ba98806ef089d220b93c8d4b5378bc17d03e'
VERIFY = 'python3 implementation/redteam/sweep_0102_r57_sigma_descendant_floor_audit.py'
LABEL_FILES = ('specs/drafts/sit_bip_v05_rule_text.py', 'specs/drafts/sit_bip_v05_architect_handoff_r7.py', SIGMA,
               'specs/drafts/sit_bip_0102_r57_g4o_sigma_ws_v06_freeze.py')
LABEL_TERMS = ('descendant', 'cpfp', 'unconfirmed child', 'descendantsize')
COIN = 100_000_000
UTXO_BTC = 0.5
UTXO_SAT = 50_000_000
LOW_RATE = 8
ORIG_KVB = 2000
PKG_KVB = 10000
HIGH_RATE = 30
N_OUT = 1500
OUT_BTC = 0.0001
N_LOW = 4
MAX_HIGH = 150
SHARED = 2
GROW = 6
T0 = time.monotonic()


def fail(msg):
    print('FAIL ' + json.dumps(msg, default=str)[:2000])
    sys.exit(1)


def require(cond, msg):
    if not cond:
        fail(msg)


def cdiv(a, b):
    return -(-a // b)


def sats(x):
    return int(round(float(x) * COIN))


def sigma_m(F, v, V, i):
    '''Turn 716 fix: sigma-i terms plus the L1 floor term ceil((q + i) * V / 1000).'''
    q = (1000 * F) // v
    mr = max(1000, i)
    return max(cdiv(mr * V, 1000), F + cdiv(i * V, 1000), cdiv((q + 1) * V, 1000), cdiv((q + i) * V, 1000))


def sigma_d(F, v, V, dfee, dsize, i):
    '''Counter-design: rule 3 over all conflicts and the L1' floor term from the descendant readback.'''
    q = (1000 * F) // v
    s = max(q, (1000 * dfee) // dsize)
    mr = max(1000, i)
    return max(cdiv(mr * V, 1000), dfee + cdiv(i * V, 1000), cdiv((q + 1) * V, 1000), cdiv((s + i) * V, 1000))


def core_model(F, v, V, dfee, incr, minrelay, minfee):
    '''Core 28 single-conflict replacement minimum with descendants and a mempool floor (sat/kvB).'''
    q = (1000 * F) // v
    return max(cdiv(minrelay * V, 1000), cdiv(minfee * V, 1000), dfee + cdiv(incr * V, 1000),
               cdiv((q + 1) * V, 1000))


def load_sigma():
    path = ROOT / SIGMA
    require(path.is_file(), 'missing ' + SIGMA)
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    require(digest == SIGMA_SHA, ['sigma file differs from the Turn 687 pin', digest])
    spec = importlib.util.spec_from_file_location('sigma_v05', path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    for name in ('need', 'display'):
        require(callable(getattr(mod, name, None)), 'sigma lacks ' + name)
    return mod


def cs(n):
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return bytes([0xfd]) + n.to_bytes(2, 'little')
    return bytes([0xfe]) + n.to_bytes(4, 'little')


def ser_tx(ins, outs):
    b = (2).to_bytes(4, 'little') + cs(len(ins))
    for txid, vout in ins:
        b += bytes.fromhex(txid)[::-1] + vout.to_bytes(4, 'little') + bytes([0]) + bytes.fromhex('fdffffff')
    b += cs(len(outs))
    for value, spk in outs:
        b += value.to_bytes(8, 'little') + cs(len(spk)) + spk
    return (b + bytes(4)).hex()


def executable():
    configured = os.environ.get('BITCOIND') or 'bitcoind'
    found = shutil.which(configured)
    if found:
        return found
    for root in ('/workspace/sitoshi', '/opt', '/usr/local', '/tmp'):
        for pattern in ('bin/bitcoind', 'bitcoin*/bin/bitcoind', 'tools/bitcoin*/bin/bitcoind'):
            for cand in sorted(Path(root).glob(pattern)):
                if cand.is_file() and os.access(cand, os.X_OK):
                    return str(cand)
    fail('bitcoind not found; set BITCOIND')


class Node:
    def __init__(self, directory, extra):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        pw = secrets.token_hex(24)
        self.url = 'http://127.0.0.1:%d' % port
        self.auth = 'Basic ' + b64encode(('redteam:' + pw).encode()).decode()
        self.process = subprocess.Popen([
            executable(), '-regtest', '-server=1', '-listen=0', '-connect=0', '-discover=0',
            '-printtoconsole=0', '-fallbackfee=0.0002', '-datadir=' + directory,
            '-rpcport=%d' % port, '-rpcuser=redteam', '-rpcpassword=' + pw] + list(extra),
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    def call(self, method, *params, wallet=None):
        body = json.dumps({'jsonrpc': '1.0', 'id': 'rt', 'method': method, 'params': list(params)}).encode()
        req = Request(self.url + ('/wallet/' + wallet if wallet else '/'), data=body,
                      headers={'Authorization': self.auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=120) as resp:
                reply = json.load(resp)
        except HTTPError as e:
            raise RuntimeError('%s RPC: %s' % (method, e.read().decode()[:300])) from e
        if reply.get('error') is not None:
            raise RuntimeError('%s RPC: %s' % (method, reply['error']))
        return reply['result']

    def ready(self):
        deadline = time.monotonic() + 45
        while time.monotonic() < deadline:
            if self.process.poll() is not None:
                fail('bitcoind exited with %s' % self.process.returncode)
            try:
                info = self.call('getblockchaininfo')
            except (URLError, OSError, RuntimeError):
                time.sleep(0.15)
                continue
            require(info['chain'] == 'regtest', 'expected regtest')
            return
        fail('regtest RPC did not become ready')

    def close(self):
        if self.process.poll() is None:
            try:
                self.call('stop')
            except (OSError, URLError, RuntimeError):
                self.process.terminate()
            try:
                self.process.wait(timeout=20)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def run(node, sigma):
    rpc = node.call
    net = rpc('getnetworkinfo')
    version = net['subversion']
    mp = rpc('getmempoolinfo')
    incr = sats(mp.get('incrementalrelayfee', net.get('incrementalfee')))
    minrelay = sats(mp['minrelaytxfee'])
    require(incr == 1000 and minrelay == 1000, ['expected Core 28 default relay policy', incr, minrelay])
    require(int(mp['maxmempool']) == 5_000_000, ['maxmempool', mp['maxmempool']])
    for w in ('miner', 'dev', 'sink'):
        rpc('createwallet', w)
    mine = rpc('getnewaddress', '', 'bech32m', wallet='miner')
    rpc('generatetoaddress', 300, mine)
    dev_addrs = [rpc('getnewaddress', '', 'bech32m', wallet='dev') for _ in range(GROW)]
    require(len(set(dev_addrs)) == GROW, 'dev address reuse')
    fund_txid = rpc('sendmany', '', {a: UTXO_BTC for a in dev_addrs}, wallet='miner')
    rpc('generatetoaddress', 1, mine)
    fund = rpc('decoderawtransaction', rpc('gettransaction', fund_txid, wallet='miner')['hex'])
    by_spk = {o['scriptPubKey']['hex']: o['n'] for o in fund['vout'] if sats(o['value']) == UTXO_SAT}
    pts = []
    for a in dev_addrs:
        spk = rpc('validateaddress', a)['scriptPubKey']
        require(spk in by_spk, ['funding output missing', a])
        pts.append((fund_txid, by_spk[spk], spk))
    change_spk = bytes.fromhex(rpc('validateaddress', rpc('getnewaddress', '', 'bech32m', wallet='dev'))['scriptPubKey'])
    child_spk = bytes.fromhex(rpc('validateaddress', rpc('getnewaddress', '', 'bech32m', wallet='dev'))['scriptPubKey'])
    require(len(change_spk) == 34 and change_spk[0] == 0x51 and child_spk != change_spk, 'P2TR change')

    descs = rpc('listdescriptors', False, wallet='sink')['descriptors']
    tr = [d['desc'] for d in descs if d['desc'].startswith('tr(') and not d.get('internal') and d.get('active')]
    require(tr, 'sink wallet has no external tr() descriptor')
    rpc('unloadwallet', 'sink')
    sink = rpc('deriveaddresses', tr[0], [0, N_OUT - 1])
    require(len(set(sink)) == N_OUT, 'sink addresses')
    outputs = [{a: OUT_BTC} for a in sink]
    coins = sorted((u for u in rpc('listunspent', 101, 9999999, wallet='miner') if u['amount'] >= 1),
                   key=lambda u: (u['txid'], u['vout']))
    require(len(coins) >= N_LOW + MAX_HIGH, ['mature coinbase count', len(coins)])

    def filler(rate):
        u = coins.pop()
        opts = {'inputs': [{'txid': u['txid'], 'vout': u['vout']}], 'add_inputs': False, 'fee_rate': rate}
        r = rpc('send', outputs, None, None, None, opts, wallet='miner')
        require(r.get('complete') and r.get('txid'), ['filler send', r])
        return r['txid']

    def sign(ins, outs):
        hx = ser_tx([(t, n) for t, n, _, _ in ins], outs)
        prev = [{'txid': t, 'vout': n, 'scriptPubKey': s, 'amount': round(a / COIN, 8)} for t, n, s, a in ins]
        r = rpc('signrawtransactionwithwallet', hx, prev, 'DEFAULT', wallet='dev')
        require(r.get('complete'), ['signing incomplete', r.get('errors')])
        d = rpc('decoderawtransaction', r['hex'])
        return r['hex'], d['weight'], d['txid']

    def sweep(p, fee):
        total = len(p) * UTXO_SAT
        return sign([(t, n, s, UTXO_SAT) for t, n, s in p], [(total - fee, change_spk)])

    def tma(p, fee):
        hx, w, _ = sweep(p, fee)
        return rpc('testmempoolaccept', [hx], 0)[0], w

    low = []
    for _ in range(N_LOW):
        t = filler(LOW_RATE)
        e = rpc('getmempoolentry', t)
        low.append({'txid': t, 'vsize': e['vsize'], 'rate_kvb': (sats(e['fees']['base']) * 1000) // e['vsize']})

    p_o = pts[:SHARED]
    _, w_o, _ = sweep(p_o, 1000)
    v_o = cdiv(w_o, 4)
    fee_o = cdiv(ORIG_KVB * v_o, 1000)
    hx_o, w_o2, txid_o = sweep(p_o, fee_o)
    require(w_o2 == w_o, 'original weight moved with fee')
    rpc('sendrawtransaction', hx_o, 0)
    require(rpc('getmempoolentry', txid_o)['vsize'] == v_o, 'original vsize')
    q_o = (1000 * fee_o) // v_o

    out_val = SHARED * UTXO_SAT - fee_o
    c_in = [(txid_o, 0, change_spk.hex(), out_val)]
    _, w_c, _ = sign(c_in, [(out_val - 1000, child_spk)])
    v_c = cdiv(w_c, 4)
    fee_c = cdiv(PKG_KVB * (v_o + v_c), 1000) - fee_o
    hx_c, w_c2, txid_c = sign(c_in, [(out_val - fee_c, child_spk)])
    require(w_c2 == w_c, 'child weight moved with fee')
    rpc('sendrawtransaction', hx_c, 0)
    e = rpc('getmempoolentry', txid_o)
    dfee, dsize = sats(e['fees']['descendant']), int(e['descendantsize'])
    require(int(e['descendantcount']) == 2 and dsize == v_o + v_c and dfee == fee_o + fee_c,
            ['D1 descendant readback', e, v_o, v_c, fee_o, fee_c])
    q_d = (1000 * dfee) // dsize
    low_max = max(x['rate_kvb'] for x in low)
    require(q_o + incr < low_max < q_d, ['D1 attack window absent', q_o, low_max, q_d])

    def measure(phase, minfee):
        rows = []
        for shape, n in (('same', SHARED), ('grow', GROW)):
            p_r = pts[:n]
            _, w_r, _ = sweep(p_r, 1000)
            V = cdiv(w_r, 4)
            model = core_model(fee_o, v_o, V, dfee, incr, minrelay, minfee)
            lo, hi = fee_o, 2 * model + 1000
            r_lo, _ = tma(p_r, lo)
            r_hi, _ = tma(p_r, hi)
            require(not r_lo['allowed'] and r_hi['allowed'], ['search bounds', phase, shape, r_lo, r_hi])
            while hi - lo > 1:
                mid = (lo + hi) // 2
                r, _ = tma(p_r, mid)
                if r['allowed']:
                    hi = mid
                else:
                    require('fee' in str(r.get('reject-reason', '')), ['search refusal', phase, shape, mid, r])
                    lo = mid
            core_min = hi
            r_min, w_r2 = tma(p_r, core_min)
            require(w_r2 == w_r and r_min['vsize'] == V, ['replacement size', phase, shape, r_min.get('vsize'), V])
            require(core_min == model, ['D2 model', phase, shape, core_min, model, fee_o, v_o, V, dfee, minfee])
            r_m1, _ = tma(p_r, core_min - 1)
            require(not r_m1['allowed'], ['minimum-1 admitted', phase, shape])
            sm = sigma_m(fee_o, v_o, V, incr)
            displays = {
                'sigma': sigma.display(fee_o, w_o, w_r, 0, 0, 20, 20),
                'sigma_m': sm,
                'sigma_m_plus_rule3': max(sm, dfee + cdiv(incr * V, 1000)),
                'sigma_d': sigma_d(fee_o, v_o, V, dfee, dsize, incr),
                'sigma_d_underreported': sigma_d(fee_o, v_o, V, fee_o, v_o, incr),
            }
            require(displays['sigma'] == sigma.need(fee_o, v_o, V), ['sigma identity', phase, shape])
            require(displays['sigma_d_underreported'] == sm, ['sigma-d reduction', phase, shape])
            res = {}
            for k, d in displays.items():
                r, _ = tma(p_r, d)
                require(bool(r['allowed']) == (d >= core_min), ['admission inconsistent', phase, shape, k, d, core_min])
                res[k] = {'display_sat': d, 'admitted': bool(r['allowed']), 'delta_sat': d - core_min}
            rows.append({'phase': phase, 'shape': shape, 'inputs': [SHARED, n], 'original_vsize': v_o,
                         'replacement_vsize': V, 'prior_fee_sat': fee_o, 'descendant_fee_sat': dfee,
                         'descendant_vsize': dsize, 'mempoolminfee_sat_per_kvb': minfee, 'core_min_sat': core_min,
                         'displays': res})
        return rows

    minfee_a = sats(rpc('getmempoolinfo')['mempoolminfee'])
    require(minfee_a == minrelay, ['floor raised before high fillers', minfee_a])
    rows = measure('uncongested', minfee_a)

    highs, minfee = 0, minrelay
    while highs < MAX_HIGH:
        filler(HIGH_RATE)
        highs += 1
        minfee = sats(rpc('getmempoolinfo')['mempoolminfee'])
        if minfee > minrelay:
            break
    require(minfee > minrelay, ['D3 mempool never trimmed', highs])
    info = rpc('getmempoolinfo')
    pool = set(rpc('getrawmempool'))
    evicted = [x for x in low if x['txid'] not in pool]
    require(evicted, 'D3 no low filler evicted')
    require(txid_o in pool and txid_c in pool, 'D3 original or child evicted')
    e2 = rpc('getmempoolentry', txid_o)
    require(sats(e2['fees']['descendant']) == dfee and int(e2['descendantsize']) == dsize, 'D3 readback moved')
    l1_broken = minfee > q_o + incr
    require(l1_broken, ['D3 L1 not broken', minfee, q_o, incr])
    require(minfee <= max(minrelay, max(q_o, q_d) + incr), ['D3 L1-prime violated', minfee, q_o, q_d])
    rows += measure('congested', minfee)
    require(sats(rpc('getmempoolinfo')['mempoolminfee']) == minfee, 'floor moved during the search')
    return {'core': version, 'minfee': minfee, 'q_o': q_o, 'q_d': q_d, 'child_vsize': v_c, 'child_fee_sat': fee_c,
            'low_rates_kvb': [x['rate_kvb'] for x in low], 'low_evicted': len(evicted), 'high_fillers': highs,
            'rolling_expected': max(x['rate_kvb'] for x in evicted) + incr, 'l1_bound': max(minrelay, q_o + incr),
            'l1_prime_bound': max(minrelay, max(q_o, q_d) + incr), 'mempool_usage': info.get('usage'), 'rows': rows}


def lemma():
    '''fe/se <= F/v implies floor(1000 fe / se) <= floor(1000 F / v); with s = max(q, q_d) this gives L1'.'''
    checks = viol = 0
    for v in range(1, 25):
        for F in range(1, 25):
            q = (1000 * F) // v
            for se in range(1, 25):
                for fe in range(0, 25):
                    if fe * v <= F * se:
                        checks += 1
                        if (1000 * fe) // se > q:
                            viol += 1
    require(viol == 0, ['integer step violated', viol])
    return {'checks': checks, 'violations': viol}


def grid():
    st = {'points': 0, 'sigma_d_under': 0, 'sigma_m_under': 0, 'sigma_m_max_short_sat': 0, 'naive_under': 0,
          'naive_max_short_sat': 0, 'reduction_checks': 0, 'reduction_fail': 0,
          'sigma_d_max_over_uncongested_sat': 0}
    children = ((0, 0), (111, 5000), (111, 22000), (400, 60000), (2000, 3000))
    for v in range(110, 1501, 61):
        for V in sorted({v, v + 57, 2 * v + 3, 3 * v}):
            for r in (1000, 2000, 4600, 25000):
                F = cdiv(r * v, 1000)
                q = (1000 * F) // v
                for vc, rc in children:
                    dfee, dsize = (F, v) if vc == 0 else (F + cdiv(rc * vc, 1000), v + vc)
                    s = max(q, (1000 * dfee) // dsize)
                    for i in (100, 1000, 3000):
                        mr = max(1000, i)
                        sd = sigma_d(F, v, V, dfee, dsize, i)
                        sm = sigma_m(F, v, V, i)
                        nv = max(sm, dfee + cdiv(i * V, 1000))
                        if vc == 0:
                            st['reduction_checks'] += 1
                            if sd != sm:
                                st['reduction_fail'] += 1
                        bound = max(mr, s + i)
                        for m in sorted({mr, q + i, s, s + i // 2, s + i}):
                            if m > bound:
                                continue
                            core = core_model(F, v, V, dfee, i, mr, m)
                            st['points'] += 1
                            if sd < core:
                                st['sigma_d_under'] += 1
                            if sm < core:
                                st['sigma_m_under'] += 1
                                st['sigma_m_max_short_sat'] = max(st['sigma_m_max_short_sat'], core - sm)
                            if nv < core:
                                st['naive_under'] += 1
                                st['naive_max_short_sat'] = max(st['naive_max_short_sat'], core - nv)
                        unc = core_model(F, v, V, dfee, i, mr, mr)
                        st['sigma_d_max_over_uncongested_sat'] = max(st['sigma_d_max_over_uncongested_sat'], sd - unc)
    require(st['sigma_d_under'] == 0, ['D5 sigma-d below Core under an L1-prime floor', st])
    require(st['reduction_fail'] == 0, ['D5 sigma-d != sigma-m without descendants', st])
    require(st['sigma_m_under'] > 0, ['D5 control: sigma-m never below Core', st])
    require(st['naive_under'] > 0, ['D5 control: sigma-m+rule3 never below Core', st])
    return st


def label_scan():
    out = {}
    for rel in LABEL_FILES:
        p = ROOT / rel
        text = p.read_text(errors='replace').lower() if p.is_file() else ''
        out[rel] = {t: (t in text) for t in LABEL_TERMS}
    return out


def main():
    sigma = load_sigma()
    lem = lemma()
    g = grid()
    labels = label_scan()
    tmp = tempfile.mkdtemp(prefix='rt-desc-')
    node = Node(tmp, ['-maxmempool=5'])
    try:
        node.ready()
        res = run(node, sigma)
    finally:
        node.close()
        shutil.rmtree(tmp, ignore_errors=True)
    rows = res['rows']
    require(len(rows) == 4, 'row count')
    get = {(r['phase'], r['shape']): r for r in rows}
    for r in rows:
        d = r['displays']
        require(not d['sigma']['admitted'], ['D4 sigma admitted with a child', r])
        require(not d['sigma_m']['admitted'], ['D4 sigma-m admitted with a child', r])
        require(d['sigma_d']['admitted'], ['D4 sigma-d refused', r])
        require(not d['sigma_d_underreported']['admitted'], ['D4 underreported sigma-d admitted', r])
    cg = get[('congested', 'grow')]
    require(not cg['displays']['sigma_m_plus_rule3']['admitted'], ['D4 sigma-m+rule3 admitted on congested grow', cg])
    for key in (('uncongested', 'same'), ('uncongested', 'grow'), ('congested', 'same')):
        require(get[key]['displays']['sigma_m_plus_rule3']['admitted'], ['D4 sigma-m+rule3 refused', key])
    out = {
        'schema': 'sitoshi/redteam-r57-sigma-descendant-floor/1',
        'core': res['core'],
        'target': SIGMA + ' (frozen v0.5 sigma) and Turn 716 sigma-m',
        'target_sha256': SIGMA_SHA,
        'finding': ('An unconfirmed child of the original breaks Turn 716 L1: Core 28 trims by descendant score, so the '
                    'floor rises above q + incr while the original stays, and BIP125 rule 3 adds the child fee. sigma '
                    'and sigma-m are refused on every row; adding only the rule-3 term is refused on the congested '
                    'grown replacement.'),
        'fix_sigma_d': ('need = max(ceil(max(1000,i)*V/1000), Dfee + ceil(i*V/1000), ceil((q+1)*V/1000), '
                        'ceil((max(q, floor(1000*Dfee/Dsize)) + i)*V/1000)) using the coordinator getmempoolentry '
                        'descendant readback; equals sigma-m when Dfee = F and Dsize = v. An underreported readback '
                        'only delays the bump; an overreported one overpays, so the descendant component is shown '
                        'separately under the R5.4 absolute cap. v0.5 alternative: label the quote valid only for an '
                        'original with no unconfirmed descendants.'),
        'congestion': {k: res[k] for k in ('minfee', 'rolling_expected', 'q_o', 'q_d', 'l1_bound', 'l1_prime_bound',
                                           'child_vsize', 'child_fee_sat', 'low_rates_kvb', 'low_evicted',
                                           'high_fillers', 'mempool_usage')},
        'rows': rows,
        'lemma': lem,
        'grid': g,
        'label_scan': labels,
        'scope': ('Fee display only; Taproot key-path inputs (S = 0), one direct conflict with one child, no '
                  'prioritisetransaction. Consensus, R5.4 (v0.4), R8 and R9.1 unaffected.'),
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.monotonic() - T0, 1),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    us, ug = get[('uncongested', 'same')], get[('uncongested', 'grow')]
    cs_ = get[('congested', 'same')]
    print('PASS Red-Team sigma descendant-floor audit: %s; child %d vB / %d sat lifts package to q_d %d (q %d); '
          'floor %d sat/kvB > L1 bound %d, <= L1-prime %d; uncongested same: Core %d, sigma %d, sigma-m %d refused; '
          'uncongested grow: Core %d, sigma-d %d; congested same: Core %d, sigma-d %d; congested grow: Core %d, '
          'sigma-m+rule3 %d refused, sigma-d %d admitted; sigma-d admitted 4/4, sigma/sigma-m refused 4/4; grid %d '
          'points: sigma-d under 0, sigma-m under %d, sigma-m+rule3 under %d (max %d sat); %.1fs' % (
              res['core'], res['child_vsize'], res['child_fee_sat'], res['q_d'], res['q_o'], res['minfee'],
              res['l1_bound'], res['l1_prime_bound'], us['core_min_sat'], us['displays']['sigma']['display_sat'],
              us['displays']['sigma_m']['display_sat'], ug['core_min_sat'], ug['displays']['sigma_d']['display_sat'],
              cs_['core_min_sat'], cs_['displays']['sigma_d']['display_sat'], cg['core_min_sat'],
              cg['displays']['sigma_m_plus_rule3']['display_sat'], cg['displays']['sigma_d']['display_sat'],
              g['points'], g['sigma_m_under'], g['naive_under'], g['naive_max_short_sat'], out['wall_seconds']))


if __name__ == '__main__':
    main()
