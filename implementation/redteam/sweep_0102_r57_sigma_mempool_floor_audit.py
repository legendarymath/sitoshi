#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0102 R5.7-g4o-sigma (v0.5 fee display): the congested-mempool floor.

sigma need() assumes the peer's mempool minimum fee equals the 1,000 sat/kvB relay floor. When a peer's mempool
is full, Core 28 trims the lowest descendant-score packages and raises a rolling floor to (removed feerate +
incremental relay fee). Every new transaction, replacements included, must pay that floor times its own size.
A replacement that adds inputs (V > v) gets sigma's rule-6 rate, just above the original's, so a congested
default peer can refuse sigma's quote while the original is still in its mempool.

  M1  Core 28 regtest, -maxmempool=5, default relay settings. Four 1,500-output fillers at 4 sat/vB, then the
      original 2-input Taproot sweep at about 4.6 sat/vB, then 30 sat/vB fillers until the peer trims. Require
      at least one low filler evicted, the original still in the mempool and mempoolminfee above 1,000 sat/kvB.
  M2  For a same-size (2 -> 2) and a grown (2 -> 6) replacement, find Core's minimum to 1 sat. It must equal
      max(need_i, ceil(minfee * V / 1000)), and 1 sat less must be refused. sigma's own display() (SHA-256
      pinned to Turn 687) must be refused on the grown replacement.
  M3  Lemma L1: while a descendant-free original with q = floor(1000 F / v) is in a peer's mempool, that peer's
      mempoolminfee <= max(minrelay, q + incr). Removed packages had descendant score <= the original's, so
      their truncated sat/kvB rate is <= q (checked exhaustively on small integers). The original paid any
      earlier floor on entry, and the floor only decays afterwards. The measured floor must satisfy L1.
  M4  Fix sigma-m: add the term ceil((q + i_max) * V / 1000). It must be admitted on both congested
      replacements, never fall below Core on an integer grid for any floor L1 allows, and overpay an uncongested
      peer by at most ceil((i_max - 1) * V / 1000) sat.
Fee display only: a refused quote delays the fee bump but loses no funds. prioritisetransaction fee deltas and
originals with descendants are out of scope. Consensus, R5.4 (v0.4), R8 and R9.1 are unaffected.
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
VERIFY = 'python3 implementation/redteam/sweep_0102_r57_sigma_mempool_floor_audit.py'
LABEL_FILES = ('specs/drafts/sit_bip_v05_rule_text.py', 'specs/drafts/sit_bip_v05_architect_handoff_r7.py', SIGMA)
LABEL_TERMS = ('mempoolminfee', 'mempool minimum', 'congest', 'i_max', 'incremental relay fee ceiling')
COIN = 100_000_000
UTXO_BTC = 0.5
UTXO_SAT = 50_000_000
LOW_RATE = 4
ORIG_RATE_KVB = 4600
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


def need_i(fee, v, V, incr, minrelay):
    '''Core 28 single-conflict replacement minimum at an uncongested floor (sat/kvB).'''
    q = (1000 * fee) // v
    return max(cdiv(minrelay * V, 1000), fee + cdiv(incr * V, 1000), cdiv((q + 1) * V, 1000))


def sigma_m(fee, v, V, i_max):
    '''Fix: also pay the highest floor lemma L1 allows while the original is in the peer mempool.'''
    q = (1000 * fee) // v
    return max(need_i(fee, v, V, i_max, max(1000, i_max)), cdiv((q + i_max) * V, 1000))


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
    require(len(change_spk) == 34 and change_spk[0] == 0x51, 'P2TR change')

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

    def assemble(p, fee):
        total = len(p) * UTXO_SAT
        hx = ser_tx([(t, v) for t, v, _ in p], [(total - fee, change_spk)])
        prev = [{'txid': t, 'vout': v, 'scriptPubKey': s, 'amount': UTXO_BTC} for t, v, s in p]
        r = rpc('signrawtransactionwithwallet', hx, prev, 'DEFAULT', wallet='dev')
        require(r.get('complete'), ['signing incomplete', r.get('errors')])
        d = rpc('decoderawtransaction', r['hex'])
        return r['hex'], d['weight'], d['txid']

    def tma(p, fee):
        hx, w, _ = assemble(p, fee)
        return rpc('testmempoolaccept', [hx], 0)[0], w

    low = []
    for _ in range(N_LOW):
        t = filler(LOW_RATE)
        e = rpc('getmempoolentry', t)
        low.append({'txid': t, 'vsize': e['vsize'], 'rate_kvb': (sats(e['fees']['base']) * 1000) // e['vsize']})

    p_o = pts[:SHARED]
    _, w_o, _ = assemble(p_o, 1000)
    v_o = cdiv(w_o, 4)
    fee_o = cdiv(ORIG_RATE_KVB * v_o, 1000)
    hx_o, w_o2, txid_o = assemble(p_o, fee_o)
    require(w_o2 == w_o, 'original weight moved with fee')
    rpc('sendrawtransaction', hx_o, 0)
    require(rpc('getmempoolentry', txid_o)['vsize'] == v_o, 'original vsize')
    q_o = (1000 * fee_o) // v_o
    low_max = max(x['rate_kvb'] for x in low)
    require(low_max < q_o < low_max + incr, ['attack window absent', low_max, q_o])
    require(sats(rpc('getmempoolinfo')['mempoolminfee']) == minrelay, 'floor raised before high fillers')

    highs, minfee = 0, minrelay
    while highs < MAX_HIGH:
        filler(HIGH_RATE)
        highs += 1
        minfee = sats(rpc('getmempoolinfo')['mempoolminfee'])
        if minfee > minrelay:
            break
    require(minfee > minrelay, ['M1 mempool never trimmed', highs])
    info = rpc('getmempoolinfo')
    pool = set(rpc('getrawmempool'))
    evicted = [x for x in low if x['txid'] not in pool]
    require(evicted, 'M1 no low filler evicted')
    require(txid_o in pool, 'M1 original evicted')
    require(minfee <= max(minrelay, q_o + incr), ['M3 L1 violated', minfee, q_o, incr])
    rolling_expected = max(x['rate_kvb'] for x in evicted) + incr

    rows = []
    for shape, n in (('same', SHARED), ('grow', GROW)):
        p_r = pts[:n]
        _, w_r, _ = assemble(p_r, 1000)
        V = cdiv(w_r, 4)
        model = max(need_i(fee_o, v_o, V, incr, minrelay), cdiv(minfee * V, 1000))
        lo, hi = fee_o, 2 * model + 1000
        r_lo, _ = tma(p_r, lo)
        r_hi, _ = tma(p_r, hi)
        require(not r_lo['allowed'] and r_hi['allowed'], ['search bounds', shape, r_lo, r_hi])
        while hi - lo > 1:
            mid = (lo + hi) // 2
            r, _ = tma(p_r, mid)
            if r['allowed']:
                hi = mid
            else:
                require('fee' in str(r.get('reject-reason', '')), ['search refusal', shape, mid, r])
                lo = mid
        core_min = hi
        r_min, w_r2 = tma(p_r, core_min)
        require(w_r2 == w_r and r_min['vsize'] == V, ['replacement size', shape, r_min.get('vsize'), V])
        require(core_min == model, ['M2 model', shape, core_min, model, fee_o, v_o, V, minfee])
        r_m1, _ = tma(p_r, core_min - 1)
        require(not r_m1['allowed'], ['M2 minimum-1 admitted', shape])
        disp = sigma.display(fee_o, w_o, w_r, 0, 0, 20, 20)
        require(disp == sigma.need(fee_o, v_o, V) == need_i(fee_o, v_o, V, 1000, 1000), ['sigma identity', shape, disp])
        r_disp, _ = tma(p_r, disp)
        require(bool(r_disp['allowed']) == (disp >= core_min), ['sigma admission inconsistent', shape])
        fix = sigma_m(fee_o, v_o, V, 1000)
        r_fix, _ = tma(p_r, fix)
        require(bool(r_fix['allowed']) == (fix >= core_min), ['sigma-m admission inconsistent', shape])
        rows.append({'shape': shape, 'inputs': [SHARED, n], 'original_vsize': v_o, 'replacement_vsize': V,
                     'prior_fee_sat': fee_o, 'q_sat_per_kvb': q_o, 'mempoolminfee_sat_per_kvb': minfee,
                     'uncongested_need_sat': need_i(fee_o, v_o, V, 1000, 1000), 'core_min_sat': core_min,
                     'sigma_display_sat': disp, 'sigma_admitted': bool(r_disp['allowed']),
                     'sigma_delta_sat': disp - core_min, 'sigma_m_display_sat': fix,
                     'sigma_m_admitted': bool(r_fix['allowed']), 'sigma_m_over_core_sat': fix - core_min})
    require(sats(rpc('getmempoolinfo')['mempoolminfee']) == minfee, 'floor moved during the search')
    return {'core': version, 'minfee': minfee, 'rolling_expected': rolling_expected, 'q_o': q_o,
            'low_rates_kvb': [x['rate_kvb'] for x in low], 'low_evicted': len(evicted), 'high_fillers': highs,
            'mempool_bytes': info.get('bytes'), 'mempool_usage': info.get('usage'), 'rows': rows}


def lemma_l1():
    '''fe/se <= F/v implies floor(1000 fe / se) <= floor(1000 F / v): exhaustive on 1..30.'''
    checks = viol = 0
    for v in range(1, 31):
        for F in range(1, 31):
            q = (1000 * F) // v
            for se in range(1, 31):
                for fe in range(0, 31):
                    if fe * v <= F * se:
                        checks += 1
                        if (1000 * fe) // se > q:
                            viol += 1
    require(viol == 0, ['M3 L1 integer step violated', viol])
    return {'checks': checks, 'violations': viol}


def grid(sigma):
    st = {'points': 0, 'identity_fail': 0, 'sigma_under': 0, 'sigma_max_short_sat': 0, 'sigma_m_under': 0,
          'overpay_bound_fail': 0, 'sigma_m_max_overpay_sat_i1000': 0}
    for v in range(100, 2001, 53):
        for V in sorted({v, v + 57, 2 * v + 3, 3 * v, 4 * v}):
            for r in (1000, 1500, 4600, 25000, 1000000):
                F = cdiv(r * v, 1000)
                q = (1000 * F) // v
                base = sigma.need(F, v, V)
                if base != need_i(F, v, V, 1000, 1000):
                    st['identity_fail'] += 1
                for i in (100, 1000, 3000):
                    mr = max(1000, i)
                    sm = sigma_m(F, v, V, i)
                    for m in sorted({mr, q, q + i // 2, q + i}):
                        core = max(need_i(F, v, V, i, mr), cdiv(max(mr, m) * V, 1000))
                        st['points'] += 1
                        if sm < core:
                            st['sigma_m_under'] += 1
                        if i == 1000 and base < core:
                            st['sigma_under'] += 1
                            st['sigma_max_short_sat'] = max(st['sigma_max_short_sat'], core - base)
                    over = sm - need_i(F, v, V, i, mr)
                    if over > cdiv((i - 1) * V, 1000):
                        st['overpay_bound_fail'] += 1
                    if i == 1000:
                        st['sigma_m_max_overpay_sat_i1000'] = max(st['sigma_m_max_overpay_sat_i1000'], over)
    require(st['identity_fail'] == 0, ['sigma != need_i(1000)', st])
    require(st['sigma_under'] > 0, ['M4 control: sigma never below a congested floor', st])
    require(st['sigma_m_under'] == 0, ['M4 sigma-m below Core under an L1 floor', st])
    require(st['overpay_bound_fail'] == 0, ['M4 sigma-m overpay bound', st])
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
    l1 = lemma_l1()
    g = grid(sigma)
    labels = label_scan()
    tmp = tempfile.mkdtemp(prefix='rt-floor-')
    node = Node(tmp, ['-maxmempool=5'])
    try:
        node.ready()
        res = run(node, sigma)
    finally:
        node.close()
        shutil.rmtree(tmp, ignore_errors=True)
    rows = res['rows']
    grow = [r for r in rows if r['shape'] == 'grow'][0]
    same = [r for r in rows if r['shape'] == 'same'][0]
    require(not grow['sigma_admitted'], ['M2 sigma admitted on the congested grown replacement', grow])
    require(all(r['sigma_m_admitted'] for r in rows), ['M4 sigma-m refused', rows])
    out = {
        'schema': 'sitoshi/redteam-r57-sigma-mempool-floor/1',
        'core': res['core'],
        'target': SIGMA + ' (frozen v0.5 sigma, Turn 683)',
        'target_sha256': SIGMA_SHA,
        'finding': ('sigma assumes mempoolminfee = 1,000 sat/kvB. A trimmed Core 28 mempool raises the floor to removed '
                    'feerate + incremental while the original stays, and a replacement that adds inputs falls below it.'),
        'fix_sigma_m': ('need = max(sigma_i terms, ceil((floor(1000F/v) + i_max) * V / 1000)). Lemma L1 bounds any '
                        'floor a peer can hold while the original is in its mempool. Alternative for v0.5: label the '
                        'quote valid only while the peer mempoolminfee <= 1,000 sat/kvB.'),
        'congestion': {k: res[k] for k in ('minfee', 'rolling_expected', 'q_o', 'low_rates_kvb', 'low_evicted',
                                           'high_fillers', 'mempool_bytes', 'mempool_usage')},
        'rows': rows,
        'lemma_l1': l1,
        'grid': g,
        'v05_label_scan': labels,
        'scope': ('Fee display only; Taproot key-path inputs (S = 0), one direct conflict, no descendants, no '
                  'prioritisetransaction. Consensus, R5.4 (v0.4), R8 and R9.1 unaffected.'),
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.monotonic() - T0, 1),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    print('PASS Red-Team sigma mempool-floor audit: %s; -maxmempool=5 trimmed %d low filler(s) after %d high, '
          'original kept, floor %d sat/kvB (q %d, L1 bound %d); same: Core %d, sigma %d admitted=%s; grow: Core %d, '
          'sigma %d refused (short %d), uncongested need %d; sigma-m admitted 2/2 (grow %d, +%d over Core); grid %d '
          'points: sigma under %d (max %d sat), sigma-m under 0, overpay bound held (max %d sat at i=1000); '
          'L1 %d checks 0 violations; %.1fs' % (
              res['core'], res['low_evicted'], res['high_fillers'], res['minfee'], res['q_o'], res['q_o'] + 1000,
              same['core_min_sat'], same['sigma_display_sat'], same['sigma_admitted'], grow['core_min_sat'],
              grow['sigma_display_sat'], -grow['sigma_delta_sat'], grow['uncongested_need_sat'],
              grow['sigma_m_display_sat'], grow['sigma_m_over_core_sat'], g['points'], g['sigma_under'],
              g['sigma_max_short_sat'], g['sigma_m_max_overpay_sat_i1000'], l1['checks'], out['wall_seconds']))


if __name__ == '__main__':
    main()
