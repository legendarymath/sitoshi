#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0102 R5.7-g4o-sigma (v0.5 fee display): the replacement-increment assumption.

sigma's need() hardcodes Core 28's default 1,000 sat/kvB incremental relay fee: a replacement must pay the
original's fee plus 1 sat per vB of its own size. The display is labelled valid for a declared interval of peer
-bytespersigop values, but the label does not name -incrementalrelayfee. Core's replacement rule charges
ceil(incr * V / 1000) on top of the original fee (CFeeRate::GetFee rounds up), and when -minrelaytxfee is not
set Core raises the minimum relay feerate to match. A peer started with a higher increment therefore refuses a
sigma display, and a peer with a lower one (Core 30 defaults to 100 sat/kvB) is overpaid.

  I1  Core 28 regtest, 4 nodes at -incrementalrelayfee 100, 1000, 1500, 3000 sat/kvB. On each node 4 Taproot
      key-path sweeps (shape same: 2 -> 2 inputs; shape grow: 2 -> 6 inputs) at 4 and 25 sat/vB. Each Core
      minimum is found to 1 sat, must equal the integer model need_i at the node's reported increment and
      minimum relay feerate, and 1 sat less must be refused.
  I2  sigma's own display() (loaded from the frozen file, SHA-256 pinned to Turn 687) must be admitted in
      every case at 100 and 1000 sat/kvB, equal Core's minimum at 1000, and be refused at least once above 1000.
  I3  Fix sigma-i: the label declares an increment ceiling i_max; need uses ceil(i_max*V/1000) and a relay
      floor of max(1000, i_max). At i_max = 3000 it must be admitted 16/16 and equal Core's minimum on the
      3000 node.
  I4  Integer grid: sigma == need_i(1000) everywhere; sigma is never below Core for i <= 1000 and is below for
      some i > 1000; sigma-i(i_max) is never below Core for i <= i_max; need_i is non-decreasing in i; an
      increment rounded down underquotes, so the ceiling is required.
Fee display only. A refused display delays the replacement but loses no funds. Consensus, R5.4 (v0.4), R8 and
R9.1 are unaffected.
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
VERIFY = 'python3 implementation/redteam/sweep_0102_r57_sigma_incremental_relay_audit.py'
COIN = 100_000_000
UTXO_SAT = 50_000_000
UTXO_BTC = 0.5
INCRS = (100, 1000, 1500, 3000)
RATES = (4, 25)
SHAPES = (('same', 2), ('grow', 6))
SHARED = 2
I_MAX = 3000
GRID_I = (0, 100, 500, 999, 1000, 1001, 1500, 2000, 3000, 3001, 5000)
T0 = time.monotonic()


def fail(msg):
    print('FAIL ' + json.dumps(msg, default=str)[:2000])
    sys.exit(1)


def require(cond, msg):
    if not cond:
        fail(msg)


def cdiv(a, b):
    return -(-a // b)


def need_i(fee, v, V, incr, minrelay):
    '''Core 28 single-conflict replacement minimum at a given increment and minimum relay feerate (sat/kvB).'''
    q = (1000 * fee) // v
    return max(cdiv(minrelay * V, 1000), fee + cdiv(incr * V, 1000), cdiv((q + 1) * V, 1000))


def sigma_i(fee, v, V, i_max):
    return need_i(fee, v, V, i_max, max(1000, i_max))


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
            with urlopen(req, timeout=60) as resp:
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


def node_cases(node, incr, sigma):
    rpc = node.call
    net = rpc('getnetworkinfo')
    version = net['subversion']
    mp = rpc('getmempoolinfo')
    incr_btc = mp.get('incrementalrelayfee', net.get('incrementalfee'))
    incr_node = int(round(float(incr_btc) * COIN))
    minrelay = int(round(float(mp['minrelaytxfee']) * COIN))
    require(incr_node == incr, ['node increment', incr_node, incr])
    for w in ('miner', 'dev'):
        rpc('createwallet', w)
    mine = rpc('getnewaddress', '', 'bech32m', wallet='miner')
    rpc('generatetoaddress', 110, mine)
    n_dev = len(RATES) * sum(n for _, n in SHAPES)
    dev_addrs = [rpc('getnewaddress', '', 'bech32m', wallet='dev') for _ in range(n_dev)]
    require(len(set(dev_addrs)) == n_dev, 'dev address reuse')
    fund_txid = rpc('sendmany', '', {a: UTXO_BTC for a in dev_addrs}, wallet='miner')
    rpc('generatetoaddress', 1, mine)
    fund = rpc('decoderawtransaction', rpc('gettransaction', fund_txid, wallet='miner')['hex'])
    by_spk = {o['scriptPubKey']['hex']: o['n'] for o in fund['vout'] if int(round(o['value'] * COIN)) == UTXO_SAT}
    pts = []
    for a in dev_addrs:
        spk = rpc('validateaddress', a)['scriptPubKey']
        require(spk in by_spk, ['funding output missing', a])
        pts.append((fund_txid, by_spk[spk], spk))
    change_spk = bytes.fromhex(rpc('validateaddress', rpc('getnewaddress', '', 'bech32m', wallet='dev'))['scriptPubKey'])
    require(len(change_spk) == 34 and change_spk[0] == 0x51, 'P2TR change')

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

    rows, cursor = [], 0
    for shape, n in SHAPES:
        for rate in RATES:
            p_r = pts[cursor:cursor + n]
            cursor += n
            p_o = p_r[:SHARED]
            label = 'i%d-%s-r%d' % (incr, shape, rate)
            _, w_o, _ = assemble(p_o, 1000)
            fee_o = rate * cdiv(w_o, 4)
            hx_o, w_o2, txid_o = assemble(p_o, fee_o)
            require(w_o2 == w_o, ['original weight moved with fee', label])
            rpc('sendrawtransaction', hx_o, 0)
            v_o = rpc('getmempoolentry', txid_o)['vsize']
            require(v_o == cdiv(w_o, 4), ['original vsize', label, v_o, w_o])
            _, w_r, _ = assemble(p_r, 1000)
            v_r_est = cdiv(w_r, 4)
            model = need_i(fee_o, v_o, v_r_est, incr, minrelay)
            lo, hi = fee_o, 2 * model + 1000
            r_lo, _ = tma(p_r, lo)
            r_hi, _ = tma(p_r, hi)
            require(not r_lo['allowed'] and r_hi['allowed'], ['search bounds', label, r_lo, r_hi])
            while hi - lo > 1:
                mid = (lo + hi) // 2
                r, _ = tma(p_r, mid)
                if r['allowed']:
                    hi = mid
                else:
                    require('fee' in str(r.get('reject-reason', '')), ['search refusal', label, mid, r])
                    lo = mid
            core_min = hi
            r_min, w_r2 = tma(p_r, core_min)
            require(w_r2 == w_r, ['replacement weight moved with fee', label])
            v_r = r_min['vsize']
            require(v_r == v_r_est, ['replacement vsize', label, v_r, w_r])
            require(core_min == model, ['I1 model', label, core_min, model, fee_o, v_o, v_r, incr, minrelay])
            r_m1, _ = tma(p_r, core_min - 1)
            require(not r_m1['allowed'], ['minimum-1 admitted', label])
            disp = sigma.display(fee_o, w_o, w_r, 0, 0, 20, 20)
            require(disp == sigma.need(fee_o, v_o, v_r) == need_i(fee_o, v_o, v_r, 1000, 1000),
                    ['sigma identity', label, disp])
            r_disp, _ = tma(p_r, disp)
            require(bool(r_disp['allowed']) == (disp >= core_min), ['sigma admission inconsistent', label, disp, core_min])
            fix = sigma_i(fee_o, v_o, v_r, I_MAX)
            r_fix, _ = tma(p_r, fix)
            require(bool(r_fix['allowed']) == (fix >= core_min), ['sigma-i admission inconsistent', label, fix, core_min])
            rows.append({'case': label, 'incr_sat_per_kvb': incr, 'minrelay_sat_per_kvb': minrelay, 'shape': shape,
                         'rate_sat_per_vb': rate, 'inputs': [SHARED, n], 'original_vsize': v_o,
                         'replacement_vsize': v_r, 'prior_fee_sat': fee_o, 'core_min_sat': core_min,
                         'sigma_display_sat': disp, 'sigma_admitted': bool(r_disp['allowed']),
                         'sigma_delta_sat': disp - core_min, 'sigma_i_display_sat': fix,
                         'sigma_i_admitted': bool(r_fix['allowed']), 'sigma_i_delta_sat': fix - core_min})
    return version, minrelay, rows


def grid(sigma):
    st = {'identity_points': 0, 'identity_fail': 0, 'points': 0, 'sigma_under_le1000': 0, 'sigma_under_gt1000': 0,
          'sigma_max_short_sat': 0, 'fix_under_inside': 0, 'fix3000_under_outside': 0, 'floor_under_i1500': 0,
          'monotone_checks': 0, 'monotone_fail': 0}
    for v in range(100, 4001, 37):
        for V in sorted({v, v + 1, v + 57, 2 * v + 3, 3 * v}):
            for r in (1, 2, 4, 25, 1000):
                F = r * v
                base = sigma.need(F, v, V)
                st['identity_points'] += 1
                if base != need_i(F, v, V, 1000, 1000):
                    st['identity_fail'] += 1
                prev = None
                for i in GRID_I:
                    cur = need_i(F, v, V, i, 1000)
                    st['monotone_checks'] += 1
                    if prev is not None and cur < prev:
                        st['monotone_fail'] += 1
                    prev = cur
                    for m in sorted({1000, max(1000, i)}):
                        if 1000 * r < m:
                            continue
                        core = need_i(F, v, V, i, m)
                        st['points'] += 1
                        if base < core:
                            if i <= 1000:
                                st['sigma_under_le1000'] += 1
                            else:
                                st['sigma_under_gt1000'] += 1
                                st['sigma_max_short_sat'] = max(st['sigma_max_short_sat'], core - base)
                        for imax in (1000, I_MAX):
                            fix = sigma_i(F, v, V, imax)
                            if i <= imax and fix < core:
                                st['fix_under_inside'] += 1
                            if imax == I_MAX and i > imax and fix < core:
                                st['fix3000_under_outside'] += 1
                        if i == 1500:
                            q = (1000 * F) // v
                            floor_q = max(cdiv(m * V, 1000), F + (i * V) // 1000, cdiv((q + 1) * V, 1000))
                            if floor_q < core:
                                st['floor_under_i1500'] += 1
    require(st['identity_fail'] == 0, ['I4 sigma != need_i(1000)', st])
    require(st['sigma_under_le1000'] == 0, ['I4 sigma below Core at i <= 1000', st])
    require(st['sigma_under_gt1000'] > 0, ['I4 control: sigma never below Core above 1000', st])
    require(st['fix_under_inside'] == 0, ['I4 sigma-i below Core inside its ceiling', st])
    require(st['fix3000_under_outside'] > 0, ['I4 control: sigma-i(3000) never below Core at 3001+', st])
    require(st['floor_under_i1500'] > 0, ['I4 control: floor-rounded increment never underquoted', st])
    require(st['monotone_fail'] == 0, ['I4 need_i not monotone in increment', st])
    return st


def main():
    sigma = load_sigma()
    g = grid(sigma)
    rows, minrelays, version = [], {}, None
    for incr in INCRS:
        tmp = tempfile.mkdtemp(prefix='rt-incr-')
        node = Node(tmp, ['-incrementalrelayfee=%.8f' % (incr / COIN)])
        try:
            node.ready()
            version, minrelay, r = node_cases(node, incr, sigma)
        finally:
            node.close()
            shutil.rmtree(tmp, ignore_errors=True)
        minrelays[incr] = minrelay
        rows += r
    require(len(rows) == len(INCRS) * len(RATES) * len(SHAPES), 'row count')
    by = {i: [r for r in rows if r['incr_sat_per_kvb'] == i] for i in INCRS}
    for i in (100, 1000):
        require(all(r['sigma_admitted'] for r in by[i]), ['I2 sigma refused at increment <= 1000', by[i]])
    require(all(r['sigma_delta_sat'] == 0 for r in by[1000]), ['I2 sigma not exact at 1000', by[1000]])
    above = [r for r in rows if r['incr_sat_per_kvb'] > 1000]
    refused = [r for r in above if not r['sigma_admitted']]
    require(len(refused) >= 1, ['I2 control: sigma never refused above 1000', above])
    require(all(r['sigma_i_admitted'] for r in rows), ['I3 sigma-i refused', rows])
    require(all(r['sigma_i_delta_sat'] == 0 for r in by[I_MAX]), ['I3 sigma-i not exact on the 3000 node', by[I_MAX]])
    over100 = [r['sigma_delta_sat'] for r in by[100]]
    worst = min(refused, key=lambda r: r['sigma_delta_sat'])
    refused_by = {i: sum(1 for r in by[i] if not r['sigma_admitted']) for i in INCRS}
    out = {
        'schema': 'sitoshi/redteam-r57-sigma-incremental-relay/1',
        'core': version,
        'target': SIGMA + ' (frozen v0.5 sigma, Turn 683)',
        'target_sha256': SIGMA_SHA,
        'finding': ('sigma need() assumes Core 28 default -incrementalrelayfee=1000 sat/kvB; the quote label names only '
                    '-bytespersigop. Peers with a higher increment refuse the display; peers with a lower one are overpaid.'),
        'fix_sigma_i': ('Label the quote with an increment ceiling i_max (and -minrelaytxfee <= max(1000, i_max)); use '
                        'need = max(ceil(max(1000,i_max)*V/1000), F + ceil(i_max*V/1000), ceil((floor(1000F/v)+1)*V/1000)). '
                        'i_max = 1000 reproduces frozen sigma exactly, so v0.5 needs only the label text.'),
        'minrelay_by_increment': minrelays,
        'sigma_refused_by_increment': refused_by,
        'sigma_worst_refusal': worst,
        'sigma_overquote_at_100_sat': {'min': min(over100), 'max': max(over100)},
        'rows': rows,
        'grid': g,
        'scope': ('Fee display only; Taproot key-path inputs (S = 0), one direct conflict, no descendants. Consensus, '
                  'R5.4 (v0.4), R8 and R9.1 unaffected.'),
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.monotonic() - T0, 1),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    print('PASS Red-Team sigma incremental-relay audit: %s; 16 Core cases, Core minimum = need_i 16/16; sigma display '
          'admitted %d/4 at 100 (over %d..%d sat), exact %d/4 at 1000, refused %d/4 at 1500 and %d/4 at 3000 (worst %s: '
          'shown %d, Core %d); sigma-i(3000) admitted 16/16, exact 4/4 on the 3000 node; minrelay %s; grid %d points: '
          'sigma = need_i(1000) %d/%d, under at i<=1000 0, under above 1000 %d (max %d sat), sigma-i under inside 0, '
          'floor-rounding under %d; %.1fs' % (
              version, sum(r['sigma_admitted'] for r in by[100]), min(over100), max(over100),
              sum(r['sigma_delta_sat'] == 0 for r in by[1000]), refused_by[1500], refused_by[3000], worst['case'],
              worst['sigma_display_sat'], worst['core_min_sat'], json.dumps(minrelays), g['points'],
              g['identity_points'] - g['identity_fail'], g['identity_points'], g['sigma_under_gt1000'],
              g['sigma_max_short_sat'], g['floor_under_i1500'], out['wall_seconds']))


if __name__ == '__main__':
    main()
