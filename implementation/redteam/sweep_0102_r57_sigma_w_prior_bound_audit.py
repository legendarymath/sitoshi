#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0102 R5.7-g4o-sigma-w (Architect Turn 694, v0.6 candidate): the prior-size lower bound.

sigma-w lets an unverifiable input of the ORIGINAL transaction add 0 sigop cost (S_p is a lower bound), on the
argument that a smaller original size can only raise the quote. That keeps the quote at or above Core's need, but
nothing bounds it from above. Core 28 sizes the original at ceil(max(W, 20*S)/4). If the original spent a co-signer
P2WSH input whose witness script hides m skipped OP_CHECKMULTISIGs (20*m sigop cost), and the coordinator does not
send that script with the replacement quote request, the device prices the original at its weight size (about
220-250 vB) instead of Core's 2,000 or 15,000 vB. The original feerate the replacement must beat is overstated by
the same factor, and so is the displayed minimum fee. A wallet that pays the displayed fee overpays miners.

  C1  Core 28 regtest, 8 cases. Shape grow: original = 2 device P2TR + 1 co-signer P2WSH with m hidden
      CHECKMULTISIGs; replacement = 13 device P2TR (2 shared). Shape swap: replacement = the 2 shared P2TR + a
      different P2WSH with m hidden CHECKMULTISIGs whose script IS supplied. m = 20, 150; 2 and 25 sat/vB.
      Each Core minimum is found to 1 sat and must equal the integer RBF formula at Core's reported vsizes.
  C2  Architect's own classify/quote/vsize are loaded from the candidate file. With the original's script
      withheld or forged, the sigma-w display must be admitted and exceed Core's need in 8/8 cases. With the
      script supplied, the display must equal Core's need exactly.
  C3  Fix sigma-w-s: an unverifiable input in EITHER transaction withholds the quote. It must withhold 8/8 when
      the original's script is withheld or forged and equal Core's need when it is supplied.
  C4  v0.5 sigma (Turn 683): applied to the inputs of both transactions it withholds 8/8; applied to the
      replacement's inputs only it quotes the 4 grow cases and overquotes them the same way.
  C5  Integer grid: sigma-w and sigma-w-s never underquote; sigma-w-s at exact sizes and [20,20] equals Core's
      need wherever it quotes; the sigma-w overquote ratio exceeds 10x.
Fee display only. Underquotes stay at 0, so the Turn 695 v0.5 lift stands under its both-transaction scope.
Consensus, R5.4 (v0.4), R8 and R9.1 are unaffected.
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
ARCH = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_w_v06_candidate.py'
VERIFY = 'python3 implementation/redteam/sweep_0102_r57_sigma_w_prior_bound_audit.py'
COIN = 100_000_000
UTXO_SAT = 50_000_000
UTXO_BTC = 0.5
BPS = 20
SHARED = 2
GROW_DEV = 13
CASES = [(shape, m, rate) for shape in ('grow', 'swap') for m in (20, 150) for rate in (2, 25)]
INTERVALS = ((20, 20), (10, 40))
T0 = time.monotonic()


def fail(msg):
    print('FAIL ' + json.dumps(msg, default=str)[:2000])
    sys.exit(1)


def require(cond, msg):
    if not cond:
        fail(msg)


def cdiv(a, b):
    return -(-a // b)


def need(fee, v, V):
    '''Core 28 single-conflict replacement at 1,000 sat/kvB min relay and incremental relay fee.'''
    q = (1000 * fee) // v
    return max(V, fee + V, cdiv((q + 1) * V, 1000))


def vs(w, beta, s):
    return cdiv(max(w, beta * s), 4)


def load_candidate():
    path = ROOT / ARCH
    require(path.is_file(), 'missing ' + ARCH)
    spec = importlib.util.spec_from_file_location('sigma_w_candidate', path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    for name in ('classify', 'quote', 'vsize', 't683_input_ok'):
        require(callable(getattr(mod, name, None)), 'candidate lacks ' + name)
    return mod, hashlib.sha256(path.read_bytes()).hexdigest()


def _ops(script):
    i = 0
    while i < len(script):
        op = script[i]
        i += 1
        if 1 <= op <= 75:
            i += op
        elif op == 76:
            i += 1 + script[i]
        elif op == 77:
            i += 2 + int.from_bytes(script[i:i + 2], 'little')
        elif op == 78:
            i += 4 + int.from_bytes(script[i:i + 4], 'little')
        yield op


def accurate_sigops(script):
    count, last = 0, None
    for op in _ops(script):
        if op in (0xac, 0xad):
            count += 1
        elif op in (0xae, 0xaf):
            count += (last - 0x50) if last is not None and 0x51 <= last <= 0x60 else 20
        last = op
    return count


def witness_script(tag, m):
    return (bytes([0x02]) + tag.to_bytes(2, 'little') + bytes([0x75, 0x00, 0x63]) + bytes([0xae]) * m +
            bytes([0x68, 0x51]))


CHARSET = 'qpzry9x8gf2tvdw0s3jn54khce6mua7l'


def _polymod(values):
    gen = [0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3]
    chk = 1
    for v in values:
        top = chk >> 25
        chk = ((chk & 0x1ffffff) << 5) ^ v
        for i in range(5):
            if (top >> i) & 1:
                chk ^= gen[i]
    return chk


def segwit_v0_address(hrp, prog):
    acc, bits, data = 0, 0, [0]
    for b in prog:
        acc = (acc << 8) | b
        bits += 8
        while bits >= 5:
            bits -= 5
            data.append((acc >> bits) & 31)
    if bits:
        data.append((acc << (5 - bits)) & 31)
    exp = [ord(c) >> 5 for c in hrp] + [0] + [ord(c) & 31 for c in hrp]
    pm = _polymod(exp + data + [0] * 6) ^ 1
    chk = [(pm >> (5 * (5 - i))) & 31 for i in range(6)]
    return hrp + '1' + ''.join(CHARSET[d] for d in data + chk)


def cs(n):
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return bytes([0xfd]) + n.to_bytes(2, 'little')
    return bytes([0xfe]) + n.to_bytes(4, 'little')


def cs_read(b, i):
    v = b[i]
    if v < 0xfd:
        return v, i + 1
    size = {0xfd: 2, 0xfe: 4, 0xff: 8}[v]
    return int.from_bytes(b[i + 1:i + 1 + size], 'little'), i + 1 + size


def parse_tx(hx):
    b = bytes.fromhex(hx)
    ver, i = b[:4], 4
    seg = b[4] == 0 and b[5] == 1
    if seg:
        i = 6
    nin, i = cs_read(b, i)
    ins = []
    for _ in range(nin):
        s = i
        i += 36
        ln, i = cs_read(b, i)
        i += ln + 4
        ins.append(b[s:i])
    nout, i = cs_read(b, i)
    outs = []
    for _ in range(nout):
        s = i
        i += 8
        ln, i = cs_read(b, i)
        i += ln
        outs.append(b[s:i])
    wits = [[] for _ in range(nin)]
    if seg:
        for k in range(nin):
            cnt, i = cs_read(b, i)
            for _ in range(cnt):
                ln, i = cs_read(b, i)
                wits[k].append(b[i:i + ln])
                i += ln
    lock = b[i:i + 4]
    require(i + 4 == len(b), 'tx parse length')
    return ver, ins, outs, wits, lock


def ser_seg(ver, ins, outs, wits, lock):
    b = ver + bytes([0, 1]) + cs(len(ins)) + b''.join(ins) + cs(len(outs)) + b''.join(outs)
    for w in wits:
        b += cs(len(w))
        for item in w:
            b += cs(len(item)) + item
    return b + lock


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
    def __init__(self, directory):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        pw = secrets.token_hex(24)
        self.url = 'http://127.0.0.1:%d' % port
        self.auth = 'Basic ' + b64encode(('redteam:' + pw).encode()).decode()
        self.process = subprocess.Popen([
            executable(), '-regtest', '-server=1', '-listen=0', '-connect=0', '-discover=0',
            '-printtoconsole=0', '-fallbackfee=0.0002', '-datadir=' + directory,
            '-rpcport=%d' % port, '-rpcuser=redteam', '-rpcpassword=' + pw],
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


def core_cases(node, cand):
    rpc = node.call
    version = rpc('getnetworkinfo')['subversion']
    for w in ('miner', 'dev'):
        rpc('createwallet', w)
    mine = rpc('getnewaddress', '', 'bech32m', wallet='miner')
    rpc('generatetoaddress', 110, mine)
    n_dev = sum(GROW_DEV if s == 'grow' else SHARED for s, _, _ in CASES)
    dev_addrs = [rpc('getnewaddress', '', 'bech32m', wallet='dev') for _ in range(n_dev)]
    require(len(set(dev_addrs)) == n_dev, 'dev address reuse')
    dests = {a: UTXO_BTC for a in dev_addrs}
    scripts = {}
    for ci, (shape, m, rate) in enumerate(CASES):
        roles = ('orig', 'repl') if shape == 'swap' else ('orig',)
        for k, role in enumerate(roles):
            ws = witness_script(2000 + 2 * ci + k, m)
            require(accurate_sigops(ws) == 20 * m, ['accurate count', m])
            prog = hashlib.sha256(ws).digest()
            addr = segwit_v0_address('bcrt', prog)
            info = rpc('validateaddress', addr)
            require(info.get('isvalid') and info.get('scriptPubKey') == '0020' + prog.hex(), ['p2wsh address', info])
            scripts[(ci, role)] = (ws, addr)
            dests[addr] = UTXO_BTC
    fund_txid = rpc('sendmany', '', dests, wallet='miner')
    rpc('generatetoaddress', 1, mine)
    fund = rpc('decoderawtransaction', rpc('gettransaction', fund_txid, wallet='miner')['hex'])
    by_spk = {o['scriptPubKey']['hex']: o['n'] for o in fund['vout'] if int(round(o['value'] * COIN)) == UTXO_SAT}
    require(len(by_spk) == len(dests), ['funding outputs', len(by_spk), len(dests)])

    def outpoint(addr):
        spk = rpc('validateaddress', addr)['scriptPubKey']
        require(spk in by_spk, ['funding output missing', addr])
        return (fund_txid, by_spk[spk], spk)

    dev_pts = [outpoint(a) for a in dev_addrs]
    change_spk = bytes.fromhex(rpc('validateaddress', rpc('getnewaddress', '', 'bech32m', wallet='dev'))['scriptPubKey'])
    require(len(change_spk) == 34 and change_spk[0] == 0x51, 'P2TR change')

    def assemble(pts, wsmap, total, fee):
        ins = [(t, v) for t, v, _ in pts]
        prevtxs = [{'txid': t, 'vout': v, 'scriptPubKey': s, 'amount': UTXO_BTC} for t, v, s in pts]
        hx = ser_tx(ins, [(total - fee, change_spk)])
        r = rpc('signrawtransactionwithwallet', hx, prevtxs, 'DEFAULT', wallet='dev')
        if not wsmap:
            require(r.get('complete'), ['device signing incomplete', r.get('errors')])
            out = r['hex']
        else:
            errs = r.get('errors') or []
            foreign = {(pts[i][0], pts[i][1]) for i in wsmap}
            require(not r.get('complete') and errs and all((e.get('txid'), e.get('vout')) in foreign for e in errs),
                    ['device signing errors', errs])
            ver, tins, touts, wits, lock = parse_tx(r['hex'])
            for i in range(len(pts)):
                if i in wsmap:
                    wits[i] = [wsmap[i]]
                else:
                    require(wits[i], ['device witness missing', i])
            out = ser_seg(ver, tins, touts, wits, lock).hex()
        d = rpc('decoderawtransaction', out)
        return out, d['weight'], d['txid']

    def run_case(ci, shape, m, rate, dev):
        label = '%s-m%d-r%d' % (shape, m, rate)
        ws_o, addr_o = scripts[(ci, 'orig')]
        p_o = outpoint(addr_o)
        o_pts = dev[:SHARED] + [p_o]
        o_ws = {SHARED: ws_o}
        s_o = accurate_sigops(ws_o)
        total_o = len(o_pts) * UTXO_SAT
        _, w_o, _ = assemble(o_pts, o_ws, total_o, 1000)
        fee_o = rate * vs(w_o, BPS, s_o)
        hx_o, w_o2, txid_o = assemble(o_pts, o_ws, total_o, fee_o)
        require(w_o2 == w_o, ['original weight moved with fee', label])
        rpc('sendrawtransaction', hx_o, 0)
        v_o = rpc('getmempoolentry', txid_o)['vsize']
        require(v_o == vs(w_o, BPS, s_o), ['C1 original vsize', label, v_o, w_o, s_o])
        if shape == 'grow':
            r_pts, r_ws, s_r = dev[:GROW_DEV], {}, 0
        else:
            ws_r, addr_r = scripts[(ci, 'repl')]
            r_pts, r_ws = dev[:SHARED] + [outpoint(addr_r)], {SHARED: ws_r}
            s_r = accurate_sigops(ws_r)
        total_r = len(r_pts) * UTXO_SAT

        def tma(fee):
            hx, w, _ = assemble(r_pts, r_ws, total_r, fee)
            return rpc('testmempoolaccept', [hx], 0)[0], w

        _, w_r, _ = assemble(r_pts, r_ws, total_r, 1000)
        v_r_est = vs(w_r, BPS, s_r)
        lo, hi = fee_o, 2 * need(fee_o, v_o, v_r_est) + 1000
        r_lo, _ = tma(lo)
        r_hi, _ = tma(hi)
        require(not r_lo['allowed'] and r_hi['allowed'], ['search bounds', label, r_lo, r_hi])
        while hi - lo > 1:
            mid = (lo + hi) // 2
            r, _ = tma(mid)
            if r['allowed']:
                hi = mid
            else:
                require(r.get('reject-reason') == 'insufficient fee', ['search refusal', label, mid, r])
                lo = mid
        core_need = hi
        r_need, w_r2 = tma(core_need)
        require(w_r2 == w_r, ['replacement weight moved with fee', label])
        v_r = r_need['vsize']
        require(v_r == v_r_est, ['C1 replacement vsize', label, v_r, w_r, s_r])
        require(need(fee_o, v_o, v_r) == core_need, ['C1 formula', label, fee_o, v_o, v_r, core_need])
        r_minus, _ = tma(core_need - 1)
        require(not r_minus['allowed'], ['need-1 admitted', label])

        dev_in = [(bytes.fromhex(s), None) for _, _, s in dev[:SHARED]]
        spk_o = bytes.fromhex(p_o[2])
        r_in = [(bytes.fromhex(s), r_ws.get(i)) for i, (_, _, s) in enumerate(r_pts)]
        cls_r = [cand.classify(spk, ws) for spk, ws in r_in]
        require(None not in cls_r and sum(cls_r) == s_r, ['sigma-w replacement class', label, cls_r, s_r])

        def o_classes(ws):
            return [cand.classify(spk, w) for spk, w in dev_in + [(spk_o, ws)]]

        def sigma_w(ws):
            c = o_classes(ws)
            s_p = sum(x for x in c if x is not None)
            return cand.quote(fee_o, cand.vsize(w_o, s_p, BPS), cand.vsize(w_r, s_r, BPS))

        def sigma_w_s(ws):
            c = o_classes(ws)
            if None in c:
                return None
            return cand.quote(fee_o, cand.vsize(w_o, sum(c), BPS), cand.vsize(w_r, s_r, BPS))

        forged = witness_script(0, 0)
        require(o_classes(ws_o)[-1] == s_o, ['sigma-w original class', label])
        disp_omit, disp_forged, disp_full = sigma_w(None), sigma_w(forged), sigma_w(ws_o)
        require(disp_omit == disp_forged, ['forged differs from withheld', label, disp_omit, disp_forged])
        require(disp_omit < total_r - 1000, ['display exceeds inputs', label, disp_omit])
        r_omit, _ = tma(disp_omit)
        r_full, _ = tma(disp_full)
        require(r_omit['allowed'] and disp_omit >= core_need, ['C2 withheld-script display refused', label, disp_omit, core_need])
        require(r_full['allowed'] and disp_full == core_need, ['C2 supplied-script display not exact', label, disp_full, core_need])
        s_omit, s_forged, s_full = sigma_w_s(None), sigma_w_s(forged), sigma_w_s(ws_o)
        require(s_omit is None and s_forged is None and s_full == core_need, ['C3 sigma-w-s', label, s_omit, s_forged, s_full])
        repl_only_ok = all(cand.t683_input_ok(spk) for spk, _ in r_in)
        both_ok = repl_only_ok and all(cand.t683_input_ok(spk) for spk, _ in dev_in + [(spk_o, None)])
        require(not both_ok, ['C4 v0.5 sigma both-tx scope quoted', label])
        require(repl_only_ok == (shape == 'grow'), ['C4 replacement-only scope', label, repl_only_ok])
        sigma_repl = None
        if repl_only_ok:
            disp_sigma = need(fee_o, cdiv(w_o, 4), cdiv(w_r, 4))
            require(disp_sigma == disp_omit, ['C4 sigma != sigma-w in grow case', label, disp_sigma, disp_omit])
            sigma_repl = disp_sigma - core_need
        return {'case': label, 'shape': shape, 'hidden_checkmultisig': m, 'rate_sat_per_vb': rate,
                'original_weight_wu': w_o, 'original_weight_vsize': cdiv(w_o, 4), 'original_core_vsize': v_o,
                'original_sigop_cost': s_o, 'prior_fee_sat': fee_o, 'replacement_weight_wu': w_r,
                'replacement_core_vsize': v_r, 'replacement_sigop_cost': s_r, 'core_need_sat': core_need,
                'sigma_w_script_withheld_sat': disp_omit, 'sigma_w_overquote_sat': disp_omit - core_need,
                'sigma_w_ratio_milli': 1000 * disp_omit // core_need, 'sigma_w_script_supplied_sat': disp_full,
                'sigma_w_s_withheld_without_script': True, 'v05_sigma_both_scope_withheld': True,
                'v05_sigma_replacement_only_overquote_sat': sigma_repl}

    rows, cursor = [], 0
    for ci, (shape, m, rate) in enumerate(CASES):
        n = GROW_DEV if shape == 'grow' else SHARED
        rows.append(run_case(ci, shape, m, rate, dev_pts[cursor:cursor + n]))
        cursor += n
    return version, rows


def grid():
    st = {'points': 0, 'sigma_w_under': 0, 'sigma_w_over_points': 0, 'sigma_w_max_over_sat': 0,
          'sigma_w_max_ratio_milli': 0, 'sigma_w_s_under': 0, 'sigma_w_s_withheld': 0, 'sigma_w_s_quoted': 0,
          'sigma_w_s_exact_points': 0, 'sigma_w_s_exact_fail': 0, 'sigma_w_s_max_ratio_milli_20_20': 0}
    for wp in range(300, 4001, 101):
        for dw in (-200, 0, 600, 3000):
            wr = wp + dw
            if wr < 200:
                continue
            for sp in (0, 1, 20, 400, 3000):
                for known in (True, False):
                    sp_dev = sp if known else 0
                    for sr in (0, 1, 400, 3000):
                        for h in (0, 3):
                            for rate in (1, 2, 25, 1000):
                                for bl, bh in INTERVALS:
                                    for beta in sorted({bl, bh, 20}):
                                        v_o = vs(wp, beta, sp)
                                        fee = rate * v_o
                                        core = need(fee, v_o, vs(wr, beta, sr))
                                        q = need(fee, vs(wp - h, bl, sp_dev), vs(wr + h, bh, sr))
                                        ratio = 1000 * q // core
                                        st['points'] += 1
                                        if q < core:
                                            st['sigma_w_under'] += 1
                                        if q > core:
                                            st['sigma_w_over_points'] += 1
                                        st['sigma_w_max_over_sat'] = max(st['sigma_w_max_over_sat'], q - core)
                                        st['sigma_w_max_ratio_milli'] = max(st['sigma_w_max_ratio_milli'], ratio)
                                        if not known:
                                            st['sigma_w_s_withheld'] += 1
                                            continue
                                        st['sigma_w_s_quoted'] += 1
                                        if q < core:
                                            st['sigma_w_s_under'] += 1
                                        if bl == bh == 20:
                                            st['sigma_w_s_max_ratio_milli_20_20'] = max(
                                                st['sigma_w_s_max_ratio_milli_20_20'], ratio)
                                            if h == 0:
                                                st['sigma_w_s_exact_points'] += 1
                                                if q != core:
                                                    st['sigma_w_s_exact_fail'] += 1
    require(st['sigma_w_under'] == 0, ['C5 sigma-w underquote', st])
    require(st['sigma_w_s_under'] == 0, ['C5 sigma-w-s underquote', st])
    require(st['sigma_w_s_exact_fail'] == 0, ['C5 sigma-w-s exact-size mismatch', st])
    require(st['sigma_w_max_ratio_milli'] > 10000, ['C5 no large sigma-w overquote', st])
    return st


def main():
    cand, cand_sha = load_candidate()
    g = grid()
    tmp = tempfile.mkdtemp(prefix='rt-sigmaw-')
    node = Node(tmp)
    try:
        node.ready()
        version, rows = core_cases(node, cand)
    finally:
        node.close()
        shutil.rmtree(tmp, ignore_errors=True)
    require(len(rows) == len(CASES), 'row count')
    over = [r for r in rows if r['sigma_w_overquote_sat'] > 0]
    require(len(over) == len(rows), ['C2 sigma-w did not overquote every withheld-script case', rows])
    grow = [r for r in rows if r['shape'] == 'grow']
    require(all((r['v05_sigma_replacement_only_overquote_sat'] or 0) > 0 for r in grow), ['C4 grow overquote', grow])
    worst = max(rows, key=lambda r: r['sigma_w_ratio_milli'])
    repl_over = max(r['v05_sigma_replacement_only_overquote_sat'] for r in grow)
    out = {
        'schema': 'sitoshi/redteam-r57-sigma-w-prior-bound/1',
        'core': version,
        'target': ARCH + ' (Architect Turn 694)',
        'target_sha256': cand_sha,
        'finding': ('sigma-w counts unverifiable ORIGINAL inputs as 0 sigops. The quote stays at or above Core need '
                    'but has no upper bound: a coordinator that withholds the original P2WSH script inflates the '
                    'displayed minimum fee by up to Core-vsize / weight-vsize of the original.'),
        'fix_sigma_w_s': ('Apply the sigma-w input classes to BOTH transactions: any unverifiable input in the original '
                          'or the replacement withholds the quote. With exact sizes at [20,20] the quote equals Core need.'),
        'v05_note': ('v0.5 sigma must check witness v1+ inputs of both transactions (Turn 695 lift scope; Turn 692 '
                     'check_pair). Checked on the replacement only, it overquotes the grow cases.'),
        'cases': len(rows),
        'sigma_w_overquoted': len(over),
        'worst': worst,
        'v05_sigma_replacement_only_max_overquote_sat': repl_over,
        'rows': rows,
        'grid': g,
        'scope': 'Fee display only; no underquote; consensus, R5.4 (v0.4), R8 and R9.1 unaffected. Default -bytespersigop=20.',
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.monotonic() - T0, 1),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS Red-Team sigma-w prior bound: %s; %d Core cases: original script withheld -> sigma-w admitted and '
          'overquoted %d/%d (worst %s: shown %d sat, Core need %d, over %d, %.2fx); script supplied -> display == '
          'need %d/%d; sigma-w-s withholds %d/%d (forged too); v0.5 sigma both-tx scope withholds %d/%d, '
          'replacement-only scope overquotes %d/%d grow cases (max %d sat); grid %d points: sigma-w under 0, '
          'max ratio %.2fx; sigma-w-s under 0, exact-size mismatches 0/%d; %.1fs' % (
              version, len(rows), len(over), len(rows), worst['case'], worst['sigma_w_script_withheld_sat'],
              worst['core_need_sat'], worst['sigma_w_overquote_sat'], worst['sigma_w_ratio_milli'] / 1000.0,
              len(rows), len(rows), len(rows), len(rows), len(rows), len(rows), len(grow), len(grow), repl_over,
              g['points'], g['sigma_w_max_ratio_milli'] / 1000.0, g['sigma_w_s_exact_points'],
              out['wall_seconds']))


if __name__ == '__main__':
    main()
