#!/usr/bin/env python3
'''Red-Team audit of the Turn 675 fix g4o-s-sigma: sigops hidden in a co-signer's P2WSH input.

g4o-s-sigma sizes a sweep as ceil(max(W, 20*S)/4) with S = 4 x the legacy sigop count of the signed OUTPUTS.
Bitcoin Core 28 GetTransactionSigOpCost also counts the inputs: P2WPKH adds 1, a P2WSH input adds the ACCURATE
sigop count of its witness script (scale 1), and P2SH adds 4 x its redeem script count. No signature commits to
a P2WSH witness script, and the device never sees it. A co-signer can spend a P2WSH output whose script is
  <2-byte tag> OP_DROP OP_0 OP_IF OP_CHECKMULTISIG x m OP_ENDIF OP_1
The IF branch never runs, but each CHECKMULTISIG still counts 20, so m = 20 adds 400 sigop cost (8,000 WU of
policy size) from a 31-byte witness script.

  C1  Core 28 regtest: 2 and 13 device Taproot inputs (DEFAULT) + 1 co-signer P2WSH input with m = 0, 5, 20 hidden
      CHECKMULTISIGs, at 2 and 25 sat/vB. Each case binary-searches Core's minimum replacement fee and tests
      g4o-s, g4o-s-sigma and the proposed sigma-ws.
  C2  Core's measured minimum must equal the integer RBF formula at Core's reported vsizes, and those vsizes must
      equal ceil(max(W, 20*(outputs + inputs sigop cost))/4).
  C3  Controls: a co-signer P2WPKH input (sigop cost 1) at 2 and 13 device inputs, 2 and 25 sat/vB.
  C4  sigma-ws refuses a forged zero-sigop witness script, because its SHA-256 doesn't match the committed program.
  C5  Integer grid: sigma underquotes only when hidden input sigops exist; sigma-ws never underquotes.

sigma-ws: S = 4*legacy(outputs) + sum over inputs of {P2TR: 0, P2WPKH: 1, P2WSH: accurate(ws) with
SHA256(ws) == program}. Any other input type, or a P2WSH input without a matching script, makes the device refuse
to display. Every prevout scriptPubKey is committed by the device's BIP-341 signature (sha_scriptpubkeys), so the
classification uses committed data only. Fee display only; funds are not at risk; R5.4 (v0.4) and R8 are unaffected.
'''
import hashlib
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

VERIFY = 'python3 implementation/redteam/sweep_0102_r57_sigma_input_sigop_audit.py'
COIN = 100_000_000
UTXO_SAT = 1_000_000
BPS = 20
ATTACK = [(n, m, rate) for n in (2, 13) for m in (0, 5, 20) for rate in (2, 25)]
CONTROL = [(n, rate) for n in (2, 13) for rate in (2, 25)]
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
    '''Core 28 single-conflict replacement at 1,000 sat/kvB min relay and incremental relay fee (Turn 675 C2).'''
    q = (1000 * fee) // v
    return max(V, fee + V, cdiv((q + 1) * V, 1000))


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


def legacy_sigops(script):
    count = 0
    for op in _ops(script):
        if op in (0xac, 0xad):
            count += 1
        elif op in (0xae, 0xaf):
            count += 20
    return count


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


def input_kind(spk):
    if len(spk) == 34 and spk[0] == 0x51 and spk[1] == 0x20:
        return 'p2tr'
    if len(spk) == 22 and spk[0] == 0 and spk[1] == 0x14:
        return 'p2wpkh'
    if len(spk) == 34 and spk[0] == 0 and spk[1] == 0x20:
        return 'p2wsh'
    return 'other'


def sigma_S(out_spks):
    '''Turn 675 g4o-s-sigma: outputs only.'''
    return 4 * sum(legacy_sigops(s) for s in out_spks)


def sigma_ws_S(out_spks, inputs):
    '''Proposed sigma-ws. inputs = [(committed prevout spk, coordinator-supplied witness script or None)].
    Returns None when the device must refuse to display a quote.'''
    S = sigma_S(out_spks)
    for spk, ws in inputs:
        kind = input_kind(spk)
        if kind == 'p2tr':
            continue
        if kind == 'p2wpkh':
            S += 1
            continue
        if kind == 'p2wsh' and ws is not None and hashlib.sha256(ws).digest() == spk[2:]:
            S += accurate_sigops(ws)
            continue
        return None
    return S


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


def core_cases(node):
    rpc = node.call
    version = rpc('getnetworkinfo')['subversion']
    for w in ('miner', 'dev', 'cosigner'):
        rpc('createwallet', w)
    mine = rpc('getnewaddress', '', 'bech32m', wallet='miner')
    rpc('generatetoaddress', 110, mine)
    n_dev = sum(n for n, _, _ in ATTACK) + sum(n for n, _ in CONTROL)
    dev_addrs = [rpc('getnewaddress', '', 'bech32m', wallet='dev') for _ in range(n_dev)]
    require(len(set(dev_addrs)) == n_dev, 'dev address reuse')
    dests = {a: 0.01 for a in dev_addrs}
    scripts = {}
    for ci, (n, m, rate) in enumerate(ATTACK):
        ws = witness_script(1000 + ci, m)
        require(accurate_sigops(ws) == 20 * m, ['accurate count', m])
        prog = hashlib.sha256(ws).digest()
        addr = segwit_v0_address('bcrt', prog)
        info = rpc('validateaddress', addr)
        require(info.get('isvalid') and info.get('scriptPubKey') == '0020' + prog.hex(), ['p2wsh address', info])
        scripts[ci] = (ws, addr)
        dests[addr] = 0.01
    cos_addrs = [rpc('getnewaddress', '', 'bech32', wallet='cosigner') for _ in CONTROL]
    for a in cos_addrs:
        dests[a] = 0.01
    fund_txid = rpc('sendmany', '', dests, wallet='miner')
    rpc('generatetoaddress', 1, mine)
    fund = rpc('decoderawtransaction', rpc('gettransaction', fund_txid, wallet='miner')['hex'])
    by_spk = {o['scriptPubKey']['hex']: o['n'] for o in fund['vout'] if int(round(o['value'] * COIN)) == UTXO_SAT}

    def outpoint(addr):
        spk = rpc('validateaddress', addr)['scriptPubKey']
        require(spk in by_spk, ['funding output missing', addr])
        return (fund_txid, by_spk[spk], spk)

    dev_pts = [outpoint(a) for a in dev_addrs]
    change_spk = bytes.fromhex(rpc('validateaddress', rpc('getnewaddress', '', 'bech32m', wallet='dev'))['scriptPubKey'])
    require(legacy_sigops(change_spk) == 0, 'P2TR change carries no legacy sigops')

    def run_case(n, dev_ins, foreign, ws, rate, label):
        ins = [(t, v) for t, v, _ in dev_ins] + [(foreign[0], foreign[1])]
        spks = [s for _, _, s in dev_ins] + [foreign[2]]
        prevtxs = [{'txid': t, 'vout': v, 'scriptPubKey': s, 'amount': 0.01} for (t, v), s in zip(ins, spks)]
        total = (n + 1) * UTXO_SAT

        def build(fee):
            hx = ser_tx(ins, [(total - fee, change_spk)])
            r = rpc('signrawtransactionwithwallet', hx, prevtxs, 'DEFAULT', wallet='dev')
            if ws is not None:
                errs = r.get('errors') or []
                require(not r.get('complete') and errs and
                        all((e.get('txid'), e.get('vout')) == (foreign[0], foreign[1]) for e in errs),
                        ['dev signing errors', label, errs])
                ver, tins, touts, wits, lock = parse_tx(r['hex'])
                require(all(wits[i] for i in range(n)), ['device witnesses missing', label])
                wits[n] = [ws]
                out = ser_seg(ver, tins, touts, wits, lock).hex()
            else:
                r2 = rpc('signrawtransactionwithwallet', r['hex'], prevtxs, 'ALL', wallet='cosigner')
                require(r2.get('complete'), ['cosigner sign', label, r2.get('errors')])
                out = r2['hex']
            d = rpc('decoderawtransaction', out)
            return out, d['weight'], d['txid']

        def tma(fee):
            hx, w, _ = build(fee)
            return rpc('testmempoolaccept', [hx], 0)[0], w

        out_spks = [change_spk]
        S_true = sigma_S(out_spks) + (accurate_sigops(ws) if ws is not None else 1)
        _, W0, _ = build(rate * 400)
        F = rate * cdiv(max(W0, BPS * S_true), 4)
        hx, Wp, txid = build(F)
        rpc('sendrawtransaction', hx, 0)
        v_core = rpc('getmempoolentry', txid)['vsize']
        require(v_core == cdiv(max(Wp, BPS * S_true), 4), ['C2 prior vsize', label, v_core, Wp, S_true])
        lo, hi = F, 2 * F + 4 * v_core + 1000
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
        r_need, Wr = tma(core_need)
        V_core = r_need['vsize']
        require(V_core == cdiv(max(Wr, BPS * S_true), 4), ['C2 replacement vsize', label, V_core, Wr, S_true])
        require(need(F, v_core, V_core) == core_need, ['C2 formula', label, F, v_core, V_core, core_need])

        s_sig = sigma_S(out_spks)
        committed = [(bytes.fromhex(s), None) for s in spks[:n]]
        fspk = bytes.fromhex(foreign[2])
        s_ws = sigma_ws_S(out_spks, committed + [(fspk, ws)])
        require(s_ws == S_true, ['sigma-ws count', label, s_ws, S_true])
        forged_refused = no_script_refused = None
        if ws is not None:
            forged_refused = sigma_ws_S(out_spks, committed + [(fspk, witness_script(0, 0))]) is None
            no_script_refused = sigma_ws_S(out_spks, committed + [(fspk, None)]) is None
            require(forged_refused and no_script_refused, ['C4 sigma-ws accepted a forged or missing script', label])
        disp_g = need(F, cdiv(Wp, 4), cdiv(Wr, 4))
        disp_s = need(F, cdiv(max(Wp, BPS * s_sig), 4), cdiv(max(Wr, BPS * s_sig), 4))
        disp_w = need(F, cdiv(max(Wp, BPS * s_ws), 4), cdiv(max(Wr, BPS * s_ws), 4))
        rg, _ = tma(disp_g)
        rs, _ = tma(disp_s)
        rw, _ = tma(disp_w)
        rm, _ = tma(core_need - 1)
        require(not rm['allowed'], ['need-1 admitted', label])
        require(rw['allowed'] and disp_w >= core_need, ['sigma-ws refused', label, disp_w, core_need, rw])
        require(rg['allowed'] == (disp_g >= core_need), ['g4o-s order', label, disp_g, core_need])
        require(rs['allowed'] == (disp_s >= core_need), ['sigma order', label, disp_s, core_need])
        return {'case': label, 'device_inputs': n, 'rate_sat_per_vb': rate, 'weight_wu': Wr,
                'true_sigop_cost': S_true, 'weight_vsize': cdiv(Wr, 4), 'core_vsize': V_core,
                'prior_fee_sat': F, 'core_need_sat': core_need,
                'g4o_s_display_sat': disp_g, 'g4o_s_admitted': rg['allowed'],
                'sigma_display_sat': disp_s, 'sigma_admitted': rs['allowed'],
                'sigma_underquote_sat': max(0, core_need - disp_s),
                'sigma_refusal_reason': rs.get('reject-reason', ''),
                'sigma_ws_display_sat': disp_w, 'sigma_ws_admitted': rw['allowed'],
                'sigma_ws_overquote_sat': disp_w - core_need,
                'forged_script_refused': forged_refused, 'missing_script_refused': no_script_refused}

    rows, cursor = [], 0
    for ci, (n, m, rate) in enumerate(ATTACK):
        ws, addr = scripts[ci]
        row = run_case(n, dev_pts[cursor:cursor + n], outpoint(addr), ws, rate, 'p2wsh-m%d' % m)
        row['hidden_checkmultisig'] = m
        rows.append(row)
        cursor += n
    for k, (n, rate) in enumerate(CONTROL):
        row = run_case(n, dev_pts[cursor:cursor + n], outpoint(cos_addrs[k]), None, rate, 'p2wpkh-control')
        row['hidden_checkmultisig'] = None
        rows.append(row)
        cursor += n
    return version, rows


def grid():
    res = {'points': 0, 'sigma_under': 0, 'sigma_under_without_hidden': 0, 'sigma_max_under_sat': 0,
           'sigma_ws_under': 0, 'sigma_ws_max_over_sat': 0}
    for W in range(300, 4001, 17):
        for so in (0, 4, 80, 160, 320):
            for sh in range(0, 801, 40):
                S = so + sh
                v = cdiv(max(W, BPS * S), 4)
                for h_lo, h_hi in ((0, 0), (1, 13), (13, 13)):
                    w_lo, w_hi = W - h_lo, W + h_hi
                    for r in (1, 2, 7, 25, 400):
                        F = r * v
                        core = need(F, v, v)
                        sg = need(F, cdiv(max(w_lo, BPS * so), 4), cdiv(max(w_hi, BPS * so), 4))
                        sw = need(F, cdiv(max(w_lo, BPS * S), 4), cdiv(max(w_hi, BPS * S), 4))
                        res['points'] += 1
                        if sg < core:
                            res['sigma_under'] += 1
                            res['sigma_max_under_sat'] = max(res['sigma_max_under_sat'], core - sg)
                            if sh == 0:
                                res['sigma_under_without_hidden'] += 1
                        if sw < core:
                            res['sigma_ws_under'] += 1
                        res['sigma_ws_max_over_sat'] = max(res['sigma_ws_max_over_sat'], sw - core)
    require(res['sigma_under'] > 0, ['C5 no sigma gap', res])
    require(res['sigma_under_without_hidden'] == 0, ['C5 sigma gap without hidden input sigops', res])
    require(res['sigma_ws_under'] == 0, ['C5 sigma-ws underquotes', res])
    return res


def main():
    g = grid()
    tmp = tempfile.mkdtemp(prefix='rt-insigop-')
    node = Node(tmp)
    try:
        node.ready()
        version, rows = core_cases(node)
    finally:
        node.close()
        shutil.rmtree(tmp, ignore_errors=True)
    attack = [r for r in rows if r['hidden_checkmultisig'] is not None]
    control = [r for r in rows if r['hidden_checkmultisig'] is None]
    for r in attack:
        if r['hidden_checkmultisig'] == 0:
            require(r['g4o_s_admitted'] and r['sigma_admitted'], ['m=0 control refused', r])
    broken = [r for r in attack if not r['sigma_admitted']]
    require(broken, ['no Core-refused sigma display', attack])
    require(all(r['sigma_refusal_reason'] == 'insufficient fee' for r in broken), ['refusal reasons', broken])
    require(all(BPS * r['true_sigop_cost'] > r['weight_wu'] for r in broken), ['gap without sigop excess', broken])
    require(all(r['g4o_s_display_sat'] == r['sigma_display_sat'] for r in attack), 'sigma != g4o-s with P2TR outputs')
    require(all(r['sigma_ws_admitted'] for r in rows), 'sigma-ws refused')
    require(all(r['sigma_admitted'] and r['g4o_s_admitted'] for r in control), ['P2WPKH control refused', control])
    worst = max(broken, key=lambda r: r['sigma_underquote_sat'])
    out = {
        'schema': 'sitoshi/redteam-r57-sigma-input-sigops/1',
        'core': version,
        'scope': 'Fee display only; funds are not at risk; R5.4 (v0.4) and R8 are unaffected. Default -bytespersigop=20.',
        'finding': ('g4o-s-sigma (Turn 675) counts output sigops only; Core 28 also counts P2WSH witness-script '
                    'sigops, which no signature commits to and the device never sees.'),
        'proposed_fix_sigma_ws': ('S = 4*legacy(outputs) + sum(P2TR 0, P2WPKH 1, P2WSH accurate(ws) with '
                                  'SHA256(ws) == committed program); refuse to display for any other input.'),
        'core_cases': len(rows),
        'sigma_refused_cases': len(broken),
        'sigma_worst': worst,
        'sigma_ws_admitted': sum(r['sigma_ws_admitted'] for r in rows),
        'sigma_ws_max_overquote_sat': max(r['sigma_ws_overquote_sat'] for r in rows),
        'forged_scripts_refused': sum(1 for r in attack if r['forged_script_refused']),
        'rows': rows,
        'grid': g,
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.monotonic() - T0, 1),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS Red-Team sigma input sigops: %s; sigma refused in %d/%d attack cases (worst %d device inputs, '
          'm=%d: core %d vB vs weight %d vB, display %d sat, need %d sat, short %d); sigma-ws admitted %d/%d '
          '(max overquote %d sat); forged scripts refused %d/%d; P2WPKH controls %d/%d admitted; grid %d points: '
          'sigma under %d (0 without hidden sigops), sigma-ws under 0; %.1fs' % (
              version, len(broken), len(attack), worst['device_inputs'], worst['hidden_checkmultisig'],
              worst['core_vsize'], worst['weight_vsize'], worst['sigma_display_sat'], worst['core_need_sat'],
              worst['sigma_underquote_sat'], out['sigma_ws_admitted'], len(rows), out['sigma_ws_max_overquote_sat'],
              out['forged_scripts_refused'], len(attack), len(control), len(control), g['points'],
              g['sigma_under'], out['wall_seconds']))


if __name__ == '__main__':
    main()
