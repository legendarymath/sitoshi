#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0102 R5.7-g4o-s: the fee display sizes by weight, Core 28 by sigop-adjusted vsize.

Every R5.7 display rule (g4, g4o, g4o-m and Turn 668's g4o-s) bounds the prior size from below and the replacement
size from above using witness weight only: v_lo = ceil(W_est/4). Bitcoin Core 28 sizes a transaction for relay and
RBF as vsize = ceil(max(weight, 20 * sigop_cost) / 4) (-bytespersigop=20). Legacy sigops in output scriptPubKeys
count x4, and an OP_CHECKMULTISIG in an output counts 20, so one standard 1-of-1 bare-multisig output (46 bytes,
184 WU) adds 1,600 WU of sigop size. Core 28 relays bare multisig by default.

  C1  Core 28 regtest, one signer, DEFAULT signatures only, so the witness bound is exact and only sigops move:
      2 and 13 Taproot inputs x 0, 1, 2, 4 bare-multisig payee outputs x 2 and 25 sat per weight-vB. For each
      case it binary-searches Core's least admitted replacement fee and tests the g4o-s display, the proposed
      g4o-s-sigma display and an accurate-count mutant (CHECKMULTISIG counted as its key count) against Core.
  C2  Core's measured need must equal the integer RBF formula evaluated at Core's own reported vsizes.
  C3  Exhaustive integer grid over (W, S, F, signature headroom): g4o-s underquotes only when 20*S exceeds W;
      g4o-s-sigma never underquotes and equals g4o-s whenever 20*S <= W_est.

g4o-s-sigma: v_lo = ceil(max(W_est, 20*S)/4) and V = ceil(max(W_q, 20*S)/4), where S = 4 x Core's legacy
(non-accurate) sigop count over the signed outputs: OP_CHECKSIG(VERIFY) = 1, OP_CHECKMULTISIG(VERIFY) = 20.
SIT-BIP-0102 inputs are witness-only, so their scriptSigs add 0. Fee display only; funds are not at risk.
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

VERIFY = 'python3 implementation/redteam/sweep_0102_r57_g4os_sigop_vsize_audit.py'
COIN = 100_000_000
UTXO_SAT = 1_000_000
PAYEE_SAT = 1_000
BYTES_PER_SIGOP = 20
SHAPES = [(n, k, rate) for n in (2, 13) for k in (0, 1, 2, 4) for rate in (2, 25)]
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


def legacy_sigops(spk):
    i, count = 0, 0
    while i < len(spk):
        op = spk[i]
        i += 1
        if 1 <= op <= 75:
            i += op
        elif op == 76:
            i += 1 + spk[i]
        elif op == 77:
            i += 2 + int.from_bytes(spk[i:i + 2], 'little')
        elif op == 78:
            i += 4 + int.from_bytes(spk[i:i + 4], 'little')
        elif op in (0xac, 0xad):
            count += 1
        elif op in (0xae, 0xaf):
            count += 20
    return count


def multisig_spk(i):
    pk = b'\x02' + hashlib.sha256(b'sitoshi-redteam-sigop-%d' % i).digest()
    return bytes([0x51, 0x21]) + pk + bytes([0x51, 0xae])


def ser_tx(ins, outs):
    b = (2).to_bytes(4, 'little') + bytes([len(ins)])
    for txid, vout in ins:
        b += bytes.fromhex(txid)[::-1] + vout.to_bytes(4, 'little') + b'\x00' + bytes.fromhex('fdffffff')
    b += bytes([len(outs)])
    for value, spk in outs:
        b += value.to_bytes(8, 'little') + bytes([len(spk)]) + spk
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


def core_cases(node):
    rpc = node.call
    version = rpc('getnetworkinfo')['subversion']
    for w in ('miner', 'dev'):
        rpc('createwallet', w)
    mine = rpc('getnewaddress', '', 'bech32m', wallet='miner')
    rpc('generatetoaddress', 110, mine)
    total_inputs = sum(n for n, _, _ in SHAPES)
    dests = {}
    while len(dests) < total_inputs:
        dests[rpc('getnewaddress', '', 'bech32m', wallet='dev')] = 0.01
    rpc('sendmany', '', dests, wallet='miner')
    rpc('generatetoaddress', 1, mine)
    utxos = sorted(rpc('listunspent', 1, 9999999, wallet='dev'), key=lambda u: (u['txid'], u['vout']))
    utxos = [u for u in utxos if int(round(u['amount'] * COIN)) == UTXO_SAT]
    require(len(utxos) == total_inputs, ['utxos', len(utxos), total_inputs])
    change_addr = rpc('getnewaddress', '', 'bech32m', wallet='dev')
    change_spk = bytes.fromhex(rpc('getaddressinfo', change_addr, wallet='dev')['scriptPubKey'])
    require(legacy_sigops(change_spk) == 0, 'P2TR change must carry no legacy sigops')

    rows, cursor = [], 0
    for n, k, rate in SHAPES:
        ins = [(u['txid'], u['vout']) for u in utxos[cursor:cursor + n]]
        cursor += n
        payees = [(PAYEE_SAT, multisig_spk(i)) for i in range(k)]
        S = 4 * sum(legacy_sigops(spk) for _, spk in payees)
        S_acc = 4 * k
        total = n * UTXO_SAT

        def build(fee):
            outs = payees + [(total - k * PAYEE_SAT - fee, change_spk)]
            r = rpc('signrawtransactionwithwallet', ser_tx(ins, outs), [], 'DEFAULT', wallet='dev')
            require(r.get('complete'), ['sign incomplete', r.get('errors')])
            d = rpc('decoderawtransaction', r['hex'])
            return r['hex'], d['weight'], d['txid']

        def tma(fee):
            hx, w, _ = build(fee)
            return rpc('testmempoolaccept', [hx], 0)[0], w

        _, Wp, _ = build(rate * 400)
        v_w = cdiv(Wp, 4)
        v_pred = cdiv(max(Wp, BYTES_PER_SIGOP * S), 4)
        f_dev = rate * v_w
        r0, _ = tma(f_dev)
        if not r0['allowed']:
            require(r0.get('reject-reason', '') != 'bare-multisig', ['Core refused bare multisig by default', version])
            require(r0.get('reject-reason', '').startswith('min relay fee not met'), ['prior refusal', n, k, rate, r0])
        first = {'fee_sat': f_dev, 'allowed': r0['allowed'], 'reason': r0.get('reject-reason', '')}
        F = f_dev if r0['allowed'] else rate * v_pred
        hx, w2, txid = build(F)
        require(w2 == Wp, ['weight moved with fee', w2, Wp])
        rpc('sendrawtransaction', hx, 0)
        v_core = rpc('getmempoolentry', txid)['vsize']
        require(v_core == v_pred, ['prior vsize', n, k, v_core, v_pred, Wp, S])

        lo, hi = F, 2 * F + 4 * v_core + 1000
        r_lo, _ = tma(lo)
        r_hi, Wr = tma(hi)
        require(not r_lo['allowed'] and r_hi['allowed'], ['search bounds', n, k, rate, r_lo, r_hi])
        while hi - lo > 1:
            mid = (lo + hi) // 2
            r, _ = tma(mid)
            if r['allowed']:
                hi = mid
            else:
                require(r.get('reject-reason') == 'insufficient fee', ['search refusal', n, k, mid, r])
                lo = mid
        core_need = hi
        r_need, _ = tma(core_need)
        V_core = r_need['vsize']
        require(V_core == cdiv(max(Wr, BYTES_PER_SIGOP * S), 4), ['replacement vsize', n, k, V_core, Wr, S])
        require(need(F, v_core, V_core) == core_need, ['C2 formula', n, k, rate, F, v_core, V_core, core_need])

        disp = need(F, cdiv(Wp, 4), cdiv(Wr, 4))
        sig = need(F, cdiv(max(Wp, BYTES_PER_SIGOP * S), 4), cdiv(max(Wr, BYTES_PER_SIGOP * S), 4))
        acc = need(F, cdiv(max(Wp, BYTES_PER_SIGOP * S_acc), 4), cdiv(max(Wr, BYTES_PER_SIGOP * S_acc), 4))
        rd, _ = tma(disp)
        rs, _ = tma(sig)
        ra, _ = tma(acc)
        rm, _ = tma(core_need - 1)
        require(not rm['allowed'], ['need-1 admitted', n, k, rate])
        require(rs['allowed'] and sig >= core_need, ['g4o-s-sigma refused', n, k, rate, sig, core_need])
        require(rd['allowed'] == (disp >= core_need), ['g4o-s display order', n, k, disp, core_need, rd])
        require(ra['allowed'] == (acc >= core_need), ['accurate mutant order', n, k, acc, core_need, ra])
        rows.append({'inputs': n, 'bare_multisig_outputs': k, 'rate_per_weight_vb': rate, 'weight_wu': Wp,
                     'sigop_cost': S, 'weight_vsize': v_w, 'core_vsize': v_core,
                     'prior_at_device_rate': first, 'prior_fee_sat': F, 'core_need_sat': core_need,
                     'g4o_s_display_sat': disp, 'g4o_s_admitted': rd['allowed'],
                     'g4o_s_underquote_sat': max(0, core_need - disp),
                     'sigma_display_sat': sig, 'sigma_admitted': rs['allowed'], 'sigma_overquote_sat': sig - core_need,
                     'accurate_count_display_sat': acc, 'accurate_count_admitted': ra['allowed'],
                     'refusal_reason_g4o_s': rd.get('reject-reason', '')})
    return version, rows


def grid():
    res = {'points': 0, 'g4o_s_under': 0, 'g4o_s_under_when_sigops_fit': 0, 'g4o_s_max_under_sat': 0,
           'sigma_under': 0, 'sigma_differs_when_sigops_fit': 0, 'sigma_max_over_vs_core_sat': 0}
    for W in range(400, 4001, 13):
        for S in range(0, 401, 4):
            v = cdiv(max(W, BYTES_PER_SIGOP * S), 4)
            for h_lo, h_hi in ((0, 0), (1, 13), (13, 13)):
                w_lo, w_hi = W - h_lo, W + h_hi
                for r in (1, 2, 3, 7, 25, 100, 1000):
                    F = r * v
                    core = need(F, v, v)
                    g = need(F, cdiv(w_lo, 4), cdiv(w_hi, 4))
                    s = need(F, cdiv(max(w_lo, BYTES_PER_SIGOP * S), 4), cdiv(max(w_hi, BYTES_PER_SIGOP * S), 4))
                    fits = BYTES_PER_SIGOP * S <= w_lo
                    res['points'] += 1
                    if g < core:
                        res['g4o_s_under'] += 1
                        res['g4o_s_max_under_sat'] = max(res['g4o_s_max_under_sat'], core - g)
                        if fits:
                            res['g4o_s_under_when_sigops_fit'] += 1
                    if s < core:
                        res['sigma_under'] += 1
                    if fits and s != g:
                        res['sigma_differs_when_sigops_fit'] += 1
                    res['sigma_max_over_vs_core_sat'] = max(res['sigma_max_over_vs_core_sat'], s - core)
    require(res['g4o_s_under'] > 0, ['C3 grid found no g4o-s gap', res])
    require(res['g4o_s_under_when_sigops_fit'] == 0, ['C3 g4o-s gap without sigops', res])
    require(res['sigma_under'] == 0, ['C3 sigma underquotes', res])
    require(res['sigma_differs_when_sigops_fit'] == 0, ['C3 sigma changes ordinary sweeps', res])
    return res


def main():
    g = grid()
    tmp = tempfile.mkdtemp(prefix='rt-sigop-')
    node = Node(tmp)
    try:
        node.ready()
        version, rows = core_cases(node)
    finally:
        node.close()
        shutil.rmtree(tmp, ignore_errors=True)
    for r in rows:
        if r['bare_multisig_outputs'] == 0:
            require(r['g4o_s_underquote_sat'] == 0 and r['g4o_s_admitted'], ['k=0 control', r])
    broken = [r for r in rows if not r['g4o_s_admitted']]
    require(broken, ['no Core-refused g4o-s display', rows])
    require(all(r['refusal_reason_g4o_s'] == 'insufficient fee' for r in broken), ['refusal reasons', broken])
    worst = max(broken, key=lambda r: r['g4o_s_underquote_sat'])
    prior_refused = [r for r in rows if not r['prior_at_device_rate']['allowed']]
    acc_refused = [r for r in rows if not r['accurate_count_admitted']]
    out = {
        'schema': 'sitoshi/redteam-r57-g4os-sigop-vsize/1',
        'core': version,
        'scope': 'Fee display only; funds are not at risk; R5.4 (v0.4) and R8 are unaffected.',
        'finding': 'g4o-s bounds sizes by weight; Core 28 RBF and min-relay checks use ceil(max(weight, 20*sigop_cost)/4).',
        'proposed_fix_g4o_s_sigma': ('v_lo = ceil(max(W_est, 20*S)/4) and V = ceil(max(W_q, 20*S)/4), with S = 4 x the '
                                     'legacy sigop count of the signed outputs (CHECKSIG = 1, CHECKMULTISIG = 20).'),
        'core_cases': len(rows),
        'g4o_s_refused_cases': len(broken),
        'g4o_s_worst': worst,
        'sigma_admitted': sum(r['sigma_admitted'] for r in rows),
        'sigma_max_overquote_sat': max(r['sigma_overquote_sat'] for r in rows),
        'accurate_count_mutant_refused': len(acc_refused),
        'prior_device_rate_refused_min_relay': len(prior_refused),
        'rows': rows,
        'grid': g,
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.monotonic() - T0, 1),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS Red-Team g4o-s sigop vsize: %s; g4o-s refused in %d/%d Core cases (worst %d inputs, %d bare-multisig: '
          'core %d vB vs weight %d vB, display %d sat, need %d sat, short %d); g4o-s-sigma admitted %d/%d, max '
          'overquote %d sat; accurate-count mutant refused %d; grid %d points: g4o-s under %d, sigma under 0, '
          'sigma = g4o-s when sigops fit; %.1fs' % (
              version, len(broken), len(rows), worst['inputs'], worst['bare_multisig_outputs'], worst['core_vsize'],
              worst['weight_vsize'], worst['g4o_s_display_sat'], worst['core_need_sat'],
              worst['g4o_s_underquote_sat'], out['sigma_admitted'], len(rows), out['sigma_max_overquote_sat'],
              len(acc_refused), g['points'], g['g4o_s_under'], out['wall_seconds']))


if __name__ == '__main__':
    main()
