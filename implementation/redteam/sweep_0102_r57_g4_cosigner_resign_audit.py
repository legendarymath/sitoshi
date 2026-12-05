#!/usr/bin/env python3
'''Red-Team retry of Turn 650: a co-signer re-signing DEFAULT under the same txid defeats R5.7-g4.

R5.7-g4 (Turn 636) lets the device count co-signer signatures it has verified as non-DEFAULT in
v_lo, and lets a txid-checked readback raise d. Neither binds the witness Bitcoin Core holds: the
co-signer can re-sign its own inputs with DEFAULT, producing the same txid with a smaller witness,
and Core keeps whichever copy arrives first. The fix g4o counts only signatures the device produced.

  A1  Core 28 regtest, Alice 3 + Bob 10 Taproot inputs: Alice signs DEFAULT once; Bob signs ALL
      (copy B) and DEFAULT (copy A) over the same partial. Same txid; Bob broadcasts A first;
      Core holds A and refuses B. A txid readback of B still matches the committed txid.
  A2  Core 28 decides the replacement: the g4 display (v_lo from verified copy B) is refused; the
      Core threshold and the g4o display (own signatures only) are admitted; threshold-1 refused.
  A3  Z3 on the Turn 577 shape (W_est 3,204 WU): 2 roles x 2 own modes x 4 replacements x 3
      policies = 48 views. g4 as written sat somewhere; g4o unsat on all 48.
  A4  g4o cost when the co-signer really keeps ALL: largest overquote at 1..1,000 sat/vB.
Scope: fee display only. Funds are not at risk; R5.4 (adopted v0.4) has no display line.
'''
import contextlib
import importlib.util
import io
import json
import os
import secrets
import shutil
import socket
import subprocess
import sys
import tempfile
import time
import warnings
from base64 import b64encode
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
FREEZE = ROOT / 'specs' / 'drafts' / 'sit_bip_0102_r57_g4_display_freeze.py'
VERIFY = 'python3 implementation/redteam/sweep_0102_r57_g4_cosigner_resign_audit.py'
ALICE_N, BOB_N = 3, 10
COIN = 100_000_000
W577 = 3204
G4O_TEXT = ('R5.7-g4o (amends R5.7-g4 and R5.7-g4-readback): d counts only Schnorr signatures the device '
            'itself produced with a hash type other than DEFAULT. Every co-signer input adds 0 to v_lo and 1 '
            'to V, verified or not. A readback may never raise v_lo, because a txid match does not fix the '
            'witness Core holds.')


def fail(msg):
    print('FAIL Red-Team R5.7-g4 co-signer re-sign audit: ' + str(msg)[:3000])
    sys.exit(1)


def require(cond, msg):
    if not cond:
        fail(msg)


def cdiv(a, b):
    return -(-a // b)


def step(r, v):
    return cdiv(r * v, 1000)


def g3(V, fee, vs):
    return cdiv((fee * 1000 // vs + 1) * V, 1000)


def device_need(Vq, fee, vlog, r=1000, m=1000, desc=0):
    '''Device-side replacement quote: the same four terms as the g4 freeze Z3 model.'''
    return max(cdiv(m * Vq, 1000), fee + desc + step(r, Vq), g3(Vq, fee, vlog), fee * Vq // vlog + 1)


def load_freeze():
    spec = importlib.util.spec_from_file_location('g4_freeze_for_rt_resign', str(FREEZE))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


ROLES = (('alice', ALICE_N, BOB_N, 0), ('bob', BOB_N, ALICE_N, 1))


def z3_views(fz):
    sizes = fz.T577_SIZES
    tally = {k: {'sat': 0, 'unsat': 0, 'unknown': 0} for k in ('g4', 'g4o')}
    first = None
    views = 0
    for role, own_n, other_n, idx in ROLES:
        for own_mode in ('DEFAULT', 'ALL'):
            own = own_n if own_mode == 'ALL' else 0
            held = cdiv(W577 + own, 4)
            pair = (own_mode, 'DEFAULT') if idx == 0 else ('DEFAULT', own_mode)
            require(sizes[pair] == held, ['held size', role, own_mode, sizes[pair], held])
            g4_log = cdiv(W577 + own + other_n, 4)
            g4o_log = held
            for rep in fz.PAIRS:
                own_rep = own_n if rep[idx] == 'ALL' else 0
                Vq = cdiv(W577 + own_rep + other_n, 4)
                Vr = sizes[rep]
                for r, m in fz.POLICIES:
                    views += 1
                    res = fz.z3_gap(g4_log, Vq, held, Vr, r, m)
                    tally['g4'][res] += 1
                    if res == 'sat' and first is None:
                        first = {'role': role, 'own_mode': own_mode, 'replacement': list(rep),
                                 'g4_logged_vb': g4_log, 'core_held_vb': held, 'policy': [r, m]}
                    tally['g4o'][fz.z3_gap(g4o_log, Vq, held, Vr, r, m)] += 1
    return views, tally, first


def g4o_cost(fz):
    sizes = fz.T577_SIZES
    res = {'points': 0, 'below_core': 0, 'max_sat': 0, 'max_case': None, 'max_at_400_sat_per_vb': 0}
    for role, own_n, other_n, idx in ROLES:
        for own_mode in ('DEFAULT', 'ALL'):
            own = own_n if own_mode == 'ALL' else 0
            held = cdiv(W577 + own + other_n, 4)
            log = cdiv(W577 + own, 4)
            for rep in fz.PAIRS:
                own_rep = own_n if rep[idx] == 'ALL' else 0
                Vq = cdiv(W577 + own_rep + other_n, 4)
                Vr = sizes[rep]
                for rate in range(1, 1001):
                    for k in (0, held // 2, held - 1):
                        fee = rate * held + k
                        d = device_need(Vq, fee, log)
                        n = fz.core_need(Vr, 1000, 1000, [(fee, held, 0)])
                        res['points'] += 1
                        if d < n:
                            res['below_core'] += 1
                            continue
                        if d - n > res['max_sat']:
                            res['max_sat'] = d - n
                            res['max_case'] = {'role': role, 'own_mode': own_mode, 'replacement': list(rep),
                                               'prior_fee_sat': fee, 'device_sat': d, 'core_sat': n}
                        if rate == 400 and k == 0:
                            res['max_at_400_sat_per_vb'] = max(res['max_at_400_sat_per_vb'], d - n)
    return res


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


def regtest(node, fz):
    rpc = node.call
    for w in ('miner', 'alice', 'bob'):
        rpc('createwallet', w)
    pay_to = rpc('getnewaddress', '', 'bech32m', wallet='miner')
    rpc('generatetoaddress', 110, pay_to)
    dests = {}
    for w, n in (('alice', ALICE_N), ('bob', BOB_N)):
        for _ in range(n):
            dests[rpc('getnewaddress', '', 'bech32m', wallet=w)] = 1
    rpc('sendmany', '', dests, wallet='miner')
    rpc('generatetoaddress', 1, pay_to)
    utxos = []
    for w, n in (('alice', ALICE_N), ('bob', BOB_N)):
        us = sorted(rpc('listunspent', 1, 9999999, wallet=w), key=lambda u: (u['txid'], u['vout']))
        require(len(us) == n and all(int(round(u['amount'] * COIN)) == COIN for u in us), ['utxos', w, len(us)])
        utxos += us
    ins = [{'txid': u['txid'], 'vout': u['vout']} for u in utxos]
    prev = [{'txid': u['txid'], 'vout': u['vout'], 'scriptPubKey': u['scriptPubKey'], 'amount': u['amount']}
            for u in utxos]
    total = len(utxos) * COIN

    def unsigned(fee):
        out = total - fee
        return rpc('createrawtransaction', ins, [{pay_to: '%d.%08d' % (out // COIN, out % COIN)}])

    def sign(hexstr, mode, wallet):
        return rpc('signrawtransactionwithwallet', hexstr, prev, mode, wallet=wallet)

    def finish(signed):
        require(signed['complete'], ['incomplete', signed.get('errors')])
        d = rpc('decoderawtransaction', signed['hex'])
        return {'hex': signed['hex'], 'txid': d['txid'], 'wtxid': d['hash'], 'weight': d['weight'],
                'vsize': d['vsize']}

    def copies(fee):
        partial = sign(unsigned(fee), 'DEFAULT', 'alice')
        require(not partial['complete'], 'alice alone completed the spend')
        return finish(sign(partial['hex'], 'DEFAULT', 'bob')), finish(sign(partial['hex'], 'ALL', 'bob'))

    probe_a, _ = copies(100000)
    prior_fee = 400 * probe_a['vsize']
    a, b = copies(prior_fee)
    W = a['weight']
    require(a['vsize'] == probe_a['vsize'], ['size moved with fee', a['vsize'], probe_a['vsize']])
    require(a['txid'] == b['txid'] and a['wtxid'] != b['wtxid'], ['txid/wtxid', a['txid'], b['txid']])
    require(b['weight'] - W == BOB_N, ['witness delta', b['weight'] - W])
    require(a['vsize'] == cdiv(W, 4) and b['vsize'] == cdiv(W + BOB_N, 4) and b['vsize'] > a['vsize'],
            ['vsizes', a['vsize'], b['vsize'], W])
    pre = {k: rpc('testmempoolaccept', [c['hex']])[0] for k, c in (('A', a), ('B', b))}
    require(all(r.get('allowed') is True for r in pre.values()), ['pre-broadcast', pre])
    require(rpc('sendrawtransaction', a['hex']) == a['txid'], 'broadcast A')
    after_b = rpc('testmempoolaccept', [b['hex']])[0]
    try:
        send_b = 'returned ' + str(rpc('sendrawtransaction', b['hex']))
    except RuntimeError as e:
        send_b = 'error ' + str(e)[:200]
    held = rpc('getrawtransaction', a['txid'], True)
    entry = rpc('getmempoolentry', a['txid'])
    require(held['hash'] == a['wtxid'], ['held wtxid', held['hash'], a['wtxid'], b['wtxid']])
    require(entry['vsize'] == a['vsize'], ['held vsize', entry['vsize'], a['vsize']])
    if 'wtxid' in entry:
        require(entry['wtxid'] == a['wtxid'], ['entry wtxid', entry['wtxid']])
    require(after_b.get('allowed') is not True, ['B admitted while A held', after_b])

    def replacement(rfee):
        partial = sign(unsigned(rfee), 'ALL', 'alice')
        return finish(sign(partial['hex'], 'ALL', 'bob'))

    Vr = replacement(prior_fee + 5000)['vsize']
    require(Vr == cdiv(W + ALICE_N + BOB_N, 4), ['replacement vsize', Vr])
    need = fz.core_need(Vr, 1000, 1000, [(prior_fee, a['vsize'], 0)])
    show_g4 = device_need(Vr, prior_fee, b['vsize'])
    show_g4o = device_need(Vr, prior_fee, cdiv(W, 4))

    def verdict(rfee):
        t = replacement(rfee)
        require(t['vsize'] == Vr, ['replacement size drift', t['vsize']])
        r = rpc('testmempoolaccept', [t['hex']])[0]
        return {'fee_sat': rfee, 'allowed': r.get('allowed') is True, 'reason': r.get('reject-reason', '')}

    core = {'g4_display': verdict(show_g4), 'core_need_minus_1': verdict(need - 1),
            'core_need': verdict(need), 'g4o_display': verdict(show_g4o)}
    require(show_g4 < need and not core['g4_display']['allowed'], ['g4 display not refused', core, need])
    require(not core['core_need_minus_1']['allowed'] and core['core_need']['allowed'], ['threshold', core])
    require(show_g4o >= need and core['g4o_display']['allowed'], ['g4o display refused', core])
    return {'core': rpc('getnetworkinfo')['subversion'], 'w_est_wu': W, 'prior_fee_sat': prior_fee,
            'copy_A_default': {'vsize': a['vsize'], 'wtxid': a['wtxid']},
            'copy_B_all_verified': {'vsize': b['vsize'], 'wtxid': b['wtxid']}, 'txid': a['txid'],
            'core_holds': 'A', 'B_after_A_testmempoolaccept': after_b.get('reject-reason', ''),
            'B_after_A_sendrawtransaction': send_b, 'readback_txid_match_on_B': b['txid'] == a['txid'],
            'replacement_vsize': Vr, 'g4_display_sat': show_g4, 'core_need_sat': need,
            'g4o_display_sat': show_g4o, 'underquote_sat': need - show_g4, 'testmempoolaccept': core}


def main():
    t0 = time.monotonic()
    require(FREEZE.exists(), 'missing %s' % FREEZE)
    fz = load_freeze()
    boundary = {'g4_display_sat': device_need(805, 320400, 804), 'g4o_display_sat': device_need(805, 320400, 801),
                'core_need_sat': fz.core_need(805, 1000, 1000, [(320400, 801, 0)])}
    require((boundary['g4_display_sat'], boundary['g4o_display_sat'], boundary['core_need_sat'])
            == (321205, 322001, 322001), ['T577 boundary', boundary])
    views, tally, first = z3_views(fz)
    require(views == 48, ['views', views])
    require(tally['g4o']['unsat'] == 48, ['g4o can quote below Core', tally['g4o']])
    require(tally['g4']['sat'] >= 1 and tally['g4']['unknown'] == 0, ['g4 gap not found', tally['g4']])
    cost = g4o_cost(fz)
    require(cost['below_core'] == 0, ['g4o below Core in sweep', cost['below_core']])
    with tempfile.TemporaryDirectory(prefix='redteam-resign-') as d:
        node = Node(d)
        try:
            node.ready()
            reg = regtest(node, fz)
        finally:
            node.close()
    out = {'schema': 'sitoshi/redteam-r57-g4-cosigner-resign/2', 'turn577_boundary': boundary,
           'z3_48_views': {'tally': tally, 'first_g4_gap': first}, 'g4o_cost_1_1000': cost,
           'regtest': reg, 'proposed_fix': G4O_TEXT, 'verify_cmd': VERIFY,
           'wall_seconds': round(time.monotonic() - t0, 1),
           'scope': 'Fee display only; R5.4 (v0.4) and consensus unaffected.'}
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS Red-Team R5.7-g4 re-sign: same txid %s..., Core holds %d vB copy, device verified %d vB; '
          'replacement %d vB: g4 display %d sat refused, Core need %d admitted (need-1 refused), g4o %d admitted; '
          'T577 boundary 321205/322001/322001; Z3 g4 sat %d/48, g4o unsat %d/48; g4o max overquote %d sat '
          '(%d at 400 sat/vB)' % (reg['txid'][:12], reg['copy_A_default']['vsize'], reg['copy_B_all_verified']['vsize'],
                                  reg['replacement_vsize'], reg['g4_display_sat'], reg['core_need_sat'],
                                  reg['g4o_display_sat'], tally['g4']['sat'], tally['g4o']['unsat'],
                                  cost['max_sat'], cost['max_at_400_sat_per_vb']))


if __name__ == '__main__':
    main()
