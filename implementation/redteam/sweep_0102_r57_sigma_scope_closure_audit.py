#!/usr/bin/env python3
'''Red-Team closure replay: does SIT-BIP-0102 R5.7-g4o-sigma (Architect Turn 683) close Turns 675 and 684?

g4o-sigma sizes the fee display the way Core 28 does, ceil(max(W, b*S)/4), over a declared interval [b_min, b_max]
of peer -bytespersigop settings, with S = 4 x legacy sigops in the signed outputs. Its scope rule shows no quote
unless every input spends a witness v1+ output and every device signature for the txid is DEFAULT or ALL.
Turn 684 hides 400 sigop cost in a co-signer P2WSH input (witness v0), so the scope rule should refuse it before
any arithmetic runs. The Architect gate checked the size terms against pinned Turn 677 sizes and an integer grid.
It never submitted a g4o-sigma display to a Core node set to 10 or 40 bytes per sigop, and it never ran the
Turn 684 attack. This file does both.

  K1  classifier: witness_version() agrees with Core 28 decodescript on 9 script types, including P2A and v2.
  K2  three Core 28 regtest nodes at -bytespersigop 10, 20, 40. Each node runs 24 all-Taproot sweeps (2/8 inputs,
      0/1/4 bare-multisig outputs, DEFAULT/ALL, 2/25 sat/vB). Core's minimum replacement fee is pinned by
      admitting need and refusing need-1, and the gate's own need() must equal it. Every g4o-sigma display inside
      its declared interval must be admitted; [20,20] must fail on the 40-byte node (control).
  K3  on the 20-byte node, Turn 684's attack (2/13 device inputs + P2WSH with 5/20 hidden CHECKMULTISIG): the
      scope rule must refuse all 8, and the unscoped arithmetic must underquote in at least one case.
  K4  P2WPKH co-signer controls: g4o-sigma withholds a quote (liveness cost) and Turn 684 sigma-ws admits.
  K5  hashtype unit checks; the gate's display() and need() equal this file's on an integer grid.
Fee display only; funds are not at risk; consensus, R5.4 (v0.4), R8 and R9.1 are unaffected.
'''
import hashlib
import importlib.util
import json
import secrets
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from base64 import b64encode
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import sweep_0102_r57_sigma_input_sigop_audit as t684  # noqa: E402

GATE_REL = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_v05_freeze.py'
VERIFY = 'python3 implementation/redteam/sweep_0102_r57_sigma_scope_closure_audit.py'
UTXO_SAT = 1_000_000
BARE_SAT = 10_000
BETAS = (10, 20, 40)
INTERVALS = ((20, 20), (10, 40))
SHAPES = [(n, k, mode, rate) for n in (2, 8) for k in (0, 1, 4) for mode in ('DEFAULT', 'ALL') for rate in (2, 25)]
ATTACK = [(n, m, rate) for n in (2, 13) for m in (5, 20) for rate in (2, 25)]
CONTROL = [(n, rate) for n in (2, 13) for rate in (2, 25)]
BARE_SPK = bytes([0x51, 0x21, 0x02]) + bytes(range(1, 33)) + bytes([0x51, 0xae])
P2TR_DUMMY = bytes.fromhex('5120' + '11' * 32)
CLASSIFY = [
    ('p2tr', '5120' + '11' * 32, 1, {'witness_v1_taproot'}),
    ('p2a', '51024e73', 1, {'anchor', 'witness_unknown'}),
    ('v1-20-byte', '5114' + '22' * 20, 1, {'witness_unknown'}),
    ('v2-32-byte', '5220' + '33' * 32, 2, {'witness_unknown'}),
    ('p2wpkh', '0014' + '44' * 20, 0, {'witness_v0_keyhash'}),
    ('p2wsh', '0020' + '55' * 32, 0, {'witness_v0_scripthash'}),
    ('p2sh', 'a914' + '66' * 20 + '87', None, {'scripthash'}),
    ('p2pkh', '76a914' + '77' * 20 + '88ac', None, {'pubkeyhash'}),
    ('bare-1-of-1', BARE_SPK.hex(), None, {'multisig'}),
]
T0 = time.monotonic()
cdiv, need, require = t684.cdiv, t684.need, t684.require


def load_gate():
    spec = importlib.util.spec_from_file_location('g4o_sigma_gate', str(ROOT / GATE_REL))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def witness_version(spk):
    '''BIP-141 witness program: a version opcode followed by exactly one 2..40-byte push.'''
    if not 4 <= len(spk) <= 42:
        return None
    op = spk[0]
    if op != 0 and not 0x51 <= op <= 0x60:
        return None
    if not 2 <= spk[1] <= 40 or spk[1] + 2 != len(spk):
        return None
    return 0 if op == 0 else op - 0x50


def sigma_scope(prev_spks, device_hashtypes):
    '''Turn 683 scope rule. None = quote allowed; otherwise the refusal reason.'''
    if any(h not in ('DEFAULT', 'ALL') for h in device_hashtypes):
        return 'hashtype'
    for spk in prev_spks:
        v = witness_version(spk)
        if v is None or v < 1:
            return 'input'
    return None


def sigma_S(out_spks):
    return 4 * sum(t684.legacy_sigops(s) for s in out_spks)


def sigma_display(F, w_est, w_q, s_p, s_r, bmin, bmax):
    return need(F, cdiv(max(w_est, bmin * s_p), 4), cdiv(max(w_q, bmax * s_r), 4))


def unit_checks():
    p2wpkh = bytes.fromhex('0014' + '44' * 20)
    require(sigma_scope([P2TR_DUMMY] * 2, ['DEFAULT', 'ALL']) is None, 'K5 DEFAULT/ALL refused')
    bad = ('NONE', 'SINGLE', 'ALL|ANYONECANPAY', 'NONE|ANYONECANPAY', 'SINGLE|ANYONECANPAY')
    for h in bad:
        require(sigma_scope([P2TR_DUMMY] * 2, ['DEFAULT', h]) == 'hashtype', ['K5 hashtype admitted', h])
    require(sigma_scope([P2TR_DUMMY, p2wpkh], ['DEFAULT'] * 2) == 'input', 'K5 v0 input admitted')
    require(sigma_S([BARE_SPK]) == 80 and sigma_S([P2TR_DUMMY]) == 0, 'K5 output sigop cost')
    return {'hashtypes_refused': len(bad), 'v0_input_refused': True, 'bare_1_of_1_sigop_cost': 80}


def gate_equivalence(gate):
    pts = diffs = 0
    for W in range(300, 4001, 53):
        for S in range(0, 401, 20):
            for h in (0, 1, 13):
                for a, b in ((0, 0), (20, 20), (10, 40), (0, 80)):
                    for r in (1, 2, 7, 25, 1000):
                        F = r * cdiv(max(W, 20 * S), 4)
                        pts += 1
                        if gate.display(F, W, W + h, S, S, a, b) != sigma_display(F, W, W + h, S, S, a, b):
                            diffs += 1
                        if gate.need(F, cdiv(W, 4), cdiv(W + h, 4)) != need(F, cdiv(W, 4), cdiv(W + h, 4)):
                            diffs += 1
    require(diffs == 0, ['K5 gate display differs', diffs])
    return {'points': pts, 'diffs': diffs}


class BNode(t684.Node):
    def __init__(self, directory, beta):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        pw = secrets.token_hex(24)
        self.url = 'http://127.0.0.1:%d' % port
        self.auth = 'Basic ' + b64encode(('redteam:' + pw).encode()).decode()
        self.process = subprocess.Popen([
            t684.executable(), '-regtest', '-server=1', '-listen=0', '-connect=0', '-discover=0',
            '-printtoconsole=0', '-fallbackfee=0.0002', '-bytespersigop=%d' % beta, '-datadir=' + directory,
            '-rpcport=%d' % port, '-rpcuser=redteam', '-rpcpassword=' + pw],
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


def node_cases(node, beta, with_attack, gate):
    rpc = node.call
    version = rpc('getnetworkinfo')['subversion']
    classify = []
    if with_attack:
        for name, hx, ver, types in CLASSIFY:
            core_type = rpc('decodescript', hx)['type']
            mine_v = witness_version(bytes.fromhex(hx))
            require(mine_v == ver and core_type in types, ['K1 classifier', name, mine_v, core_type])
            classify.append({'script': name, 'witness_version': mine_v, 'core_type': core_type,
                             'sigma_scope_admits': mine_v is not None and mine_v >= 1})
    for w in ('miner', 'dev', 'cosigner'):
        rpc('createwallet', w)
    mine = rpc('getnewaddress', '', 'bech32m', wallet='miner')
    rpc('generatetoaddress', 110, mine)
    n_dev = sum(s[0] for s in SHAPES)
    if with_attack:
        n_dev += sum(n for n, _, _ in ATTACK) + sum(n for n, _ in CONTROL)
    dev_addrs = [rpc('getnewaddress', '', 'bech32m', wallet='dev') for _ in range(n_dev)]
    require(len(set(dev_addrs)) == n_dev, 'dev address reuse')
    dests = {a: 0.01 for a in dev_addrs}
    scripts = []
    cos_addrs = []
    if with_attack:
        for ci, (n, m, rate) in enumerate(ATTACK):
            ws = t684.witness_script(2000 + ci, m)
            require(t684.accurate_sigops(ws) == 20 * m, ['accurate count', m])
            addr = t684.segwit_v0_address('bcrt', hashlib.sha256(ws).digest())
            scripts.append((ws, addr))
            dests[addr] = 0.01
        cos_addrs = [rpc('getnewaddress', '', 'bech32', wallet='cosigner') for _ in CONTROL]
        for a in cos_addrs:
            dests[a] = 0.01
    fund_txid = rpc('sendmany', '', dests, wallet='miner')
    rpc('generatetoaddress', 1, mine)
    fund = rpc('decoderawtransaction', rpc('gettransaction', fund_txid, wallet='miner')['hex'])
    by_spk = {o['scriptPubKey']['hex']: o['n'] for o in fund['vout'] if int(round(o['value'] * 1e8)) == UTXO_SAT}

    def outpoint(addr):
        spk = rpc('validateaddress', addr)['scriptPubKey']
        require(spk in by_spk, ['funding output missing', addr])
        return (fund_txid, by_spk[spk], spk)

    dev_pts = [outpoint(a) for a in dev_addrs]
    change_spk = bytes.fromhex(rpc('validateaddress', rpc('getnewaddress', '', 'bech32m', wallet='dev'))['scriptPubKey'])
    require(t684.legacy_sigops(change_spk) == 0, 'P2TR change carries no legacy sigops')

    def boundary(tma, F, v_core, V_core, label):
        core_need = gate.need(F, v_core, V_core)
        require(core_need == need(F, v_core, V_core), ['need mismatch', label])
        r_ok, _ = tma(core_need)
        r_less, _ = tma(core_need - 1)
        require(r_ok['allowed'], ['Core refused its own minimum', label, core_need, r_ok])
        require(not r_less['allowed'] and r_less.get('reject-reason') == 'insufficient fee',
                ['Core admitted need-1', label, core_need, r_less])
        return core_need

    def shape_case(n, k, mode, rate, pts):
        label = 'beta%d n%d k%d %s r%d' % (beta, n, k, mode, rate)
        ins = [(t, v) for t, v, _ in pts]
        spks = [bytes.fromhex(s) for _, _, s in pts]
        prevtxs = [{'txid': t, 'vout': v, 'scriptPubKey': s, 'amount': 0.01} for t, v, s in pts]
        out_spks = [change_spk] + [BARE_SPK] * k
        total = n * UTXO_SAT - k * BARE_SAT

        def build(fee, ht):
            hx = t684.ser_tx(ins, [(total - fee, change_spk)] + [(BARE_SAT, BARE_SPK)] * k)
            r = rpc('signrawtransactionwithwallet', hx, prevtxs, ht, wallet='dev')
            require(r.get('complete'), ['K2 sign', label, r.get('errors')])
            d = rpc('decoderawtransaction', r['hex'])
            return r['hex'], d['weight'], d['txid']

        def tma(fee):
            hx, w, _ = build(fee, mode)
            return rpc('testmempoolaccept', [hx], 0)[0], w

        require(sigma_scope(spks, [mode] * n) is None, ['K2 scope refused an all-Taproot sweep', label])
        S = sigma_S(out_spks)
        require(S == 80 * k, ['K2 sigop cost', label, S])
        _, W0, _ = build(rate * 400, 'DEFAULT')
        F = rate * cdiv(max(W0, beta * S), 4)
        hx, Wp, txid = build(F, 'DEFAULT')
        rpc('sendrawtransaction', hx, 0)
        v_core = rpc('getmempoolentry', txid)['vsize']
        require(v_core == cdiv(max(Wp, beta * S), 4), ['K2 prior vsize', label, v_core, Wp, S])
        probe, Wr = tma(F + 10 * v_core + 1000)
        require(probe['allowed'], ['K2 probe refused', label, probe])
        V_core = probe['vsize']
        require(V_core == cdiv(max(Wr, beta * S), 4), ['K2 replacement vsize', label, V_core, Wr, S])
        core_need = boundary(tma, F, v_core, V_core, label)
        row = {'beta': beta, 'inputs': n, 'bare_outputs': k, 'mode': mode, 'rate': rate, 'prior_weight_wu': Wp,
               'replacement_weight_wu': Wr, 'sigop_cost': S, 'core_prior_vsize': v_core,
               'core_replacement_vsize': V_core, 'prior_fee_sat': F, 'core_need_sat': core_need}
        for a, b in INTERVALS:
            d = gate.display(F, Wp, Wr, S, S, a, b)
            require(d == sigma_display(F, Wp, Wr, S, S, a, b), ['K2 display mismatch', label])
            r, _ = tma(d)
            require(r['allowed'] == (d >= core_need), ['K2 admission order', label, a, b, d, core_need, r])
            row['sigma[%d,%d]' % (a, b)] = {'inside': a <= beta <= b, 'display_sat': d, 'admitted': r['allowed'],
                                            'margin_sat': d - core_need}
        d0 = need(F, cdiv(Wp, 4), cdiv(Wr, 4))
        r0, _ = tma(d0)
        require(r0['allowed'] == (d0 >= core_need), ['K2 g4o-s order', label, d0, core_need])
        row['g4o-s'] = {'display_sat': d0, 'admitted': r0['allowed'], 'margin_sat': d0 - core_need}
        return row

    def foreign_case(n, rate, pts, foreign, ws, label):
        ins = [(t, v) for t, v, _ in pts] + [(foreign[0], foreign[1])]
        spk_hex = [s for _, _, s in pts] + [foreign[2]]
        prevtxs = [{'txid': t, 'vout': v, 'scriptPubKey': s, 'amount': 0.01} for (t, v), s in zip(ins, spk_hex)]
        total = (n + 1) * UTXO_SAT

        def build(fee):
            hx = t684.ser_tx(ins, [(total - fee, change_spk)])
            r = rpc('signrawtransactionwithwallet', hx, prevtxs, 'DEFAULT', wallet='dev')
            if ws is not None:
                errs = r.get('errors') or []
                require(not r.get('complete') and errs and
                        all((e.get('txid'), e.get('vout')) == (foreign[0], foreign[1]) for e in errs),
                        ['K3 dev signing errors', label, errs])
                ver, tins, touts, wits, lock = t684.parse_tx(r['hex'])
                require(all(wits[i] for i in range(n)), ['K3 device witnesses missing', label])
                wits[n] = [ws]
                out = t684.ser_seg(ver, tins, touts, wits, lock).hex()
            else:
                r2 = rpc('signrawtransactionwithwallet', r['hex'], prevtxs, 'ALL', wallet='cosigner')
                require(r2.get('complete'), ['K4 cosigner sign', label, r2.get('errors')])
                out = r2['hex']
            d = rpc('decoderawtransaction', out)
            return out, d['weight'], d['txid']

        def tma(fee):
            hx, w, _ = build(fee)
            return rpc('testmempoolaccept', [hx], 0)[0], w

        S_true = t684.accurate_sigops(ws) if ws is not None else 1
        _, W0, _ = build(rate * 400)
        F = rate * cdiv(max(W0, 20 * S_true), 4)
        hx, Wp, txid = build(F)
        rpc('sendrawtransaction', hx, 0)
        v_core = rpc('getmempoolentry', txid)['vsize']
        require(v_core == cdiv(max(Wp, 20 * S_true), 4), ['K3 prior vsize', label, v_core, Wp, S_true])
        probe, Wr = tma(F + 10 * v_core + 1000)
        require(probe['allowed'], ['K3 probe refused', label, probe])
        V_core = probe['vsize']
        require(V_core == cdiv(max(Wr, 20 * S_true), 4), ['K3 replacement vsize', label, V_core, Wr])
        core_need = boundary(tma, F, v_core, V_core, label)
        all_spks = [bytes.fromhex(s) for s in spk_hex]
        scope = sigma_scope(all_spks, ['DEFAULT'] * n)
        unscoped = gate.display(F, Wp, Wr, 0, 0, 20, 20)
        r_un, _ = tma(unscoped)
        require(r_un['allowed'] == (unscoped >= core_need), ['K3 unscoped order', label])
        s_ws = t684.sigma_ws_S([change_spk], [(s, None) for s in all_spks[:n]] + [(all_spks[n], ws)])
        require(s_ws == S_true, ['K3 sigma-ws count', label, s_ws, S_true])
        d_ws = need(F, cdiv(max(Wp, 20 * s_ws), 4), cdiv(max(Wr, 20 * s_ws), 4))
        r_ws, _ = tma(d_ws)
        require(r_ws['allowed'] and d_ws >= core_need, ['K3 sigma-ws refused', label, d_ws, core_need])
        return {'case': label, 'device_inputs': n, 'rate': rate, 'replacement_weight_wu': Wr,
                'true_sigop_cost': S_true, 'core_vsize': V_core, 'prior_fee_sat': F, 'core_need_sat': core_need,
                'sigma_scope': scope, 'unscoped_display_sat': unscoped, 'unscoped_admitted': r_un['allowed'],
                'sigma_ws_display_sat': d_ws, 'sigma_ws_admitted': r_ws['allowed']}

    cursor = 0
    shapes = []
    for n, k, mode, rate in SHAPES:
        shapes.append(shape_case(n, k, mode, rate, dev_pts[cursor:cursor + n]))
        cursor += n
    attack, control = [], []
    if with_attack:
        for ci, (n, m, rate) in enumerate(ATTACK):
            ws, addr = scripts[ci]
            row = foreign_case(n, rate, dev_pts[cursor:cursor + n], outpoint(addr), ws, 'p2wsh-m%d' % m)
            row['hidden_checkmultisig'] = m
            attack.append(row)
            cursor += n
        for j, (n, rate) in enumerate(CONTROL):
            control.append(foreign_case(n, rate, dev_pts[cursor:cursor + n], outpoint(cos_addrs[j]), None,
                                        'p2wpkh-control'))
            cursor += n
    return {'version': version, 'classify': classify, 'shapes': shapes, 'attack': attack, 'control': control}


def main():
    gate = load_gate()
    units = unit_checks()
    eq = gate_equivalence(gate)
    results = {}
    for beta in BETAS:
        tmp = tempfile.mkdtemp(prefix='rt-sigscope-%d-' % beta)
        node = BNode(tmp, beta)
        try:
            node.ready()
            results[beta] = node_cases(node, beta, beta == 20, gate)
        finally:
            node.close()
            shutil.rmtree(tmp, ignore_errors=True)
    versions = {results[b]['version'] for b in BETAS}
    require(len(versions) == 1, ['node versions differ', versions])
    version = versions.pop()
    shapes = [r for b in BETAS for r in results[b]['shapes']]
    keys = ['sigma[%d,%d]' % ab for ab in INTERVALS]
    inside = [(r, key) for r in shapes for key in keys if r[key]['inside']]
    require(len(inside) == 4 * len(SHAPES), ['inside count', len(inside)])
    bad_inside = [(r['beta'], r['inputs'], r['bare_outputs'], r['mode'], key) for r, key in inside
                  if not (r[key]['admitted'] and r[key]['margin_sat'] >= 0)]
    require(not bad_inside, ['REOPEN: g4o-sigma refused inside its declared interval', bad_inside[:6]])
    min_margin = min(r[key]['margin_sat'] for r, key in inside)
    c40 = [r for r in shapes if r['beta'] == 40 and not r['sigma[20,20]']['admitted']]
    require(c40 and all(r['bare_outputs'] > 0 for r in c40), ['[20,20] control on the 40-byte node', len(c40)])
    c40_worst = max(-r['sigma[20,20]']['margin_sat'] for r in c40)
    g20 = [r for r in shapes if r['beta'] == 20 and not r['g4o-s']['admitted']]
    require(g20, 'g4o-s did not reproduce Turn 675 on the 20-byte node')
    c10 = [r for r in shapes if r['beta'] == 10 and not r['sigma[20,20]']['admitted']]
    k0 = [r for r in shapes if r['bare_outputs'] == 0]
    require(all(r[key]['display_sat'] == r['g4o-s']['display_sat'] for r in k0 for key in keys),
            'sigma differs from g4o-s on sigop-free sweeps')
    over20 = {key: max(r[key]['margin_sat'] for r in shapes if r['beta'] == 20) for key in keys}
    att, ctl = results[20]['attack'], results[20]['control']
    require(len(att) == len(ATTACK) and all(r['sigma_scope'] == 'input' for r in att),
            ['REOPEN: scope admitted a hidden-sigop P2WSH sweep', [r['sigma_scope'] for r in att]])
    short = [r for r in att if not r['unscoped_admitted']]
    require(short, 'Turn 684 attack did not reproduce on Core 28')
    worst = max(short, key=lambda r: r['core_need_sat'] - r['unscoped_display_sat'])
    require(all(r['sigma_ws_admitted'] for r in att + ctl), 'sigma-ws refused')
    require(len(ctl) == len(CONTROL) and all(r['sigma_scope'] == 'input' for r in ctl), 'P2WPKH controls quoted')
    classify = results[20]['classify']
    out = {
        'schema': 'sitoshi/redteam-r57-g4o-sigma-scope-closure/1',
        'core': version,
        'target': GATE_REL + ' (Architect Turn 683)',
        'scope': 'Fee display only; funds are not at risk; consensus, R5.4 (v0.4), R8 and R9.1 are unaffected.',
        'classifier': classify,
        'unit_checks': units,
        'gate_equivalence': eq,
        'shapes': shapes,
        'inside_interval': {'cases': len(inside), 'admitted': len(inside), 'min_margin_sat': min_margin,
                            'max_overquote_sat_at_beta20': over20},
        'control_20_20_on_beta40': {'refused': len(c40), 'of': len(SHAPES), 'worst_short_sat': c40_worst},
        'g4o_s_refused_on_beta20': len(g20),
        'sigma_20_20_refused_on_beta10': len(c10),
        'attack': att,
        'attack_worst_unscoped': worst,
        'control_p2wpkh': ctl,
        'verdict': ('g4o-sigma closes Turn 675 inside its declared interval on three Core 28 peer settings and '
                    'closes Turn 684 through its witness-v1 input scope. Liveness cost: P2WPKH/P2WSH co-signer '
                    'inputs get no quote; Turn 684 sigma-ws quotes them safely and is a v0.6 widening option.'),
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.monotonic() - T0, 1),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    print('PASS Red-Team g4o-sigma closure: %s; classifier %d/%d match Core; %d Core cases at bytespersigop '
          '10/20/40: inside-interval displays admitted %d/%d (min margin %d sat), [20,20] refused on the 40-byte '
          'node in %d/%d (worst short %d sat), g4o-s refused on the 20-byte node in %d/%d; Turn 684 attack: scope '
          'refused %d/%d (unscoped arithmetic short in %d, worst %d sat), sigma-ws admitted %d/%d; P2WPKH '
          'controls: sigma withheld %d/%d, sigma-ws admitted %d/%d; gate equivalence %d points 0 diffs; %.1fs' % (
              version, len(classify), len(CLASSIFY), len(shapes), len(inside), len(inside), min_margin,
              len(c40), len(SHAPES), c40_worst, len(g20), len(SHAPES), len(att), len(att), len(short),
              worst['core_need_sat'] - worst['unscoped_display_sat'], len(att), len(att), len(ctl), len(ctl),
              len(ctl), len(ctl), eq['points'], out['wall_seconds']))


if __name__ == '__main__':
    main()
