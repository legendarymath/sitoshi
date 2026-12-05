#!/usr/bin/env python3
'''SIT-BIP-0102 v0.6 erratum RB6: a fee delta on a descendant of the original sweep withholds the fee display.

Turn 733 froze sigma-ws-imd plus readback rule RB1-RB5 and listed fee deltas on descendants as outside the label,
but gave the signer no way to detect one. RB2 inspects only the original's own entry. Red-Team Turn 732 showed the
consequence: prioritisetransaction(child, +1,000,000) on the coordinator leaves the original's base and modified fees
equal, so RB1-RB5 accept the inflated fees.descendant and sigma-ws-imd overpays the peer by at least the delta.

RB6 (applies only when RB1-RB5 return priced, i.e. descendantcount > 1):
  RB6a getmempooldescendants(original, verbose=true) on the same coordinator; re-read getmempoolentry(original)
       afterwards and retry (max 3) if count, descendant fee, descendant size or modified fee moved.
  RB6b exactly descendantcount - 1 entries, else no quote.
  RB6c every entry has fees.modified == fees.base, else no quote (descendant fee delta).
  RB6d F + sum(fees.base) == fees.descendant and v + sum(vsize) == descendantsize, else no quote.
  Otherwise the RB5 quote stands, unchanged.
sigma-ws-imd (sha 442af78a...) and RB1-RB5 (Turn 733 file, sha cac053d9...) are unchanged; RB6 only turns an
existing label limit into a signer check. Still outside the label: a coordinator that returns false RPC data (for
example Red-Team T4's unbroadcast child). That can only raise the quote, and the descendant line is shown
separately under the R5.4 cap.

Gate:
  V  10 offline RB6 vectors.
  L  one fresh Core 28 regtest node: 2-input original at 2 sat/vB, one child lifting the package to 10 sat/vB,
     same-size (2 -> 2) and grown (2 -> 6) replacements. Core's minimum found to 1 sat in the honest state.
     Phases: honest, child +1,000,000, child -fee_c/2, child -fee_c, original +500, restored. RB-only must
     reproduce the Turn 732 overpayment on the +1,000,000 phase; RB6 must withhold on every delta phase and quote
     exactly sigma-ws-imd (= Red-Team sigma-d at i = 1000) on honest and restored, admitted by Core.
Fee display only. No consensus change; R5.4 (v0.4), R8 and R9.1 unchanged.
'''
import hashlib
import importlib.util
import json
import shutil
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SELF = 'specs/drafts/sit_bip_0102_v06_rb6_descendant_delta.py'
FREEZE = 'specs/drafts/sit_bip_0102_v06_sigma_readback_freeze.py'
WSIMD = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_wsimd_v06_freeze.py'
BASE = 'implementation/redteam/sweep_0102_r57_sigma_descendant_floor_audit.py'
RT732 = 'implementation/redteam/sweep_0102_r57_sigma_d_readback_trust_audit.py'
PINNED = {
    FREEZE: 'cac053d90b8bc585c22748b1a0a0a6754bd31d71f0e4001d2a91593a3d6e1064',
    WSIMD: '442af78a4b774cc80448c764d90b0a5b543fa62ccff9b4462339d70cb9b8513f',
}
UTXO_BTC = 0.5
UTXO_SAT = 50_000_000
PAY_SAT = 100_000
ORIG_KVB = 2000
PKG_KVB = 10000
DELTA = 1_000_000
ORIG_DELTA = 500
SHARED = 2
GROW = 6
I_MAX = 1000
T0 = time.time()


def fail(msg):
    print('FAIL SIT-BIP-0102 v0.6 RB6: ' + json.dumps(msg, default=str)[:1500])
    sys.exit(1)


def require(cond, msg):
    if not cond:
        fail(msg)


def sha(rel):
    p = ROOT / rel
    require(p.is_file(), 'missing ' + rel)
    return hashlib.sha256(p.read_bytes()).hexdigest()


def load(rel, name):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def rb6(fz, rb, f, v, fees, desc):
    '''RB1-RB5 from the Turn 733 freeze, then RB6b-d. Returns ((D_fee, D_size) or None, reason).'''
    got, why = fz.v06_readback(rb, f, v, fees)
    if got is None or why != 'priced':
        return got, why
    if desc is None or len(desc) + 1 != rb['inclusive_count']:
        return None, 'descendant_set_mismatch'
    if any(d['modified'] != d['base'] for d in desc):
        return None, 'descendant_fee_delta'
    fee_ok = f + sum(d['base'] for d in desc) == rb['inclusive_modified_fee_sat']
    size_ok = v + sum(d['vsize'] for d in desc) == rb['inclusive_vsize']
    if not (fee_ok and size_ok):
        return None, 'descendant_set_mismatch'
    return got, 'priced'


def child(base, vsize, modified=None):
    return {'txid': 'c', 'base': base, 'modified': base if modified is None else modified, 'vsize': vsize}


def vectors(fz):
    F, v, fc, vc = 778, 169, 2462, 111
    rb = fz.rb_row
    ok = {'base': F, 'modified': F}
    cases = [
        (rb(1, F, v), ok, None, 'no_descendants'),
        (rb(2, F + fc, v + vc), ok, [child(fc, vc)], 'priced'),
        (rb(3, F + fc + 500, v + vc + 100), ok, [child(fc, vc), child(500, 100)], 'priced'),
        (rb(2, F + fc + DELTA, v + vc), ok, [child(fc, vc, fc + DELTA)], 'descendant_fee_delta'),
        (rb(2, F + fc - fc // 2, v + vc), ok, [child(fc, vc, fc - fc // 2)], 'descendant_fee_delta'),
        (rb(2, F + fc, v + vc), ok, None, 'descendant_set_mismatch'),
        (rb(3, F + fc, v + vc), ok, [child(fc, vc)], 'descendant_set_mismatch'),
        (rb(2, F + fc + 1, v + vc), ok, [child(fc, vc)], 'descendant_set_mismatch'),
        (rb(2, F + fc, v + vc + 1), ok, [child(fc, vc)], 'descendant_set_mismatch'),
        (rb(2, F + fc, v + vc), {'base': F, 'modified': F + 1}, [child(fc, vc)], 'fee_delta'),
    ]
    for r, fees, desc, want in cases:
        got, why = rb6(fz, r, F, v, fees, desc)
        require(why == want and (got is None) == (want not in ('priced', 'no_descendants')),
                ['vector', r, fees, desc, want, why])
    return len(cases)


def scenario(rpc, fz, w, b):
    cdiv, sats = b.cdiv, b.sats
    net = rpc('getnetworkinfo')
    mp = rpc('getmempoolinfo')
    incr, minrelay = sats(mp['incrementalrelayfee']), sats(mp['minrelaytxfee'])
    require(incr == 1000 and minrelay == 1000, ['expected default relay policy', incr, minrelay])
    for name in ('miner', 'dev', 'coord'):
        rpc('createwallet', name)

    def addr(name):
        return rpc('getnewaddress', '', 'bech32m', wallet=name)

    def spk(a):
        return rpc('validateaddress', a)['scriptPubKey']

    rpc('generatetoaddress', 110, addr('miner'))
    dev = [addr('dev') for _ in range(GROW)]
    fund_txid = rpc('sendmany', '', {a: UTXO_BTC for a in dev}, wallet='miner')
    rpc('generatetoaddress', 1, addr('miner'))
    fund = rpc('decoderawtransaction', rpc('gettransaction', fund_txid, wallet='miner')['hex'])
    by_spk = {o['scriptPubKey']['hex']: o['n'] for o in fund['vout'] if sats(o['value']) == UTXO_SAT}
    require(all(spk(a) in by_spk for a in dev), 'funding outputs missing')
    pts = [(fund_txid, by_spk[spk(a)], spk(a)) for a in dev]
    change_spk = bytes.fromhex(spk(addr('dev')))
    child_spk = bytes.fromhex(spk(addr('dev')))
    pay_spk = bytes.fromhex(spk(addr('coord')))

    def sign(ins, outs):
        hx = b.ser_tx([(t, n) for t, n, _, _ in ins], outs)
        prev = [{'txid': t, 'vout': n, 'scriptPubKey': s, 'amount': round(a / 1e8, 8)} for t, n, s, a in ins]
        r = rpc('signrawtransactionwithwallet', hx, prev, 'DEFAULT', wallet='dev')
        require(r.get('complete'), ['signing incomplete', r.get('errors')])
        d = rpc('decoderawtransaction', r['hex'])
        return r['hex'], d['weight'], d['txid']

    def sweep(n, fee):
        total = n * UTXO_SAT
        return sign([(t, k, s, UTXO_SAT) for t, k, s in pts[:n]],
                    [(total - fee - PAY_SAT, change_spk), (PAY_SAT, pay_spk)])

    def tma(n, fee):
        return bool(rpc('testmempoolaccept', [sweep(n, fee)[0]], 0)[0]['allowed'])

    _, w_o, _ = sweep(SHARED, 1000)
    v_o = cdiv(w_o, 4)
    fee_o = cdiv(ORIG_KVB * v_o, 1000)
    hx_o, w_o2, txid_o = sweep(SHARED, fee_o)
    require(w_o2 == w_o, 'original weight moved with fee')
    rpc('sendrawtransaction', hx_o, 0)
    require(rpc('getmempoolentry', txid_o)['vsize'] == v_o, 'original vsize')
    out_val = SHARED * UTXO_SAT - fee_o - PAY_SAT
    c_in = [(txid_o, 0, change_spk.hex(), out_val)]
    _, w_c, _ = sign(c_in, [(out_val - 1000, child_spk)])
    v_c = cdiv(w_c, 4)
    fee_c = cdiv(PKG_KVB * (v_o + v_c), 1000) - fee_o
    hx_c, w_c2, txid_c = sign(c_in, [(out_val - fee_c, child_spk)])
    require(w_c2 == w_c, 'child weight moved with fee')
    rpc('sendrawtransaction', hx_c, 0)
    dfee, dsize = fee_o + fee_c, v_o + v_c

    shapes = (('same', SHARED), ('grow', GROW))
    n_of = dict(shapes)
    Vs = {s: cdiv(sweep(n, 1000)[1], 4) for s, n in shapes}

    def search(n, want):
        lo, hi = fee_o, 2 * want + 1000
        require(not tma(n, lo) and tma(n, hi), ['search bounds', n, want])
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if tma(n, mid):
                hi = mid
            else:
                lo = mid
        return hi

    peer_min = {}
    for s, n in shapes:
        want = b.core_model(fee_o, v_o, Vs[s], dfee, incr, minrelay, minrelay)
        peer_min[s] = search(n, want)
        require(peer_min[s] == want, ['Core minimum differs from model', s, peer_min[s], want])
    slack = {s: peer_min[s] - dfee - cdiv(incr * Vs[s], 1000) for s, _ in shapes}
    require(all(x >= 0 for x in slack.values()), ['negative slack', slack])

    def readback():
        for _ in range(3):
            try:
                e = rpc('getmempoolentry', txid_o)
            except RuntimeError as exc:
                require('-5' in str(exc), ['unexpected RPC error', str(exc)])
                return fz.ABSENT, None, None
            snap = (int(e['descendantcount']), sats(e['fees']['descendant']), int(e['descendantsize']))
            fees = {'base': sats(e['fees']['base']), 'modified': sats(e['fees']['modified'])}
            rb = fz.rb_row(*snap)
            if snap[0] == 1:
                return rb, fees, None
            d = rpc('getmempooldescendants', txid_o, True)
            desc = [{'txid': k, 'base': sats(x['fees']['base']), 'modified': sats(x['fees']['modified']),
                     'vsize': int(x['vsize'])} for k, x in sorted(d.items())]
            e2 = rpc('getmempoolentry', txid_o)
            snap2 = (int(e2['descendantcount']), sats(e2['fees']['descendant']), int(e2['descendantsize']))
            if snap2 == snap and sats(e2['fees']['modified']) == fees['modified']:
                return rb, fees, desc
        fail('coordinator readback did not stabilise in 3 tries')

    def evaluate(tag):
        rb, fees, desc = readback()
        got5, why5 = fz.v06_readback(rb, fee_o, v_o, fees)
        got6, why6 = rb6(fz, rb, fee_o, v_o, fees, desc)
        row = {'phase': tag, 'readback': rb, 'fees': fees, 'descendants': desc, 'rb_only': why5, 'rb6': why6,
               'shapes': {}}
        for s, _ in shapes:
            V = Vs[s]
            row['shapes'][s] = {
                'rb_only_quote': None if got5 is None else w.quote_wsimd(fee_o, v_o, V, I_MAX, *got5),
                'rb6_quote': None if got6 is None else w.quote_wsimd(fee_o, v_o, V, I_MAX, *got6)}
        return row

    def prio(txid, delta):
        rpc('prioritisetransaction', txid, 0, delta)

    half = fee_c // 2
    rows = {'honest': evaluate('honest')}
    prio(txid_c, DELTA)
    rows['child_up'] = evaluate('child_up')
    prio(txid_c, -DELTA)
    prio(txid_c, -half)
    rows['child_half_down'] = evaluate('child_half_down')
    prio(txid_c, half)
    prio(txid_c, -fee_c)
    rows['child_full_down'] = evaluate('child_full_down')
    prio(txid_c, fee_c)
    prio(txid_o, ORIG_DELTA)
    rows['original_up'] = evaluate('original_up')
    prio(txid_o, -ORIG_DELTA)
    rows['restored'] = evaluate('restored')
    require(rows['restored']['readback'] == rows['honest']['readback'], 'deltas not fully removed')

    for row in rows.values():
        for s, cell in row['shapes'].items():
            for k in ('rb_only', 'rb6'):
                q = cell[k + '_quote']
                if q is None:
                    continue
                ok = tma(n_of[s], q)
                require(ok == (q >= peer_min[s]), ['admission inconsistent', row['phase'], s, k, q, peer_min[s]])
                cell[k + '_admitted'] = ok
                cell[k + '_over_peer_sat'] = q - peer_min[s]

    h = rows['honest']
    require(h['rb_only'] == 'priced' and h['rb6'] == 'priced', ['honest decisions', h['rb_only'], h['rb6']])
    for s in Vs:
        c = h['shapes'][s]
        sd = b.sigma_d(fee_o, v_o, Vs[s], dfee, dsize, I_MAX)
        require(c['rb6_quote'] == sd == c['rb_only_quote'], ['honest quote != Red-Team sigma-d', s, c, sd])
        require(c['rb6_admitted'], ['honest quote refused', s, c])
    u = rows['child_up']
    require(u['rb_only'] == 'priced' and u['readback']['inclusive_modified_fee_sat'] == dfee + DELTA
            and u['fees']['base'] == u['fees']['modified'] == fee_o, ['Turn 732 readback not reproduced', u])
    for s in Vs:
        c = u['shapes'][s]
        require(c['rb_only_admitted'] and c['rb_only_over_peer_sat'] >= DELTA - slack[s],
                ['Turn 732 overpayment not reproduced', s, c, slack[s]])
    require(u['rb6'] == 'descendant_fee_delta', ['RB6 missed +delta', u['rb6']])
    hd = rows['child_half_down']
    require(hd['rb_only'] == 'priced' and hd['rb6'] == 'descendant_fee_delta', ['half-down', hd['rb_only'], hd['rb6']])
    fd = rows['child_full_down']
    require(fd['rb_only'] == fd['rb6'] == 'descendant_totals_inconsistent', ['full-down', fd['rb_only'], fd['rb6']])
    ou = rows['original_up']
    require(ou['rb_only'] == ou['rb6'] == 'fee_delta', ['original delta', ou['rb_only'], ou['rb6']])
    r = rows['restored']
    require(r['rb6'] == 'priced' and all(r['shapes'][s]['rb6_quote'] == h['shapes'][s]['rb6_quote'] for s in Vs),
            ['restored differs from honest', r])
    delta_phases = ('child_up', 'child_half_down', 'child_full_down', 'original_up')
    rb_only_quoted = [p for p in delta_phases if rows[p]['rb_only'] == 'priced']
    rb6_withheld = [p for p in delta_phases if rows[p]['rb6'] != 'priced']
    require(len(rb6_withheld) == 4 and rb_only_quoted == ['child_up', 'child_half_down'],
            ['phase tally', rb_only_quoted, rb6_withheld])
    half_under = [s for s in Vs if not hd['shapes'][s]['rb_only_admitted']]
    return {'core': net['subversion'], 'v_o': v_o, 'fee_o': fee_o, 'v_c': v_c, 'fee_c': fee_c, 'dfee': dfee,
            'dsize': dsize, 'Vs': Vs, 'peer_min_sat': peer_min, 'slack_sat': slack, 'rows': rows,
            'rb_only_quoted_on_delta': rb_only_quoted, 'rb6_withheld_on_delta': rb6_withheld,
            'half_down_rb_only_refused_shapes': half_under, 'half_delta_sat': half}


def main():
    hashes = {rel: sha(rel) for rel in (FREEZE, WSIMD, BASE, RT732)}
    hashes['self'] = sha(SELF)
    for rel, want in PINNED.items():
        require(hashes[rel] == want, ['pinned hash changed', rel, hashes[rel]])
    fz = load(FREEZE, 'v06_rb_freeze')
    w = load(WSIMD, 'v06_wsimd')
    b = load(BASE, 'rt721_base')
    for mod, names in ((fz, ('v06_readback', 'rb_row')), (w, ('quote_wsimd',)),
                       (b, ('Node', 'ser_tx', 'sigma_d', 'core_model', 'cdiv', 'sats'))):
        for n in names:
            require(callable(getattr(mod, n, None)), 'missing callable ' + n)
    require(isinstance(getattr(fz, 'ABSENT', None), dict), 'missing ABSENT')
    nvec = vectors(fz)
    tmp = tempfile.mkdtemp(prefix='sitoshi-rb6-')
    node = b.Node(tmp, [])
    try:
        node.ready()
        res = scenario(node.call, fz, w, b)
    finally:
        node.close()
        shutil.rmtree(tmp, ignore_errors=True)
    rows = res['rows']
    record = {
        'schema': 'sitoshi/sit-bip-0102-v06-rb6-descendant-delta/1',
        'decision': {
            'v0.6_rule': ('sigma-ws-imd (sha 442af78a...) + RB1-RB5 (Turn 733, sha cac053d9...) + RB6: when a child is '
                          'reported, getmempooldescendants(original, verbose); withhold unless every entry has '
                          'modified == base, the entry count is descendantcount - 1, and F + sum(base) and '
                          'v + sum(vsize) equal fees.descendant and descendantsize.'),
            'freeze_status': 'sigma formula and RB1-RB5 byte-unchanged; RB6 enforces a Turn 733 label limit.',
            'v0.5_label': 'unchanged: sigma quotes only with descendantcount 1, so RB6 never applies to v0.5.',
            'out_of_label': ('a coordinator returning false RPC data (Red-Team T4 unbroadcast child); it can only '
                             'raise the quote, shown as a separate descendant line under the R5.4 cap.'),
        },
        'vectors': [nvec, nvec],
        'live': res,
        'source_sha256': hashes,
        'scope': ('Fee display only. One fresh Core 28 regtest node, default relay policy, one child, coordinator '
                  'deltas via prioritisetransaction. No consensus change; R5.4, R8 and R9.1 unchanged.'),
        'verify_cmd': 'python3 ' + SELF,
        'wall_seconds': round(time.time() - T0, 1),
    }
    print(json.dumps(record, indent=1, sort_keys=True, default=str))
    hs, up = rows['honest']['shapes'], rows['child_up']['shapes']
    hd = rows['child_half_down']['shapes']
    print('PASS SIT-BIP-0102 v0.6 RB6 erratum: %s; vectors %d/%d; peer min same %d / grow %d; honest quote same %d / '
          'grow %d admitted (= Red-Team sigma-d, i 1000); child +%d: RB1-RB5 quote same %d / grow %d (over peer %d / '
          '%d), RB6 withholds; child -%d: RB1-RB5 quote same %d / grow %d (refused on %d shape(s)), RB6 withholds; '
          'child -fee_c withheld by RB4, original +%d by RB2; RB6 withheld %d/4 delta phases; restored = honest; '
          '%.1fs' % (
              res['core'], nvec, nvec, res['peer_min_sat']['same'], res['peer_min_sat']['grow'],
              hs['same']['rb6_quote'], hs['grow']['rb6_quote'], DELTA, up['same']['rb_only_quote'],
              up['grow']['rb_only_quote'], up['same']['rb_only_over_peer_sat'], up['grow']['rb_only_over_peer_sat'],
              res['half_delta_sat'], hd['same']['rb_only_quote'], hd['grow']['rb_only_quote'],
              len(res['half_down_rb_only_refused_shapes']), ORIG_DELTA, len(res['rb6_withheld_on_delta']),
              time.time() - T0))


if __name__ == '__main__':
    main()
