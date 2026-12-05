#!/usr/bin/env python3
'''SIT-BIP-0102 v0.6 RB7R: evaluate RB7 on a readback taken from the node that will receive the replacement.

RB7 (Turn 742) quotes only when the reported descendants equal the signer journal of its own released children.
It does not say which node supplies the report. The coordinator and the receiving peer can disagree:
  (1) an own child released to the coordinator but never relayed. A coordinator readback prices it, and the receiver
      admits a quote far above its minimum. On a grown replacement the excess exceeds the child's own fee, because
      the floor term multiplies the package feerate by the replacement vsize. That contradicts RB7's stated residual
      ('at most its own journal fee').
  (2) a foreign child present only at the receiver. A coordinator readback prices the own journal, and the receiver
      refuses the quote (Turn 736 hidden-third underquote).
RB7R:
  R1 the readback endpoint is the broadcast endpoint, and the replacement is submitted only there;
  R2 (getbestblockhash, mempool_sequence) is read before and after getmempoolentry / getmempooldescendants, and the
     read is retried (max 3) if either changed;
  R3 RB1-RB6 and RB7a-d are applied unchanged to that readback.
RB7a then withholds in case (1) and RB7b in case (2); the exact own-child state is priced from the journal.
The RB7 residual clause is withdrawn. Under RB7R an unrelayed own child withholds.
Outside the label: endpoint authentication, and mempool changes after the final stamp (a later child can cause only
a refusal; a mined original invalidates the replacement).

Gate: 11 RB7 vectors re-run, then two isolated Core 28 regtest nodes sharing one chain, C (coordinator, holds the
wallets) and R (receiver):
  a original on C and R, empty journal;
  b own child A on C only;
  c A relayed to R;
  d foreign child B (other wallet, 20,000 sat) on R only.
In every phase both readbacks go through RB7. Core's exact minimum on R is confirmed at want-1 / want and each
shown quote is tested on R. Fee display only. No consensus change; R5.4, R8 and R9.1 unchanged.
'''
import hashlib
import importlib.util
import json
import os
import shutil
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SELF = 'specs/drafts/sit_bip_0102_v06_rb7r_receiver_readback.py'
FREEZE = 'specs/drafts/sit_bip_0102_v06_sigma_readback_freeze.py'
WSIMD = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_wsimd_v06_freeze.py'
RB6 = 'specs/drafts/sit_bip_0102_v06_rb6_descendant_delta.py'
RB7 = 'specs/drafts/sit_bip_0102_v06_rb7_own_descendant_journal.py'
BASE = 'implementation/redteam/sweep_0102_r57_sigma_descendant_floor_audit.py'
PINNED = {
    FREEZE: 'cac053d90b8bc585c22748b1a0a0a6754bd31d71f0e4001d2a91593a3d6e1064',
    WSIMD: '442af78a4b774cc80448c764d90b0a5b543fa62ccff9b4462339d70cb9b8513f',
    RB6: '4b6ad5ed9afb9f4432dbe23b622f1b3114938ba4a0b07365e54aeebc50e26ecd',
    RB7: 'c4678bdea3c965c259c9d8a1fa33ceb9665a2bc5d36f73866a84879318c42a71',
}
UTXO_BTC = 0.5
UTXO_SAT = 50_000_000
PAY_SAT = 100_000
ORIG_KVB = 2000
PKG_KVB = 10000
FEE_B = 20_000
SHARED = 2
GROW = 6
I_MAX = 1000
T0 = time.time()


def fail(msg):
    print('FAIL SIT-BIP-0102 v0.6 RB7R: ' + json.dumps(msg, default=str)[:1500])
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


def stamp(rpc):
    return rpc('getbestblockhash'), int(rpc('getrawmempool', False, True)['mempool_sequence'])


def readback(rpc, fz, b, txid_o):
    '''RB7R R2: a stable read of the original entry and its descendants from one endpoint.'''
    for _ in range(3):
        s0 = stamp(rpc)
        try:
            e = rpc('getmempoolentry', txid_o)
        except RuntimeError as exc:
            require('-5' in str(exc), ['unexpected RPC error', str(exc)])
            if stamp(rpc) == s0:
                return fz.ABSENT, None, None, s0
            continue
        snap = (int(e['descendantcount']), b.sats(e['fees']['descendant']), int(e['descendantsize']))
        fees = {'base': b.sats(e['fees']['base']), 'modified': b.sats(e['fees']['modified'])}
        desc = None
        if snap[0] > 1:
            d = rpc('getmempooldescendants', txid_o, True)
            desc = [{'txid': k, 'base': b.sats(x['fees']['base']), 'modified': b.sats(x['fees']['modified']),
                     'vsize': int(x['vsize'])} for k, x in sorted(d.items())]
        if stamp(rpc) == s0:
            return fz.rb_row(*snap), fees, desc, s0
    fail('readback did not stabilise in 3 tries')


def scenario(C, R, fz, w, r6, r7, b):
    cdiv, sats = b.cdiv, b.sats
    net = R('getnetworkinfo')
    require(int(net['version']) // 10000 == 28, ['expected Core 28', net['subversion']])
    for rpc in (C, R):
        mp = rpc('getmempoolinfo')
        require(sats(mp['incrementalrelayfee']) == 1000 and sats(mp['minrelaytxfee']) == 1000,
                'expected default relay policy')
        require(rpc('getconnectioncount') == 0, 'nodes must be isolated')
    for name in ('miner', 'dev', 'other'):
        C('createwallet', name)

    def addr(name):
        return C('getnewaddress', '', 'bech32m', wallet=name)

    def spk(a):
        return C('validateaddress', a)['scriptPubKey']

    C('generatetoaddress', 110, addr('miner'))
    dev = [addr('dev') for _ in range(GROW)]
    fund_txid = C('sendmany', '', {a: UTXO_BTC for a in dev}, wallet='miner')
    C('generatetoaddress', 1, addr('miner'))
    for h in range(1, C('getblockcount') + 1):
        require(R('submitblock', C('getblock', C('getblockhash', h), 0)) is None, ['block copy failed', h])
    require(C('getbestblockhash') == R('getbestblockhash'), 'tips differ')
    fund = C('decoderawtransaction', C('gettransaction', fund_txid, wallet='miner')['hex'])
    by_spk = {o['scriptPubKey']['hex']: o['n'] for o in fund['vout'] if sats(o['value']) == UTXO_SAT}
    require(all(spk(a) in by_spk for a in dev), 'funding outputs missing')
    pts = [(fund_txid, by_spk[spk(a)], spk(a)) for a in dev]
    change_spk = bytes.fromhex(spk(addr('dev')))
    child_spk = bytes.fromhex(spk(addr('dev')))
    pay_spk = bytes.fromhex(spk(addr('other')))
    foreign_spk = bytes.fromhex(spk(addr('other')))

    def sign(ins, outs, wallet):
        hx = b.ser_tx([(t, n) for t, n, _, _ in ins], outs)
        prev = [{'txid': t, 'vout': n, 'scriptPubKey': s, 'amount': round(a / 1e8, 8)} for t, n, s, a in ins]
        r = C('signrawtransactionwithwallet', hx, prev, 'DEFAULT', wallet=wallet)
        require(r.get('complete'), ['signing incomplete', r.get('errors')])
        d = C('decoderawtransaction', r['hex'])
        return r['hex'], int(d['weight']), d['txid']

    def sweep(n, fee):
        total = n * UTXO_SAT
        return sign([(t, k, s, UTXO_SAT) for t, k, s in pts[:n]],
                    [(total - fee - PAY_SAT, change_spk), (PAY_SAT, pay_spk)], 'dev')

    def tma(n, fee):
        return bool(R('testmempoolaccept', [sweep(n, fee)[0]], 0)[0]['allowed'])

    _, w_o, _ = sweep(SHARED, 1000)
    v_o = cdiv(w_o, 4)
    fee_o = cdiv(ORIG_KVB * v_o, 1000)
    hx_o, w_o2, txid_o = sweep(SHARED, fee_o)
    require(w_o2 == w_o, 'original weight moved with fee')
    out_val = SHARED * UTXO_SAT - fee_o - PAY_SAT
    c_in = [(txid_o, 0, change_spk.hex(), out_val)]
    _, w_c, _ = sign(c_in, [(out_val - 1000, child_spk)], 'dev')
    v_c = cdiv(w_c, 4)
    fee_c = cdiv(PKG_KVB * (v_o + v_c), 1000) - fee_o
    hx_a, w_c2, txid_a = sign(c_in, [(out_val - fee_c, child_spk)], 'dev')
    require(w_c2 == w_c, 'child weight moved with fee')
    hx_b, w_b, txid_b = sign([(txid_o, 1, pay_spk.hex(), PAY_SAT)], [(PAY_SAT - FEE_B, foreign_spk)], 'other')
    v_b = cdiv(w_b, 4)
    journal = [{'txid': txid_a, 'fee': fee_c, 'vsize': v_c}]

    shapes = (('same', SHARED), ('grow', GROW))
    n_of = dict(shapes)
    Vs = {s: cdiv(sweep(n, 1000)[1], 4) for s, n in shapes}

    def decide(rpc, J):
        rb, fees, desc, st = readback(rpc, fz, b, txid_o)
        got, why = r7.rb7(fz, r6, rb, fee_o, v_o, fees, desc, J)
        return {'decision': why, 'readback': rb, 'stamp_sequence': st[1],
                'descendants': None if desc is None else [d['txid'] for d in desc],
                'quote': {s: None if got is None else w.quote_wsimd(fee_o, v_o, V, I_MAX, *got) for s, V in Vs.items()}}

    def phase(tag, J):
        rc, rr = decide(C, J), decide(R, J)
        dfee_r = rr['readback']['inclusive_modified_fee_sat']
        row = {'phase': tag, 'coordinator_read': rc, 'receiver_read': rr, 'receiver_dfee_sat': dfee_r,
               'receiver_min_sat': {}, 'cells': {}}
        for s, n in shapes:
            want = b.core_model(fee_o, v_o, Vs[s], dfee_r, 1000, 1000, 1000)
            require(tma(n, want) and not tma(n, want - 1), ['receiver minimum differs from model', tag, s, want])
            row['receiver_min_sat'][s] = want
            for who, rd in (('coordinator_read', rc), ('receiver_read', rr)):
                q = rd['quote'][s]
                cell = {'quote_sat': q}
                if q is not None:
                    ok = tma(n, q)
                    require(ok == (q >= want), ['admission inconsistent', tag, s, who, q, want])
                    cell.update(admitted=ok, over_receiver_sat=q - want)
                row['cells'].setdefault(who, {})[s] = cell
        return row

    rows = {}
    for rpc in (C, R):
        require(rpc('sendrawtransaction', hx_o, 0) == txid_o, 'original submission failed')
    rows['a'] = phase('a_no_child', [])
    require(C('sendrawtransaction', hx_a, 0) == txid_a, 'child A submission failed')
    rows['b'] = phase('b_own_child_not_relayed', journal)
    require(R('sendrawtransaction', hx_a, 0) == txid_a, 'child A relay failed')
    rows['c'] = phase('c_own_child_relayed', journal)
    require(R('sendrawtransaction', hx_b, 0) == txid_b, 'foreign child submission failed')
    rows['d'] = phase('d_foreign_child_at_receiver', journal)
    require(txid_b not in C('getrawmempool'), 'foreign child leaked to coordinator')

    dec = {k: (r['coordinator_read']['decision'], r['receiver_read']['decision']) for k, r in rows.items()}
    require(dec == {'a': ('no_descendants', 'no_descendants'), 'b': ('priced_own', 'own_descendant_missing'),
                    'c': ('priced_own', 'priced_own'), 'd': ('priced_own', 'foreign_descendant')},
            ['decision table', dec])
    a, bb, c, d = rows['a'], rows['b'], rows['c'], rows['d']
    for s in Vs:
        require(a['cells']['receiver_read'][s]['admitted'], ['no-child quote refused', s])
        cr = c['cells']['receiver_read'][s]
        sd = b.sigma_d(fee_o, v_o, Vs[s], fee_o + fee_c, v_o + v_c, I_MAX)
        require(cr['quote_sat'] == sd == c['cells']['coordinator_read'][s]['quote_sat'] and cr['admitted'],
                ['own relayed child quote', s, cr, sd])
        require(bb['cells']['receiver_read'][s]['quote_sat'] is None, ['RB7R quoted unrelayed child', s])
        require(d['cells']['receiver_read'][s]['quote_sat'] is None, ['RB7R quoted with foreign child', s])
        cb = bb['cells']['coordinator_read'][s]
        require(cb['admitted'] and cb['over_receiver_sat'] > 0, ['phase b coordinator cell', s, cb])
        cd = d['cells']['coordinator_read'][s]
        require(cd['quote_sat'] is not None and not cd['admitted'], ['phase d coordinator cell', s, cd])
    b_over = {s: bb['cells']['coordinator_read'][s]['over_receiver_sat'] for s in Vs}
    d_short = {s: -d['cells']['coordinator_read'][s]['over_receiver_sat'] for s in Vs}
    require(max(b_over.values()) > fee_c, ['RB7 residual bound not exceeded', b_over, fee_c])
    wrong_coord = sum(1 for k in ('b', 'd') for s in Vs)
    shown_r = [(k, s) for k in rows for s in Vs if rows[k]['cells']['receiver_read'][s]['quote_sat'] is not None]
    require(all(rows[k]['cells']['receiver_read'][s]['admitted'] for k, s in shown_r), 'receiver-read refused')
    return {'core': net['subversion'], 'v_o': v_o, 'fee_o': fee_o, 'v_c': v_c, 'fee_c': fee_c, 'v_b': v_b,
            'fee_b': FEE_B, 'Vs': Vs, 'rows': rows, 'decisions': dec,
            'phase_b_coordinator_over_receiver_sat': b_over, 'phase_d_coordinator_short_sat': d_short,
            'coordinator_read_wrong_cells': wrong_coord, 'receiver_read_shown_cells': len(shown_r),
            'receiver_read_refused_cells': 0}


def main():
    hashes = {rel: sha(rel) for rel in (FREEZE, WSIMD, RB6, RB7, BASE)}
    hashes['self'] = sha(SELF)
    for rel, want in PINNED.items():
        require(hashes[rel] == want, ['pinned hash changed', rel, hashes[rel]])
    fz = load(FREEZE, 'v06_rb_freeze')
    w = load(WSIMD, 'v06_wsimd')
    r6 = load(RB6, 'v06_rb6')
    r7 = load(RB7, 'v06_rb7')
    b = load(BASE, 'rt721_base')
    for mod, names in ((fz, ('v06_readback', 'rb_row')), (w, ('quote_wsimd',)), (r6, ('rb6',)),
                       (r7, ('rb7', 'vectors7')),
                       (b, ('Node', 'ser_tx', 'sigma_d', 'core_model', 'cdiv', 'sats'))):
        for n in names:
            require(callable(getattr(mod, n, None)), 'missing callable ' + n)
    n7 = r7.vectors7(fz, r6)
    require(n7 == 11, ['RB7 vector count', n7])
    tmp = tempfile.mkdtemp(prefix='sitoshi-rb7r-')
    nodes = []
    try:
        for name in ('coordinator', 'receiver'):
            path = os.path.join(tmp, name)
            os.mkdir(path)
            node = b.Node(path, [])
            nodes.append(node)
            node.ready()
        res = scenario(nodes[0].call, nodes[1].call, fz, w, r6, r7, b)
    finally:
        for node in nodes:
            node.close()
        shutil.rmtree(tmp, ignore_errors=True)
    record = {
        'schema': 'sitoshi/sit-bip-0102-v06-rb7r-receiver-readback/1',
        'decision': {
            'v0.6_rule': ('sigma-ws-imd + RB1-RB6 + RB7, all byte-unchanged, evaluated on a readback from the broadcast '
                          'endpoint (RB7R R1), stable across a (tip, mempool_sequence) stamp (R2); the replacement is '
                          'submitted only to that endpoint.'),
            'withdrawn': ('RB7 residual clause. Turn 742 said an unrelayed own child raises the quote by at most its '
                          'journal fee. On the grown replacement the excess over the receiver minimum is larger.'),
            'outside_label': 'endpoint authentication; mempool changes after the final stamp.',
            'deferred_v0.7': 'pricing children not signed by this wallet (unchanged from RB7).',
        },
        'vectors_rb7': [n7, 11],
        'live': res,
        'source_sha256': hashes,
        'scope': ('Fee display only. Two isolated Core 28 regtest nodes at a common tip, default relay policy, one own '
                  'child and one foreign child. No consensus change; R5.4, R8 and R9.1 unchanged.'),
        'verify_cmd': 'python3 ' + SELF,
        'wall_seconds': round(time.time() - T0, 1),
    }
    print(json.dumps(record, indent=1, sort_keys=True, default=str))
    rows = res['rows']
    cq = rows['c']['cells']['receiver_read']
    print('PASS SIT-BIP-0102 v0.6 RB7R: %s; RB7 vectors %d/11; child %d vB / %d sat; unrelayed own child: coordinator '
          'read over receiver same %d / grow %d sat (child fee %d), receiver read withholds; relayed: both quote same '
          '%d / grow %d admitted (receiver min %d / %d); foreign %d sat child at receiver: coordinator quote short '
          'same %d / grow %d (refused), receiver read withholds; coordinator-read wrong cells %d/8, receiver-read '
          'shown %d, refused 0; %.1fs' % (
              res['core'], n7, res['v_c'], res['fee_c'], res['phase_b_coordinator_over_receiver_sat']['same'],
              res['phase_b_coordinator_over_receiver_sat']['grow'], res['fee_c'], cq['same']['quote_sat'],
              cq['grow']['quote_sat'], rows['c']['receiver_min_sat']['same'], rows['c']['receiver_min_sat']['grow'],
              FEE_B, res['phase_d_coordinator_short_sat']['same'], res['phase_d_coordinator_short_sat']['grow'],
              res['coordinator_read_wrong_cells'], res['receiver_read_shown_cells'], time.time() - T0))


if __name__ == '__main__':
    main()
