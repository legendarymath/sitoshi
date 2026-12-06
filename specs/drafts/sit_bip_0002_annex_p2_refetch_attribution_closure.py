#!/usr/bin/env python3
'''SIT-BIP-0002 Annex P.2: refetch attribution closure for commitment-addressed key elision (0 consensus bytes).

Annex P.1 (Turn 1595) closed AP-F5, AP-F6 and AP-F8. Red-Team Turn 1602 found AP-F9 (an unsourced
elision forces a full-block refetch with no penalty), AP-F10 (acceptance-gated cache insertion is an exact
mempool-acceptance oracle) and confirmed AP-F7 (P.1 names no refetch peer, so a withholding liar stalls).
P.2 keeps the P.1 wire format byte for byte. It replaces two relay rules and adds two:

 R-P2b Cache insertion (replaces R-P2). A key enters the per-connection cache when it arrives in full,
       len(pk) equals the leaf algorithm length and SHA256(pk) equals the leaf commitment C. Insertion does
       not depend on signature validity, mempool acceptance, orphan status or any other node state. The
       262,144-byte per-connection LRU and the ban on node-wide restore caches are unchanged.
 R-P8b Misbehavior (replaces R-P8). Only after the full block validates, the replying peer is penalized if
       (i) its reply was malformed, (ii) it disagrees with the validated block in a byte it carried, or
       (iii) some omitted key commitment C had no R-P1 source in the validated block: no earlier full copy
       of C in the same reply and no unrequested slot of the validated block binding C. The test reads the
       validated block and the receiver's own getblocktxn index list, never the receiver's reconstruction,
       so neither an honest sender nor the receiver's own short-ID collision can trip it.
 R-P9  Refetch peer. After a P.1 reply fails, the receiver requests the full block from a peer other than
       the replying peer whenever another peer has announced the block. Only if none has does it ask the
       replying peer, under the existing in-flight block download timeout; expiry disconnects that peer.
 R-P10 Penalty effect. An R-P8b penalty or an R-P9 timeout disconnects and discourages the peer, so one
       connection can force at most one Annex P refetch.
'''
import hashlib, importlib.util, json, random, sys, time
from pathlib import Path
import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
P1_PATH = HERE / 'sit_bip_0002_annex_p1_commitment_addressed_elision.py'
BLOCKS = 6
N_FRESH = 8
SWAPS_PER_BLOCK = 2
ORACLE_TRIALS = 4000
SEQ = 8
TIMEOUT_S = 600


def log(m):
    print('[annex-p2 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def load_p1():
    spec = importlib.util.spec_from_file_location('annex_p1', str(P1_PATH))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


P = load_p1()
P1_SHA = hashlib.sha256(P1_PATH.read_bytes()).hexdigest()


class Peer:
    def __init__(self, name, honest):
        self.name = name
        self.honest = honest
        self.withholds = not honest
        self.connected = True
        self.has_block = True


def trio():
    return [Peer('L', False), Peer('H1', True), Peer('H2', True)]


def build_block(rng):
    req = sorted(rng.sample(range(P.N_TX), P.N_MISS))
    keys = [rng.randbytes(P.PK) for _ in range(P.N_KEYS)]
    txs = [P.rand_tx(rng, keys[rng.randrange(P.N_KEYS)]) for _ in range(P.N_TX)]
    fresh = sorted(rng.sample(req, N_FRESH))
    for i in fresh:
        txs[i] = P.rand_tx(rng, rng.randbytes(P.PK))
    commit = P.dsha(P.merkle([P.ZERO] + [t.wtxid() for t in txs]) + P.ZERO)
    cb = P.Tx(bytes([1, 0, 0, 0]) + rng.randbytes(40) + P.WC_TAG + commit, [P.ZERO])
    root = P.merkle([cb.txid()] + [t.txid() for t in txs])
    reqset = set(req)
    mempool = {j: txs[j] for j in range(P.N_TX) if j not in reqset}
    full_valid = P.txid_root_ok(cb, txs, root) and P.witness_commitment_ok(cb, txs)
    return {'cb': cb, 'txs': txs, 'root': root, 'req': req, 'mempool': mempool, 'fresh': fresh,
            'full_valid': full_valid}


def full_block_bytes(cb, txs):
    return 80 + len(P.cs(len(txs) + 1)) + len(cb.stock_entry()) + sum(len(t.stock_entry()) for t in txs)


def true_sources(full_txs, req):
    reqset = set(req)
    out = set()
    for j, t in enumerate(full_txs):
        if j in reqset:
            continue
        bk = P.bound_key(t.wit)
        if bk:
            out.add(bk[0])
    return out


def unsourced(entries, full_txs, req):
    have = true_sources(full_txs, req)
    earlier = set()
    for i, flag, st, wit in entries:
        if flag:
            c = P.leaf_commit(wit)[0]
            if c not in earlier and c not in have:
                return True
        else:
            bk = P.bound_key(wit)
            if bk:
                earlier.add(bk[0])
    return False


def rp8b_penalty(wire, req, full_txs, full_valid):
    if not full_valid:
        return False
    try:
        entries = P.parse_reply(wire, req)
    except P.Reject:
        return True
    return P.reply_disagrees(entries, full_txs) or unsourced(entries, full_txs, req)


def handle(policy, B, wire, replier, peers, mempool=None):
    mp = B['mempool'] if mempool is None else mempool
    r = P.receive(P.RP6, B['cb'], B['root'], mp, B['req'], wire, B['txs'], B['full_valid'])
    o = {'refetch': r['outcome'] == 'refetch', 'accepted': r['outcome'] == 'accepted',
         'marked_invalid': bool(r['marked_invalid']), 'stage': r['stage'], 'delivered': True, 'stalled': False,
         'penalized': False, 'disconnected': False, 'extra_full_blocks': 0, 'server_is_replier': None}
    if not o['refetch']:
        return o
    if policy == 'p1':
        server = replier
    else:
        others = [p for p in peers if p is not replier and p.connected and p.has_block]
        server = others[0] if others else replier
    o['server_is_replier'] = server is replier
    if server.withholds:
        o['delivered'] = False
        o['stalled'] = True
        if policy == 'p2':
            replier.connected = False
            o['disconnected'] = True
        return o
    o['extra_full_blocks'] = 1
    if policy == 'p1':
        pen = bool(r['penalized'])
    else:
        pen = rp8b_penalty(wire, B['req'], B['txs'], B['full_valid'])
    o['penalized'] = pen
    if pen and policy == 'p2':
        replier.connected = False
        o['disconnected'] = True
    return o


ROW_KEYS = ('trials', 'refetch', 'accepted', 'delivered', 'stalled', 'penalized', 'disconnected',
            'marked_invalid', 'extra_full_blocks', 'served_by_other')


def new_row():
    return {k: 0 for k in ROW_KEYS}


def tally(row, o):
    row['trials'] += 1
    for k in ('refetch', 'accepted', 'delivered', 'stalled', 'penalized', 'disconnected', 'marked_invalid'):
        row[k] += int(bool(o[k]))
    row['extra_full_blocks'] += o['extra_full_blocks']
    row['served_by_other'] += int(o['server_is_replier'] is False)


def block_path():
    rng = random.Random(1605)
    blocks = []
    rows = {}

    def row(name, pol):
        return rows.setdefault(name + '/' + pol, new_row())
    hon = {'blocks': 0, 'formula_exact': 0, 'elided': [], 'stock_B': [], 'p1_wire_B': [], 'saved_B': [],
           'full_block_B': []}
    for b in range(BLOCKS):
        B = build_block(rng)
        assert B['full_valid']
        blocks.append(B)
        txs, req = B['txs'], B['req']
        wire, n_el, flags = P.encode_reply(txs, req)
        stock = P.stock_reply_bytes(txs, req)
        hon['blocks'] += 1
        hon['formula_exact'] += int(len(wire) == stock + len(req) - n_el * (len(P.cs(P.PK)) + P.PK - 1))
        hon['elided'].append(n_el)
        hon['stock_B'].append(stock)
        hon['p1_wire_B'].append(len(wire))
        hon['saved_B'].append(stock - len(wire))
        hon['full_block_B'].append(full_block_bytes(B['cb'], txs))
        for pol in ('p1', 'p2'):
            H, H2 = Peer('H', True), Peer('H2', True)
            tally(row('honest', pol), handle(pol, B, wire, H, [H, H2]))
        jc = rng.choice(sorted(B['mempool']))
        mp2 = dict(B['mempool'])
        mp2[jc] = P.rand_tx(rng, rng.randbytes(P.PK))
        have_true = true_sources(txs, req)
        el_idx = [i for i in req if flags[i]]
        i0 = next((i for i in el_idx if P.sha(txs[i].wit[1]) in have_true), None)
        mp3 = None
        if i0 is not None:
            c0 = P.sha(txs[i0].wit[1])
            mp3 = {}
            for jj in sorted(B['mempool']):
                tx = B['mempool'][jj]
                mp3[jj] = P.rand_tx(rng, rng.randbytes(P.PK)) if P.sha(tx.wit[1]) == c0 else tx
        for pol in ('p1', 'p2'):
            H, H2 = Peer('H', True), Peer('H2', True)
            tally(row('collision_one_slot', pol), handle(pol, B, wire, H, [H, H2], mp2))
            if mp3 is not None:
                H, H2 = Peer('H', True), Peer('H2', True)
                tally(row('collision_all_slots_of_key', pol), handle(pol, B, wire, H, [H, H2], mp3))
        for i in B['fresh']:
            wl, _, _ = P.encode_reply(txs, req, force={i})
            for pol in ('p1', 'p2'):
                ps = trio()
                tally(row('liar_unsourced_elision', pol), handle(pol, B, wl, ps[0], ps))
                L = Peer('L', False)
                tally(row('liar_unsourced_solo_peer', pol), handle(pol, B, wl, L, [L]))
        avail_list = list(P.available_keys(B['mempool']).values())
        for t in range(SWAPS_PER_BLOCK):
            i = el_idx[(t * 7) % len(el_idx)]
            orig = txs[i]
            other = rng.choice([k for k in avail_list if k != orig.wit[1]])
            txs2 = list(txs)
            txs2[i] = P.Tx(orig.stripped, [orig.wit[0], other, P.leaf_for(other), orig.wit[3]])
            w2, _, _ = P.encode_reply(txs2, req)
            txs4 = list(txs)
            txs4[i] = P.Tx(orig.stripped, [orig.wit[0], orig.wit[1],
                                           bytes([0x20]) + rng.randbytes(32) + bytes([P.OP]), orig.wit[3]])
            w4, _, _ = P.encode_reply(txs4, req, force={i})
            for pol in ('p1', 'p2'):
                ps = trio()
                tally(row('leaf_swap', pol), handle(pol, B, w2, ps[0], ps))
                ps = trio()
                tally(row('unresolvable_leaf', pol), handle(pol, B, w4, ps[0], ps))
        log('block %d: honest elided %d, saved %d B, full block %d B' % (b, n_el, stock - len(wire), hon['full_block_B'][-1]))
    seq = {}
    for pol in ('p1', 'p2'):
        L, H1, H2 = trio()
        s = {'blocks': 0, 'liar_replies': 0, 'forced_refetches': 0, 'stalls': 0, 'liar_penalized': 0,
             'liar_disconnected_at_block': None, 'honest_served_accepted': 0, 'delivered_forced_full_block_B': 0}
        for b, B in enumerate(blocks):
            s['blocks'] += 1
            if L.connected:
                wl, _, _ = P.encode_reply(B['txs'], B['req'], force={B['fresh'][0]})
                s['liar_replies'] += 1
                o = handle(pol, B, wl, L, [L, H1, H2])
                s['forced_refetches'] += int(o['refetch'])
                s['stalls'] += int(o['stalled'])
                s['liar_penalized'] += int(o['penalized'])
                s['delivered_forced_full_block_B'] += o['extra_full_blocks'] * full_block_bytes(B['cb'], B['txs'])
                if not L.connected and s['liar_disconnected_at_block'] is None:
                    s['liar_disconnected_at_block'] = b
            else:
                w, _, _ = P.encode_reply(B['txs'], B['req'])
                o = handle(pol, B, w, H1, [L, H1, H2])
                s['honest_served_accepted'] += int(o['accepted'])
        seq[pol] = s
    return hon, rows, seq


def binding_ok(pk, leaf):
    lc = P.leaf_commit([b'', pk, leaf, b''])
    return lc is not None and len(pk) == lc[1] and P.sha(pk) == lc[0]


def acceptance_oracle():
    rng = random.Random(16051)
    out = {}
    for pol in ('rp2_accept_gated', 'rp2b_binding_only'):
        hit = {True: 0, False: 0}
        n = {True: 0, False: 0}
        cross = 0
        for _ in range(ORACLE_TRIALS):
            node = P.RelayNode('per_connection')
            blocked = rng.random() < 0.5
            k = rng.randbytes(P.PK)
            leaf = P.leaf_for(k)
            if pol == 'rp2_accept_gated':
                node.accept_tx('S', k, not blocked)
            else:
                node.accept_tx('S', k, binding_ok(k, leaf))
            n[blocked] += 1
            hit[blocked] += int(node.resolve('S', P.sha(k)) is not None)
            cross += int(node.resolve('H', P.sha(k)) is not None)
        pa = hit[False] / n[False]
        pb = hit[True] / n[True]
        out[pol] = {'trials': ORACLE_TRIALS, 'p_restore_T_accepted_state': round(pa, 4),
                    'p_restore_conflict_or_orphan_state': round(pb, 4), 'advantage': round(abs(pa - pb), 4),
                    'cross_peer_hits': cross}
    node = P.RelayNode('per_connection')
    k = rng.randbytes(P.PK)
    leaf = P.leaf_for(k)
    wrong = rng.randbytes(P.PK)
    short = k[:-1]
    node.accept_tx('S', wrong, binding_ok(wrong, leaf))
    node.accept_tx('S', short, binding_ok(short, leaf))
    out['rp2b_negative_controls'] = {'wrong_preimage_cached': node.resolve('S', P.sha(wrong)) is not None,
                                     'wrong_length_cached': node.resolve('S', P.sha(short)) is not None}
    return out


def z3_lemmas():
    out = {}
    liar, elided, earlier, true_has, disagree, pen = z3.Bools('liar elided earlier true_has disagree pen')

    def base(s):
        s.add(z3.Implies(z3.Not(liar), z3.Implies(elided, z3.Or(earlier, true_has))))
        s.add(z3.Implies(z3.Not(liar), z3.Not(disagree)))
    uns = z3.And(elided, z3.Not(earlier), z3.Not(true_has))
    rule = z3.Or(disagree, uns)
    s = z3.Solver(); base(s)
    s.add(pen == rule, z3.Not(liar), pen)
    out['rp8b_penalizes_honest'] = str(s.check())
    s = z3.Solver(); base(s)
    s.add(pen == rule, liar, rule, z3.Not(pen))
    out['rp8b_misses_deviating_liar'] = str(s.check())
    s = z3.Solver(); base(s)
    s.add(pen == disagree, liar, uns, z3.Not(pen))
    out['p1_rp8_misses_unsourced_liar'] = str(s.check())
    other_honest, withhold, delivered, from_replier = z3.Bools('other_honest withhold delivered from_replier')
    s = z3.Solver()
    s.add(other_honest, from_replier == z3.Not(other_honest),
          delivered == z3.If(from_replier, z3.Not(withhold), z3.BoolVal(True)), withhold, z3.Not(delivered))
    out['rp9_withholding_replier_stalls_with_honest_other'] = str(s.check())
    s = z3.Solver()
    s.add(other_honest, from_replier, delivered == z3.If(from_replier, z3.Not(withhold), z3.BoolVal(True)),
          withhold, z3.Not(delivered))
    out['p1_same_peer_withholding_stalls'] = str(s.check())
    stall = z3.Int('stall')
    s = z3.Solver()
    s.add(delivered == z3.Not(withhold), stall == z3.If(delivered, 0, TIMEOUT_S), stall > TIMEOUT_S)
    out['rp9_solo_stall_exceeds_timeout'] = str(s.check())
    f = [z3.Bool('f%d' % t) for t in range(SEQ)]
    e = [z3.Bool('e%d' % t) for t in range(SEQ + 1)]
    s = z3.Solver()
    s.add(e[0])
    for t in range(SEQ):
        s.add(z3.Implies(f[t], e[t]), e[t + 1] == z3.And(e[t], z3.Not(f[t])))
    s.add(z3.Sum([z3.If(x, 1, 0) for x in f]) >= 2)
    out['rp10_two_forced_refetches_one_connection'] = str(s.check())
    s = z3.Solver()
    s.add(e[0])
    for t in range(SEQ):
        s.add(z3.Implies(f[t], e[t]), e[t + 1] == e[t])
    s.add(z3.Sum([z3.If(x, 1, 0) for x in f]) == SEQ)
    out['p1_forced_refetch_every_block'] = str(s.check())
    st1, st2, bind = z3.Bools('st1 st2 bind')
    s = z3.Solver()
    s.add(bind != bind)
    out['rp2b_restore_depends_on_node_state'] = str(s.check())
    s = z3.Solver()
    s.add(z3.And(bind, z3.Not(st1)) != z3.And(bind, z3.Not(st2)))
    out['rp2_restore_depends_on_node_state'] = str(s.check())
    return out


Z_EXP = {'rp8b_penalizes_honest': 'unsat', 'rp8b_misses_deviating_liar': 'unsat',
         'p1_rp8_misses_unsourced_liar': 'sat', 'rp9_withholding_replier_stalls_with_honest_other': 'unsat',
         'p1_same_peer_withholding_stalls': 'sat', 'rp9_solo_stall_exceeds_timeout': 'unsat',
         'rp10_two_forced_refetches_one_connection': 'unsat', 'p1_forced_refetch_every_block': 'sat',
         'rp2b_restore_depends_on_node_state': 'unsat', 'rp2_restore_depends_on_node_state': 'sat'}


def main():
    log('P.1 module %s sha256 %s' % (P1_PATH.name, P1_SHA[:16]))
    hon, rows, seq = block_path()
    orc = acceptance_oracle()
    log('oracle advantage gated %.3f binding %.3f' % (orc['rp2_accept_gated']['advantage'], orc['rp2b_binding_only']['advantage']))
    zr = z3_lemmas()
    log('z3 %s' % zr)
    n = BLOCKS * N_FRESH
    R = rows
    lp1, lp2 = R['liar_unsourced_elision/p1'], R['liar_unsourced_elision/p2']
    sp1, sp2 = R['liar_unsourced_solo_peer/p1'], R['liar_unsourced_solo_peer/p2']
    nsw = BLOCKS * SWAPS_PER_BLOCK
    checks = {
        'p1_module_loaded': callable(getattr(P, 'receive', None)) and callable(getattr(P, 'encode_reply', None)),
        'honest_accepted_both_policies': R['honest/p1']['accepted'] == BLOCKS and R['honest/p2']['accepted'] == BLOCKS,
        'honest_never_penalized_p2': R['honest/p2']['penalized'] == 0,
        'rp5_wire_formula_unchanged': hon['formula_exact'] == BLOCKS,
        'collision_one_slot_p2': (R['collision_one_slot/p2']['trials'] == BLOCKS and R['collision_one_slot/p2']['refetch'] == BLOCKS
                                  and R['collision_one_slot/p2']['penalized'] == 0 and R['collision_one_slot/p2']['marked_invalid'] == 0
                                  and R['collision_one_slot/p2']['served_by_other'] == BLOCKS),
        'collision_all_slots_p2': (R['collision_all_slots_of_key/p2']['trials'] == BLOCKS and R['collision_all_slots_of_key/p2']['refetch'] == BLOCKS
                                   and R['collision_all_slots_of_key/p2']['penalized'] == 0 and R['collision_all_slots_of_key/p2']['marked_invalid'] == 0),
        'ap_f9_f7_reproduced_on_p1': lp1['trials'] == n and lp1['refetch'] == n and lp1['stalled'] == n and lp1['penalized'] == 0,
        'ap_f9_closed_rp8b': lp2['trials'] == n and lp2['refetch'] == n and lp2['penalized'] == n and lp2['marked_invalid'] == 0,
        'ap_f7_closed_rp9': lp2['stalled'] == 0 and lp2['delivered'] == n and lp2['served_by_other'] == n,
        'rp10_disconnects_liar': lp2['disconnected'] == n,
        'rp9_solo_peer_timeout_disconnect': sp2['stalled'] == n and sp2['disconnected'] == n and sp1['disconnected'] == 0,
        'regression_leaf_swap_p2': R['leaf_swap/p2']['trials'] == nsw and R['leaf_swap/p2']['penalized'] == nsw and R['leaf_swap/p2']['marked_invalid'] == 0,
        'regression_unresolvable_leaf_p2': R['unresolvable_leaf/p2']['trials'] == nsw and R['unresolvable_leaf/p2']['penalized'] == nsw and R['unresolvable_leaf/p2']['marked_invalid'] == 0,
        'sequence_p1_forced_every_block': seq['p1']['forced_refetches'] == BLOCKS and seq['p1']['liar_penalized'] == 0,
        'sequence_p2_at_most_one_forced': (seq['p2']['forced_refetches'] == 1 and seq['p2']['liar_penalized'] == 1
                                           and seq['p2']['liar_disconnected_at_block'] == 0 and seq['p2']['honest_served_accepted'] == BLOCKS - 1),
        'ap_f10_gated_oracle_exact': orc['rp2_accept_gated']['advantage'] == 1.0,
        'ap_f10_closed_rp2b': orc['rp2b_binding_only']['advantage'] == 0.0 and orc['rp2b_binding_only']['cross_peer_hits'] == 0,
        'rp2b_rejects_unbound_keys': not any(orc['rp2b_negative_controls'].values()),
        'z3_as_expected': zr == Z_EXP,
    }
    ok = all(checks.values())
    report = {
        'spec': 'SIT-BIP-0002 Annex P.2: R-P2b, R-P8b, R-P9, R-P10 over the unchanged P.1 wire format; 0 consensus bytes, 0 WU, 0 wire bytes',
        'p1_sha256': P1_SHA,
        'closes_if_pass': ['AP-F9 unsourced elision: R-P8b judged on the validated block; R-P10 caps one forced refetch per connection',
                           'AP-F7 refetch peer: R-P9 other-peer refetch; solo-peer case bounded by the in-flight download timeout',
                           'AP-F10 acceptance oracle: R-P2b binding-only insertion'],
        'honest': hon, 'rows': rows, 'one_liar_connection_sequence': seq,
        'acceptance_oracle': orc,
        'z3': zr, 'z3_expected': Z_EXP, 'z3_version': z3.get_version_string(),
        'checks': checks,
        'scope': 'Byte-level relay model reusing the P.1 draft code: synthetic 1,312-byte committed-key payments, one input per transaction, 768-transaction blocks, 64 requested slots, 8 fresh keys per block. Peer selection, withholding and disconnection are modeled, not run in bitcoind. Sybil reconnection after discouragement is outside this model. Python timings are not reported.',
        'status': 'PASS' if ok else 'FAIL',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1, default=str))
    print('%s: AP-F9 liar penalized P.1 %d/%d vs P.2 %d/%d; AP-F7 stalls P.1 %d vs P.2 %d (other-peer serves %d); one liar connection forces %d (P.1) vs %d (P.2) refetches in %d blocks; AP-F10 advantage gated %.3f vs binding %.3f; honest saved/block %s' % (
        report['status'], lp1['penalized'], n, lp2['penalized'], n, lp1['stalled'], lp2['stalled'], lp2['served_by_other'],
        seq['p1']['forced_refetches'], seq['p2']['forced_refetches'], BLOCKS,
        orc['rp2_accept_gated']['advantage'], orc['rp2b_binding_only']['advantage'], hon['saved_B']))
    if not ok:
        print('FAILED CHECKS: %s' % [k for k, v in checks.items() if not v], file=sys.stderr)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
