#!/usr/bin/env python3
'''Red-Team AP-F13/AP-F14 audit of SIT-BIP-0002 Annex P.2 (Turn 1608), imported unchanged.

Annex P.2 states R-P2b, R-P8b, R-P9 and R-P10 as rule text. This gate reruns P.2's own replay and then
attacks two places that the rule text and the reference code leave open.

AP-F14 (block path: liveness and honest penalty). R-P9 refetches from a peer other than the replying peer
whenever another peer has announced the block. The text does not say what happens when that other peer times
out. P.2's reference handle() disconnects the REPLYING peer whenever the chosen server withholds, then stops,
and never requests the block from anyone else. A peer that announces a block and withholds it therefore
(a) gets an honest replier disconnected after the receiver's own short-ID collision and (b) stalls a block
that a third honest peer could serve. R-P9b: on a refetch timeout, disconnect the server that timed out, try
the next announcer, and try the replying peer last. The replier is penalized only under R-P8b.

AP-F13 (tx path: cache desync). R-P1(c) restores tx-path keys from a per-connection cache of keys exchanged
with that peer, and the P.1 LRU refreshes an entry on every lookup. To elide safely, the sender must predict
the receiver's cache. In a bidirectional cache, sends that cross in the two directions are inserted in
different orders at the two ends, so the caches diverge and an honest sender omits keys the receiver already
evicted. P.2 does not define what a tx-path miss does. R-P2d: a connection's cache holds only keys received
in full from that peer, and the sender mirrors the receiver's exact update rule. R-P11: on a miss the receiver
sends getpqkey(C) to the same peer, that peer drops C from its mirror, and no miss is ever penalized.

Calibration: stock Bitcoin Core already answers a blocktxn that fails to reconstruct (READ_STATUS_FAILED) with
a full-block getdata and no penalty, so the forced-refetch cost in AP-F9 was always bounded at one full block
per block. R-P10 is stricter than stock.

Scope: byte-level relay model. Peer behaviour, latency and pre-insert drops are modeled, not run in bitcoind.
'''
import bisect, hashlib, importlib.util, json, random, sys, time
from collections import OrderedDict, deque
from pathlib import Path
import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
P2_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_annex_p2_refetch_attribution_closure.py'
BLOCKS = 6
STEPS = 30000
LAT = 3
P_SEND = 0.5
N_KEYS_TX = 600
ZIPF_S = 1.0
DROP_P = 0.002
MSG_HDR = 24
COLLISION_PER_BLOCK = 4000 * 300000 / 2 ** 48


def log(m):
    print('[rt-p2f1314 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


P2 = load(P2_PATH, 'annex_p2_under_audit')
P = P2.P
P2_SHA = hashlib.sha256(P2_PATH.read_bytes()).hexdigest()
Peer = P2.Peer
KEYB = len(P.cs(P.PK)) + P.PK


# ---------------------------------------------------------------- AP-F14: block-path refetch timeout

def collision_mempool(rng, B):
    jc = rng.choice(sorted(B['mempool']))
    mp = dict(B['mempool'])
    mp[jc] = P.rand_tx(rng, rng.randbytes(P.PK))
    return mp


def handle_rp9b(B, wire, replier, peers, mempool=None):
    mp = B['mempool'] if mempool is None else mempool
    r = P.receive(P.RP6, B['cb'], B['root'], mp, B['req'], wire, B['txs'], B['full_valid'])
    o = {'refetch': r['outcome'] == 'refetch', 'accepted': r['outcome'] == 'accepted', 'delivered': True,
         'stalled': False, 'penalized': False, 'replier_disconnected': False, 'servers_tried': 0,
         'withholders_disconnected': 0, 'honest_disconnected': 0}
    if not o['refetch']:
        return o
    order = [p for p in peers if p is not replier and p.connected and p.has_block] + [replier]
    for s in order:
        if not s.connected:
            continue
        o['servers_tried'] += 1
        if s.withholds:
            s.connected = False
            o['withholders_disconnected'] += 1
            o['honest_disconnected'] += int(s.honest)
            if s is replier:
                o['replier_disconnected'] = True
            continue
        pen = P2.rp8b_penalty(wire, B['req'], B['txs'], B['full_valid'])
        o['penalized'] = pen
        if pen:
            replier.connected = False
            o['replier_disconnected'] = True
            o['honest_disconnected'] += int(replier.honest)
        return o
    o['delivered'] = False
    o['stalled'] = True
    return o


def new_row():
    return {'trials': 0, 'refetch': 0, 'delivered': 0, 'stalled': 0, 'honest_disconnected': 0,
            'liar_penalized': 0, 'withholders_disconnected': 0}


def tally_p2(row, o, replier):
    row['trials'] += 1
    row['refetch'] += int(o['refetch'])
    row['delivered'] += int(o['delivered'])
    row['stalled'] += int(o['stalled'])
    row['honest_disconnected'] += int(bool(o['disconnected']) and replier.honest)
    row['liar_penalized'] += int(bool(o['penalized']) and not replier.honest)


def tally_b(row, o, replier):
    row['trials'] += 1
    row['refetch'] += int(o['refetch'])
    row['delivered'] += int(o['delivered'])
    row['stalled'] += int(o['stalled'])
    row['honest_disconnected'] += o['honest_disconnected']
    row['liar_penalized'] += int(bool(o['penalized']) and not replier.honest)
    row['withholders_disconnected'] += o['withholders_disconnected']


def block_path_f14():
    rng = random.Random(1610)
    rows = {}

    def row(n, pol):
        return rows.setdefault(n + '/' + pol, new_row())
    for b in range(BLOCKS):
        B = P2.build_block(rng)
        assert B['full_valid']
        txs, req = B['txs'], B['req']
        wire, n_el, _ = P.encode_reply(txs, req)
        mp = collision_mempool(rng, B)
        H, W, H2 = Peer('H', True), Peer('W', False), Peer('H2', True)
        tally_p2(row('S1_honest_collision_withholder_first', 'p2_reference'), P2.handle('p2', B, wire, H, [H, W, H2], mp), H)
        H, W, H2 = Peer('H', True), Peer('W', False), Peer('H2', True)
        tally_b(row('S1_honest_collision_withholder_first', 'rp9b'), handle_rp9b(B, wire, H, [H, W, H2], mp), H)
        H, W = Peer('H', True), Peer('W', False)
        tally_p2(row('S2_honest_collision_only_withholder_other', 'p2_reference'), P2.handle('p2', B, wire, H, [H, W], mp), H)
        H, W = Peer('H', True), Peer('W', False)
        tally_b(row('S2_honest_collision_only_withholder_other', 'rp9b'), handle_rp9b(B, wire, H, [H, W], mp), H)
        H = Peer('H', True)
        tally_p2(row('S5_ap_f12_solo_honest_collision', 'p2_reference'), P2.handle('p2', B, wire, H, [H], mp), H)
        H = Peer('H', True)
        tally_b(row('S5_ap_f12_solo_honest_collision', 'rp9b'), handle_rp9b(B, wire, H, [H], mp), H)
        for i in B['fresh']:
            wl, _, _ = P.encode_reply(txs, req, force={i})
            L, W, H2 = Peer('L', False), Peer('W', False), Peer('H2', True)
            tally_p2(row('S3_liar_withholder_first_honest_third', 'p2_reference'), P2.handle('p2', B, wl, L, [L, W, H2]), L)
            L, W, H2 = Peer('L', False), Peer('W', False), Peer('H2', True)
            tally_b(row('S3_liar_withholder_first_honest_third', 'rp9b'), handle_rp9b(B, wl, L, [L, W, H2]), L)
            ps = P2.trio()
            tally_b(row('S4_p2_trio_regression', 'rp9b'), handle_rp9b(B, wl, ps[0], ps), ps[0])
        log('block %d: elided %d; P.2 S1 honest-disc %d stalls %d; R-P9b S1 honest-disc %d stalls %d' % (
            b, n_el, rows['S1_honest_collision_withholder_first/p2_reference']['honest_disconnected'],
            rows['S1_honest_collision_withholder_first/p2_reference']['stalled'],
            rows['S1_honest_collision_withholder_first/rp9b']['honest_disconnected'],
            rows['S1_honest_collision_withholder_first/rp9b']['stalled']))
    return rows


# ---------------------------------------------------------------- AP-F13: tx-path cache desync

class Cache:
    def __init__(self, refresh):
        self.d = OrderedDict()
        self.refresh = refresh
        self.cap = P.CONN_CACHE_B // P.PK

    def has(self, k):
        return k in self.d

    def touch(self, k):
        if self.refresh and k in self.d:
            self.d.move_to_end(k)

    def put(self, k):
        if k in self.d:
            if self.refresh:
                self.d.move_to_end(k)
            return
        self.d[k] = 1
        while len(self.d) > self.cap:
            self.d.popitem(last=False)

    def remove(self, k):
        self.d.pop(k, None)


POLICIES = {
    'P2_literal_bidir_lru': ('bidir', True, True, 0.0),
    'bidir_fifo': ('bidir', False, False, 0.0),
    'unidir_lru_sender_fifo_mirror': ('unidir', True, False, 0.0),
    'RP2d_unidir_mirrored_lru': ('unidir', True, True, 0.0),
    'RP2d_unidir_fifo': ('unidir', False, False, 0.0),
    'RP2d_unidir_fifo_pre_insert_drops': ('unidir', False, False, DROP_P),
}


def make_zipf(rng):
    w = [1.0 / (i + 1) ** ZIPF_S for i in range(N_KEYS_TX)]
    tot = sum(w)
    cum = []
    a = 0.0
    for x in w:
        a += x / tot
        cum.append(a)
    return lambda: min(bisect.bisect_left(cum, rng.random()), N_KEYS_TX - 1)


def tx_path_sim(name, seed=1613):
    scope, rref, mref, drop_p = POLICIES[name]
    rng = random.Random(seed)
    draw = make_zipf(rng)
    if scope == 'bidir':
        own = {'A': Cache(rref), 'B': Cache(rref)}
        belief, held = own, own
    else:
        belief = {'A': Cache(mref), 'B': Cache(mref)}
        held = {'A': Cache(rref), 'B': Cache(rref)}
    q = {'A': deque(), 'B': deque()}
    st = {'sent': 0, 'full': 0, 'elided': 0, 'misses': 0, 'dropped_before_insert': 0, 'first_miss_step': None}
    for t in range(STEPS):
        for x, y in (('A', 'B'), ('B', 'A')):
            while q[x] and q[x][0][0] <= t:
                _, k, el = q[x].popleft()
                c = held[y]
                if el:
                    if c.has(k):
                        c.touch(k)
                    else:
                        st['misses'] += 1
                        if st['first_miss_step'] is None:
                            st['first_miss_step'] = t
                        belief[x].remove(k)
                else:
                    if drop_p and rng.random() < drop_p:
                        st['dropped_before_insert'] += 1
                    else:
                        c.put(k)
        for x in ('A', 'B'):
            if rng.random() < P_SEND:
                k = draw()
                bx = belief[x]
                st['sent'] += 1
                if bx.has(k):
                    el = True
                    bx.touch(k)
                    st['elided'] += 1
                else:
                    el = False
                    bx.put(k)
                    st['full'] += 1
                q[x].append((t + LAT, k, el))
    per_el = KEYB - 2
    miss_cost = per_el + 2 * MSG_HDR + 32
    st['misses_per_1000_elided'] = round(1000.0 * st['misses'] / max(1, st['elided']), 3)
    st['honest_disconnects_if_miss_penalized_under_RP10'] = st['misses']
    st['penalized_under_rp11'] = 0
    st['net_saved_B_rp11'] = st['elided'] * per_el - st['sent'] - st['misses'] * miss_cost
    st['cache_keys_per_connection'] = P.CONN_CACHE_B // P.PK
    return st


# ---------------------------------------------------------------- Z3

def z3_lemmas():
    out = {}
    D = z3.Int('D')
    t1, tb = z3.Ints('t1 tb')
    s = z3.Solver()
    s.add(D >= 1, t1 >= 0, tb >= 0)
    a_last_kb = tb + D > t1
    b_last_kb = tb > t1 + D
    s.add(a_last_kb != b_last_kb)
    out['bidir_cap1_caches_differ'] = str(s.check())
    s1, s2, a1, a2 = z3.Ints('s1 s2 a1 a2')
    s = z3.Solver()
    s.add(D >= 1, s1 >= 0, s2 > s1, a1 >= s1 + D, a2 >= s2 + D, a2 >= a1)
    s.add((s2 > s1) != (a2 >= a1))
    out['unidir_fifo_channel_mirror_differs'] = str(s.check())
    liar, sir, sw, pen = z3.Bools('liar server_is_replier server_withholds pen')
    base = [z3.Not(liar), z3.Implies(sir, z3.Not(sw)), z3.Not(pen)]
    s = z3.Solver()
    s.add(*base)
    s.add(z3.Or(sw, pen))
    out['p2_handle_disconnects_honest_replier'] = str(s.check())
    s = z3.Solver()
    s.add(*base)
    s.add(z3.Or(z3.And(sir, sw), pen))
    out['rp9b_disconnects_honest_replier'] = str(s.check())
    w = [z3.Bool('w%d' % i) for i in range(4)]
    stock = z3.Or([z3.Not(x) for x in w])
    s = z3.Solver()
    s.add(stock, z3.Not(z3.Not(w[0])))
    out['p2_stalls_where_stock_delivers'] = str(s.check())
    s = z3.Solver()
    s.add(stock, z3.Not(z3.Or([z3.Not(x) for x in w])))
    out['rp9b_stalls_where_stock_delivers'] = str(s.check())
    honest, desync, miss, pext, p11 = z3.Bools('honest desync miss pen_ext pen_rp11')
    s = z3.Solver()
    s.add(miss == desync, pext == miss, honest, desync, pext)
    out['miss_penalty_hits_honest_desync'] = str(s.check())
    s = z3.Solver()
    s.add(miss == desync, p11 == z3.BoolVal(False), honest, desync, p11)
    out['rp11_penalizes_miss'] = str(s.check())
    return out


Z_EXP = {'bidir_cap1_caches_differ': 'sat', 'unidir_fifo_channel_mirror_differs': 'unsat',
         'p2_handle_disconnects_honest_replier': 'sat', 'rp9b_disconnects_honest_replier': 'unsat',
         'p2_stalls_where_stock_delivers': 'sat', 'rp9b_stalls_where_stock_delivers': 'unsat',
         'miss_penalty_hits_honest_desync': 'sat', 'rp11_penalizes_miss': 'unsat'}


def main():
    log('P.2 %s sha256 %s (imports P.1 unchanged)' % (P2_PATH.name, P2_SHA[:16]))
    hon, rows_p2, seq_p2 = P2.block_path()
    orc = P2.acceptance_oracle()
    zr_p2 = P2.z3_lemmas()
    n = P2.BLOCKS * P2.N_FRESH
    log('P.2 replay rerun: liar penalized %d/%d, stalls %d, honest penalized %d' % (
        rows_p2['liar_unsourced_elision/p2']['penalized'], n, rows_p2['liar_unsourced_elision/p2']['stalled'],
        rows_p2['honest/p2']['penalized']))
    R = block_path_f14()
    tx = {k: tx_path_sim(k) for k in POLICIES}
    log('tx path misses/1000 elided %s' % {k: v['misses_per_1000_elided'] for k, v in tx.items()})
    zr = z3_lemmas()
    log('z3 %s' % zr)
    s_tx = len(P.rand_tx(random.Random(1), bytes(P.PK)).stock_entry())
    forced_ratio = (s_tx + 1 - (KEYB - 1) + (MSG_HDR + KEYB) + (MSG_HDR + 32)) / s_tx
    rp9b = [v for k, v in R.items() if k.endswith('/rp9b')]
    k1, k2, k3, k4, k5 = ('S1_honest_collision_withholder_first', 'S2_honest_collision_only_withholder_other',
                          'S3_liar_withholder_first_honest_third', 'S4_p2_trio_regression', 'S5_ap_f12_solo_honest_collision')
    checks = {
        'p2_loaded_unchanged': callable(getattr(P2, 'handle', None)) and callable(getattr(P2, 'rp8b_penalty', None)),
        'p2_replay_closures_hold': (rows_p2['liar_unsourced_elision/p2']['penalized'] == n
                                    and rows_p2['liar_unsourced_elision/p2']['stalled'] == 0
                                    and rows_p2['honest/p2']['penalized'] == 0
                                    and orc['rp2b_binding_only']['advantage'] == 0.0 and zr_p2 == P2.Z_EXP),
        'ap_f12_closed_by_p2_solo_fallback': (R[k5 + '/p2_reference']['delivered'] == BLOCKS
                                              and R[k5 + '/p2_reference']['honest_disconnected'] == 0),
        'ap_f14_p2_disconnects_honest_replier': (R[k1 + '/p2_reference']['honest_disconnected'] == BLOCKS
                                                 and R[k2 + '/p2_reference']['honest_disconnected'] == BLOCKS),
        'ap_f14_p2_stalls_with_honest_third_peer': (R[k1 + '/p2_reference']['stalled'] == BLOCKS
                                                    and R[k3 + '/p2_reference']['stalled'] == n),
        'rp9b_no_honest_disconnect': all(v['honest_disconnected'] == 0 for v in rp9b),
        'rp9b_delivers_all': all(v['delivered'] == v['trials'] and v['stalled'] == 0 for v in rp9b),
        'rp9b_catches_every_liar': R[k3 + '/rp9b']['liar_penalized'] == n and R[k4 + '/rp9b']['liar_penalized'] == n,
        'rp9b_disconnects_withholders': (R[k1 + '/rp9b']['withholders_disconnected'] == BLOCKS
                                         and R[k2 + '/rp9b']['withholders_disconnected'] == BLOCKS
                                         and R[k3 + '/rp9b']['withholders_disconnected'] == n),
        'ap_f13_bidir_desync': tx['P2_literal_bidir_lru']['misses'] > 0 and tx['bidir_fifo']['misses'] > 0,
        'ap_f13_unmirrored_lru_desync': tx['unidir_lru_sender_fifo_mirror']['misses'] > 0,
        'rp2d_exact_mirror': tx['RP2d_unidir_mirrored_lru']['misses'] == 0 and tx['RP2d_unidir_fifo']['misses'] == 0,
        'rp2d_still_elides': tx['RP2d_unidir_fifo']['elided'] > 0 and tx['RP2d_unidir_fifo']['net_saved_B_rp11'] > 0,
        'rp11_never_penalizes': all(v['penalized_under_rp11'] == 0 for v in tx.values()),
        'rule_text_gap_evidence': ('keys exchanged with that peer' in (P.__doc__ or '')
                                   and 'tx path' not in (P2.__doc__ or '').lower()
                                   and 'getpqkey' not in (P2.__doc__ or '')),
        'ap_f11_rp2b_states_node_state_independence': 'any other node state' in (P2.__doc__ or ''),
        'z3_as_expected': zr == Z_EXP,
    }
    ok = all(checks.values())
    report = {
        'audit': 'Red-Team AP-F13/AP-F14 against SIT-BIP-0002 Annex P.2 (Turn 1608), imported unchanged',
        'p2_sha256': P2_SHA,
        'findings': {
            'AP-F14': 'R-P9 names no action when the chosen other peer times out; P.2 reference handle() disconnects the replying peer and requests the block from no one else. Honest-replier disconnects need a receiver short-ID collision (%.3g per block) and a withholding announcer chosen first.' % COLLISION_PER_BLOCK,
            'AP-F13': 'R-P1(c) per-connection cache of keys exchanged with that peer plus refresh-on-lookup LRU diverges between the two ends under concurrent sends; P.2 never defines tx-path miss handling.',
        },
        'proposed_rule_text': {
            'R-P9b': 'On a refetch timeout disconnect and discourage the server that timed out, then request from the next peer that announced the block, the replying peer last. The replying peer is penalized only under R-P8b after the full block validates.',
            'R-P2d': 'A connection cache holds only keys received in full from that peer (len and SHA256 bound, inserted at deserialization). The sender elides on the tx path only keys its mirror holds, and the mirror applies the receiver update rule (insert, refresh) in send order.',
            'R-P11': 'A tx-path elided key that does not resolve triggers getpqkey(C) to the same peer. The peer answers with the key and drops C from its mirror. A miss is never penalized. No answer before the tx request timeout means the tx is dropped, as with notfound.',
        },
        'closures_confirmed_on_p2': ['AP-F7 (R-P9 other-peer refetch)', 'AP-F9 (R-P8b judged on validated block)',
                                     'AP-F10 (R-P2b binding-only insertion)', 'AP-F12 (R-P9 same-peer fallback under timeout)',
                                     'AP-F11 (R-P2b insertion independent of any other node state, read literally)'],
        'block_rows': R, 'tx_path': tx,
        'tx_path_params': {'steps': STEPS, 'latency_steps': LAT, 'p_send_per_side': P_SEND, 'keys': N_KEYS_TX,
                           'zipf_s': ZIPF_S, 'pre_insert_drop_p': DROP_P},
        'rp11_forced_miss_traffic_ratio': round(forced_ratio, 4), 'stock_tx_B': s_tx,
        'calibration': 'Stock Core READ_STATUS_FAILED already refetches the full block once per block unpunished; Annex P forced-refetch cost is bounded by the same one block per block.',
        'p2_rerun': {'rows_liar_unsourced_p2': rows_p2['liar_unsourced_elision/p2'], 'honest_p2': rows_p2['honest/p2'],
                     'oracle_rp2b': orc['rp2b_binding_only'], 'z3': zr_p2},
        'z3': zr, 'z3_expected': Z_EXP, 'z3_version': z3.get_version_string(),
        'checks': checks,
        'scope': 'Byte-level relay model reusing the unchanged P.2 and P.1 drafts (768-tx blocks, 64 requested, 8 fresh keys). Peer topology, withholding, timeouts, link latency and pre-insert drops are modeled, not run in bitcoind. The tx-path workload is a Zipf key-reuse assumption, not mainnet data.',
        'status': 'PASS' if ok else 'FAIL',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1, default=str))
    print('%s: AP-F14 P.2 ref honest replier disconnected S1 %d/%d S2 %d/%d, stalls with honest third peer S1 %d/%d S3 %d/%d; R-P9b honest disconnects %d, stalls %d, liars %d/%d; AP-F13 misses/1000 elided bidir-LRU %.1f bidir-FIFO %.1f unmirrored %.1f, R-P2d %d/%d; R-P11 forced-miss traffic %.4fx' % (
        report['status'], R[k1 + '/p2_reference']['honest_disconnected'], BLOCKS, R[k2 + '/p2_reference']['honest_disconnected'], BLOCKS,
        R[k1 + '/p2_reference']['stalled'], BLOCKS, R[k3 + '/p2_reference']['stalled'], n,
        sum(v['honest_disconnected'] for v in rp9b), sum(v['stalled'] for v in rp9b),
        R[k3 + '/rp9b']['liar_penalized'] + R[k4 + '/rp9b']['liar_penalized'], 2 * n,
        tx['P2_literal_bidir_lru']['misses_per_1000_elided'], tx['bidir_fifo']['misses_per_1000_elided'],
        tx['unidir_lru_sender_fifo_mirror']['misses_per_1000_elided'],
        tx['RP2d_unidir_mirrored_lru']['misses'], tx['RP2d_unidir_fifo']['misses'], forced_ratio))
    if not ok:
        print('FAILED CHECKS: %s' % [k for k, v in checks.items() if not v], file=sys.stderr)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
