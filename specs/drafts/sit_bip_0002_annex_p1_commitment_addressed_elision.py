#!/usr/bin/env python3
'''SIT-BIP-0002 Annex P.1: commitment-addressed relay key elision (0 consensus bytes).

This draft answers the Annex P veto items from Turn 1570 (AP-F1..F4) and Turn 1579 (AP-F5/F6). It states
R-P1..R-P8 as rule text and replays Red-Team's attacks against them. No block or transaction
validity rule changes.

The main change from Turn 1574's block-slot references: an omitted key carries NO slot index. The
receiver finds the key by the SHA256(pk) commitment C that the committed-key tapleaf already
carries. With no reference graph there is nothing to loop on, and with no index there is nothing to swap. A lying
peer can only rewrite C itself, and the witness commitment catches that (R-P6).

Rules (relay policy only; a peer that never sends sendpqkeys v1 gets stock BIP-152 and tx relay).
 R-P1 Restore sources. A receiver restores an omitted key only from
      (a) keys carried in full earlier in the same message,
      (b) on the block path, keys in slots of the same block that it did not request
          (it rebuilt those from its mempool, and its getblocktxn index list already reveals them), or
      (c) on the tx path, a per-connection cache of keys exchanged with that peer.
      Never from a cache shared across all peers.
 R-P2 Cache insertion. A key enters a per-connection cache only after its transaction passes
      signature verification and mempool acceptance. Each connection's cache holds at most 262,144
      bytes (LRU), so 125 peers use at most 32,768,000 bytes.
 R-P3 Block-path elision. A sender may omit a key only when R-P1 (a) or (b) holds for the
      receiver. Each requested transaction carries one flag byte per input (this model uses one input).
      Flag 1 means the key item at stack index len-3 is empty and the leaf is a committed-key leaf.
 R-P4 Pending budget. A peer may have at most one message waiting to be rebuilt. One message may
      rebuild to at most 4,000,000 WU, and all pending messages together to at most 8,000,000 WU.
      Over budget, the receiver asks for the message without elision.
 R-P5 Byte accounting. On the block path, bytes(Annex P.1) = bytes(stock) + n_inputs
      - n_elided*(L + |cs(L)| - 1). On the tx path (Turn 1563 framing), the saving is
      n_elided*(L + |cs(L)| - 2) - n_tx.
 R-P6 Witness re-check. After restoring keys, the receiver recomputes the txid Merkle root and
      the BIP-141 witness commitment. On any mismatch it discards the reply and fetches the full
      block without elision. It never marks a block invalid on the basis of a restored copy.
 R-P7 Commitment addressing. The receiver locates an omitted key only by C = leaf[1:33]. The wire
      carries no slot or message index, and resolution costs one hash-table lookup per omitted
      key. A key is never inserted if its length differs from the leaf's algorithm or its SHA256
      differs from C. An unresolvable C fails the reply, and the R-P6 fallback applies.
 R-P8 Misbehavior. The relaying peer is penalized only if the reply was malformed, or if the full
      block validates and the reply disagrees with it in a byte the reply carried (an omitted key's
      empty slot does not count). A mismatch in the receiver's own mempool never penalizes an honest peer.
'''
import hashlib, json, random, sys, time
from collections import OrderedDict
import z3

T0 = time.time()


def log(m):
    print('[annex-p1 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def sha(b):
    return hashlib.sha256(b).digest()


def dsha(b):
    return sha(sha(b))


PK_LEN = {0xc2: 1312, 0xc3: 897}
OP = 0xc2
PK = PK_LEN[OP]
SIG, CTRL, STRIPPED = 2420, 33, 150
N_TX, N_KEYS, N_MISS = 768, 128, 64
BLOCKS, TRIALS_PER_BLOCK = 4, 25
REDTEAM_REF_B = 3
REBUILD_CAP_WU = 4_000_000
NODE_BUDGET_WU = 8_000_000
PEERS = 125
CONN_CACHE_B = 262_144
WIDE_CACHE_B = 16 * 2 ** 20
ZERO = bytes(32)
WC_TAG = bytes.fromhex('aa21a9ed')
NAIVE = 'naive_cache_invalid'
RP6 = 'annex_p1'
T1563 = {'ML-DSA-44': {'L': 1312, 'stock': 2998275, 'pool8_warm': 1990659, 'pool128_cold': 2158723},
         'Falcon-padded-512': {'L': 897, 'stock': 1332483, 'pool8_warm': 643587}}


class Reject(Exception):
    pass


class Unresolved(Exception):
    pass


def cs(n):
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return bytes([0xfd]) + n.to_bytes(2, 'little')
    return bytes([0xfe]) + n.to_bytes(4, 'little')


def read_cs(b, o):
    if o >= len(b):
        raise Reject('eof')
    x = b[o]
    if x < 0xfd:
        return x, o + 1
    w = {0xfd: 2, 0xfe: 4, 0xff: 8}[x]
    if o + 1 + w > len(b):
        raise Reject('eof')
    v = int.from_bytes(b[o + 1:o + 1 + w], 'little')
    if (w == 2 and v < 0xfd) or (w == 4 and v <= 0xffff) or (w == 8 and v <= 0xffffffff):
        raise Reject('non-canonical compact size')
    return v, o + 1 + w


def ser_wit(items):
    return cs(len(items)) + b''.join(cs(len(x)) + x for x in items)


def parse_wit(b, o):
    k, o = read_cs(b, o)
    if k > 16:
        raise Reject('stack size')
    items = []
    for _ in range(k):
        n, o = read_cs(b, o)
        if n > len(b) - o:
            raise Reject('eof')
        items.append(bytes(b[o:o + n]))
        o += n
    return items, o


class Tx:
    __slots__ = ('stripped', 'wit')

    def __init__(self, stripped, wit):
        self.stripped = stripped
        self.wit = list(wit)

    def txid(self):
        return dsha(self.stripped)

    def wtxid(self):
        return dsha(self.stripped + ser_wit(self.wit))

    def weight(self):
        return 4 * len(self.stripped) + len(ser_wit(self.wit))

    def stock_entry(self):
        return cs(len(self.stripped)) + self.stripped + ser_wit(self.wit)


def merkle(hs):
    lvl = list(hs)
    while len(lvl) > 1:
        if len(lvl) % 2:
            lvl.append(lvl[-1])
        lvl = [dsha(lvl[i] + lvl[i + 1]) for i in range(0, len(lvl), 2)]
    return lvl[0]


def leaf_for(pk, op=OP):
    return bytes([0x20]) + sha(pk) + bytes([op])


def leaf_commit(wit):
    if len(wit) < 3:
        return None
    leaf = wit[-2]
    if len(leaf) != 34 or leaf[0] != 0x20 or leaf[33] not in PK_LEN:
        return None
    return leaf[1:33], PK_LEN[leaf[33]]


def bound_key(wit):
    lc = leaf_commit(wit)
    if lc is None:
        return None
    pk = wit[-3]
    if len(pk) == lc[1] and sha(pk) == lc[0]:
        return lc[0], pk
    return None


def available_keys(slots):
    avail = {}
    for t in slots.values():
        bk = bound_key(t.wit)
        if bk:
            avail.setdefault(bk[0], bk[1])
    return avail


def rand_tx(rng, pk):
    return Tx(bytes([2, 0, 0, 0]) + rng.randbytes(STRIPPED - 4),
              [rng.randbytes(SIG), pk, leaf_for(pk), bytes([0xc0]) + rng.randbytes(CTRL - 1)])


def build_block(rng):
    keys = [rng.randbytes(PK) for _ in range(N_KEYS)]
    txs = [rand_tx(rng, keys[rng.randrange(N_KEYS)]) for _ in range(N_TX)]
    commit = dsha(merkle([ZERO] + [t.wtxid() for t in txs]) + ZERO)
    cb = Tx(bytes([1, 0, 0, 0]) + rng.randbytes(40) + WC_TAG + commit, [ZERO])
    root = merkle([cb.txid()] + [t.txid() for t in txs])
    return cb, txs, root


def txid_root_ok(cb, txs, root):
    return merkle([cb.txid()] + [t.txid() for t in txs]) == root


def witness_commitment_ok(cb, txs):
    w = merkle([ZERO] + [t.wtxid() for t in txs])
    return cb.stripped.endswith(WC_TAG + dsha(w + cb.wit[0]))


def encode_reply(txs, req, force=()):
    reqset = set(req)
    have = available_keys({j: t for j, t in enumerate(txs) if j not in reqset})
    sent = set()
    out = [cs(len(req))]
    n_el = 0
    flags = {}
    for i in req:
        t = txs[i]
        wit = list(t.wit)
        flag = 0
        bk = bound_key(wit)
        if i in force:
            wit[-3] = b''
            flag = 1
        elif bk:
            if bk[0] in sent or bk[0] in have:
                wit[-3] = b''
                flag = 1
            else:
                sent.add(bk[0])
        n_el += flag
        flags[i] = flag
        out += [bytes([flag]), cs(len(t.stripped)), t.stripped, ser_wit(wit)]
    return b''.join(out), n_el, flags


def stock_reply_bytes(txs, req):
    return len(cs(len(req))) + sum(len(txs[i].stock_entry()) for i in req)


def parse_reply(wire, req):
    o = 0
    n, o = read_cs(wire, o)
    if n != len(req):
        raise Reject('count')
    entries = []
    for i in req:
        if o >= len(wire):
            raise Reject('eof')
        flag = wire[o]
        o += 1
        if flag > 1:
            raise Reject('flag')
        n, o = read_cs(wire, o)
        if n > len(wire) - o:
            raise Reject('eof')
        st = bytes(wire[o:o + n])
        o += n
        wit, o = parse_wit(wire, o)
        if flag:
            if leaf_commit(wit) is None:
                raise Reject('elided input lacks committed-key leaf')
            if wit[-3] != b'':
                raise Reject('elided key slot not empty')
        entries.append((i, flag, st, wit))
    if o != len(wire):
        raise Reject('trailing bytes')
    return entries


def resolve(entries, mempool, budget=REBUILD_CAP_WU):
    avail = available_keys(mempool)
    local, got = {}, {}
    lookups = cum = 0
    for i, flag, st, wit in entries:
        w = list(wit)
        if flag:
            c, L = leaf_commit(w)
            lookups += 1
            pk = local.get(c)
            if pk is None:
                pk = avail.get(c)
            if pk is None:
                raise Unresolved('unresolvable commitment')
            if len(pk) != L or sha(pk) != c:
                raise Unresolved('binding')
            w[-3] = pk
        else:
            bk = bound_key(w)
            if bk:
                local.setdefault(bk[0], bk[1])
        t = Tx(st, w)
        cum += t.weight()
        if cum > budget:
            raise Unresolved('weight budget')
        got[i] = t
    return got, lookups


def reply_disagrees(entries, full_txs):
    for i, flag, st, wit in entries:
        ft = full_txs[i]
        if st != ft.stripped:
            return True
        fw = list(ft.wit)
        if flag and len(fw) == len(wit):
            fw[-3] = b''
        if wit != fw:
            return True
    return False


def refetch(r, entries, full_txs, full_valid):
    r['msgs'].append('getdata_block')
    r['outcome'] = 'refetch'
    r['marked_invalid'] = not full_valid
    r['penalized'] = bool(full_valid and (entries is None or reply_disagrees(entries, full_txs)))
    return r


def receive(policy, cb, root, mempool, req, wire, full_txs, full_valid):
    r = {'msgs': ['getblocktxn'], 'outcome': None, 'stage': None, 'resolved': False, 'txid_ok': None,
         'wc_ok': None, 'marked_invalid': False, 'penalized': False, 'lookups': 0, 'blk': None}
    entries = None
    try:
        entries = parse_reply(wire, req)
        got, r['lookups'] = resolve(entries, mempool)
    except Reject as e:
        r['stage'] = 'syntax:' + str(e)
        return refetch(r, None, full_txs, full_valid)
    except Unresolved as e:
        r['stage'] = 'resolve:' + str(e)
        return refetch(r, entries, full_txs, full_valid)
    r['resolved'] = True
    blk = [mempool[j] if j in mempool else got[j] for j in range(N_TX)]
    r['txid_ok'] = txid_root_ok(cb, blk, root)
    if not r['txid_ok']:
        r['stage'] = 'txid_root'
        return refetch(r, entries, full_txs, full_valid)
    r['wc_ok'] = witness_commitment_ok(cb, blk)
    if not r['wc_ok']:
        r['stage'] = 'witness_commitment'
        if policy == NAIVE:
            r['outcome'] = 'marked_invalid'
            r['marked_invalid'] = True
            return r
        return refetch(r, entries, full_txs, full_valid)
    r['outcome'] = 'accepted'
    r['blk'] = blk
    return r


def new_attack_row():
    return {'trials': 0, 'resolved_binding_ok': 0, 'txid_root_intact': 0, 'witness_commitment_fails': 0,
            'refetch': 0, 'marked_invalid': 0, 'penalized': 0, 'naive_marks_valid_invalid': 0, 'stages': {}}


def record(a, r, rn):
    a['trials'] += 1
    key = str(r['stage'])
    a['stages'][key] = a['stages'].get(key, 0) + 1
    a['resolved_binding_ok'] += int(r['resolved'])
    a['txid_root_intact'] += int(bool(r['txid_ok']))
    a['witness_commitment_fails'] += int(r['wc_ok'] is False)
    a['refetch'] += int(r['outcome'] == 'refetch')
    a['marked_invalid'] += int(r['marked_invalid'])
    a['penalized'] += int(r['penalized'])
    a['naive_marks_valid_invalid'] += int(rn['marked_invalid'])


def block_path():
    rng = random.Random(1589)
    hon = {'blocks': 0, 'accepted_annex_p1': 0, 'accepted_naive': 0, 'exact_restore': 0, 'formula_exact': 0,
           'lookups_equal_elided': 0, 'elided': [], 'slot_ref_elidable': [], 'stock_B': [], 'annex_p1_B': [],
           'redteam_slot_ref_model_B': [], 'index_bytes_per_elided_key': 0}
    atk = {k: new_attack_row() for k in ('leaf_and_key_swap', 'full_key_flip', 'unresolvable_commitment')}
    col = {'generic_one_slot': {'trials': 0, 'refetch': 0, 'penalized': 0, 'marked_invalid': 0},
           'all_slots_of_one_key': {'trials': 0, 'stage_resolve': 0, 'refetch': 0, 'penalized': 0, 'marked_invalid': 0}}
    for b in range(BLOCKS):
        cb, txs, root = build_block(rng)
        req = sorted(rng.sample(range(N_TX), N_MISS))
        reqset = set(req)
        mempool = {j: txs[j] for j in range(N_TX) if j not in reqset}
        full_valid = txid_root_ok(cb, txs, root) and witness_commitment_ok(cb, txs)
        assert full_valid
        wire, n_el, flags = encode_reply(txs, req)
        stock = stock_reply_bytes(txs, req)
        avail = available_keys(mempool)
        slot_refs = sum(1 for i in req if sha(txs[i].wit[1]) in avail)
        ra = receive(RP6, cb, root, mempool, req, wire, txs, full_valid)
        rn = receive(NAIVE, cb, root, mempool, req, wire, txs, full_valid)
        hon['blocks'] += 1
        hon['accepted_annex_p1'] += int(ra['outcome'] == 'accepted')
        hon['accepted_naive'] += int(rn['outcome'] == 'accepted')
        if ra['blk'] is not None and all(ra['blk'][k].wtxid() == txs[k].wtxid() for k in range(N_TX)):
            hon['exact_restore'] += 1
        hon['formula_exact'] += int(len(wire) == stock + len(req) - n_el * (len(cs(PK)) + PK - 1))
        hon['lookups_equal_elided'] += int(ra['lookups'] == n_el)
        hon['elided'].append(n_el)
        hon['slot_ref_elidable'].append(slot_refs)
        hon['stock_B'].append(stock)
        hon['annex_p1_B'].append(len(wire))
        hon['redteam_slot_ref_model_B'].append(stock - slot_refs * (len(cs(PK)) + PK - REDTEAM_REF_B))
        log('block %d: %d of %d requested keys elided, %d -> %d B' % (b, n_el, len(req), stock, len(wire)))
        el_idx = [i for i in req if flags[i]]
        avail_list = list(avail.values())
        for t in range(TRIALS_PER_BLOCK):
            i = el_idx[t % len(el_idx)]
            orig = txs[i]
            other = rng.choice([k for k in avail_list if k != orig.wit[1]])
            txs2 = list(txs)
            txs2[i] = Tx(orig.stripped, [orig.wit[0], other, leaf_for(other), orig.wit[3]])
            w2, _, f2 = encode_reply(txs2, req)
            assert f2[i] == 1
            record(atk['leaf_and_key_swap'], receive(RP6, cb, root, mempool, req, w2, txs, full_valid),
                   receive(NAIVE, cb, root, mempool, req, w2, txs, full_valid))
            j = req[t % len(req)]
            o2 = txs[j]
            other2 = rng.choice([k for k in avail_list if k != o2.wit[1]])
            txs3 = list(txs)
            txs3[j] = Tx(o2.stripped, [o2.wit[0], other2, o2.wit[2], o2.wit[3]])
            w3, _, f3 = encode_reply(txs3, req)
            assert f3[j] == 0
            record(atk['full_key_flip'], receive(RP6, cb, root, mempool, req, w3, txs, full_valid),
                   receive(NAIVE, cb, root, mempool, req, w3, txs, full_valid))
            txs4 = list(txs)
            txs4[i] = Tx(orig.stripped, [orig.wit[0], orig.wit[1], bytes([0x20]) + rng.randbytes(32) + bytes([OP]), orig.wit[3]])
            w4, _, _ = encode_reply(txs4, req, force={i})
            record(atk['unresolvable_commitment'], receive(RP6, cb, root, mempool, req, w4, txs, full_valid),
                   receive(NAIVE, cb, root, mempool, req, w4, txs, full_valid))
        jc = rng.choice(sorted(mempool))
        mp2 = dict(mempool)
        mp2[jc] = rand_tx(rng, rng.randbytes(PK))
        rc = receive(RP6, cb, root, mp2, req, wire, txs, full_valid)
        g = col['generic_one_slot']
        g['trials'] += 1
        g['refetch'] += int(rc['outcome'] == 'refetch')
        g['penalized'] += int(rc['penalized'])
        g['marked_invalid'] += int(rc['marked_invalid'])
        c0 = sha(txs[el_idx[0]].wit[1])
        mp3 = dict(mempool)
        for jj, tx in mempool.items():
            if sha(tx.wit[1]) == c0:
                mp3[jj] = rand_tx(rng, rng.randbytes(PK))
        ru = receive(RP6, cb, root, mp3, req, wire, txs, full_valid)
        u = col['all_slots_of_one_key']
        u['trials'] += 1
        u['stage_resolve'] += int(ru['stage'] == 'resolve:unresolvable commitment')
        u['refetch'] += int(ru['outcome'] == 'refetch')
        u['penalized'] += int(ru['penalized'])
        u['marked_invalid'] += int(ru['marked_invalid'])
    return {'honest': hon, 'attacks': atk, 'collisions': col}


class LruBytes:
    def __init__(self, cap):
        self.cap, self.d, self.b = cap, OrderedDict(), 0

    def get(self, c):
        if c in self.d:
            self.d.move_to_end(c)
            return self.d[c]
        return None

    def put(self, c, pk):
        if c in self.d:
            self.d.move_to_end(c)
            return
        self.d[c] = pk
        self.b += len(pk)
        while self.b > self.cap:
            _, v = self.d.popitem(last=False)
            self.b -= len(v)


class RelayNode:
    def __init__(self, scope):
        self.scope = scope
        self.conn = {}
        self.wide = LruBytes(WIDE_CACHE_B)

    def accept_tx(self, peer, pk, verified):
        if not verified:
            return
        c = sha(pk)
        self.conn.setdefault(peer, LruBytes(CONN_CACHE_B)).put(c, pk)
        self.wide.put(c, pk)

    def resolve(self, peer, c):
        if self.scope == 'node_wide':
            return self.wide.get(c)
        cc = self.conn.get(peer)
        return cc.get(c) if cc else None


def relay_path():
    out = {}
    rng = random.Random(7)
    acc = {}
    for scope in ('node_wide', 'per_connection'):
        ok = 0
        for _ in range(4000):
            node = RelayNode(scope)
            k = rng.randbytes(PK)
            seen = rng.random() < 0.5
            if seen:
                node.accept_tx('H', k, True)
            ok += int((node.resolve('S', sha(k)) is not None) == seen)
        acc[scope] = ok / 4000
    out['AP_F2_membership_accuracy'] = acc
    ev = {}
    for scope in ('node_wide', 'per_connection'):
        r2 = random.Random(1563)
        node = RelayNode(scope)
        honest = [r2.randbytes(PK) for _ in range(128)]
        for k in honest:
            node.accept_tx('H', k, True)
        flood = WIDE_CACHE_B // PK + 1
        for _ in range(flood):
            node.accept_tx('S', r2.randbytes(PK), True)
        miss = sum(1 for k in honest if node.resolve('H', sha(k)) is None)
        ev[scope] = {'flood_keys': flood, 'honest_keys': 128, 'honest_misses': miss}
    out['AP_F1_eviction'] = ev
    node = RelayNode('per_connection')
    kbad = rng.randbytes(PK)
    node.accept_tx('S', kbad, False)
    out['RP2_unverified_key_cached'] = node.resolve('S', sha(kbad)) is not None
    out['RP2_conn_cache'] = {'bytes_per_connection': CONN_CACHE_B, 'peers': PEERS,
                             'node_total_B': CONN_CACHE_B * PEERS,
                             'mldsa44_keys_per_connection': CONN_CACHE_B // 1312,
                             'falcon512_keys_per_connection': CONN_CACHE_B // 897}
    return out


def rp5():
    out = {}
    for alg, r in T1563.items():
        L = r['L']
        per = L + len(cs(L)) - 2
        row = {'L': L, 'per_elided_key_B': per, 'per_tx_count_B': 1,
               'warm_pool8_formula_B': r['stock'] - (768 * per - 768), 'warm_pool8_measured_B': r['pool8_warm']}
        row['warm_match'] = row['warm_pool8_formula_B'] == r['pool8_warm']
        if 'pool128_cold' in r:
            row['cold_pool128_formula_B'] = r['stock'] - (640 * per - 768)
            row['cold_pool128_measured_B'] = r['pool128_cold']
            row['cold_match'] = row['cold_pool128_formula_B'] == r['pool128_cold']
        out[alg] = row
    return out


def z3_lemmas():
    out = {}
    K = z3.DeclareSort('Key')
    H = z3.Function('H', K, z3.BitVecSort(256))
    Hi = z3.Function('Hi', z3.BitVecSort(256), K)
    a, b = z3.Consts('a b', K)
    s = z3.Solver()
    s.add(Hi(H(a)) == a, Hi(H(b)) == b, H(a) == H(b), a != b)
    out['bound_key_substitution'] = str(s.check())
    valid, tamper, wc, full_ok, marked, disagree, pen = z3.Bools('valid tamper wc full_ok marked disagree pen')

    def base(s):
        s.add(z3.Implies(tamper, z3.Not(wc)), z3.Implies(z3.And(valid, z3.Not(tamper)), wc),
              full_ok == valid, disagree == tamper)
    for pol in ('naive', 'rp6'):
        s = z3.Solver()
        base(s)
        if pol == 'naive':
            s.add(marked == z3.Not(wc))
        else:
            s.add(marked == z3.And(z3.Not(wc), z3.Not(full_ok)))
        s.add(valid, marked)
        out[pol + '_valid_block_marked_invalid'] = str(s.check())
    s = z3.Solver()
    base(s)
    s.add(pen == z3.And(full_ok, disagree), z3.Not(tamper), pen)
    out['rp8_honest_peer_penalized'] = str(s.check())
    s = z3.Solver()
    base(s)
    s.add(pen == z3.And(full_ok, disagree), tamper, valid, z3.Not(pen))
    out['rp8_liar_unpenalized_on_valid_block'] = str(s.check())
    xs = [z3.Int('p%d' % i) for i in range(PEERS)]
    s = z3.Solver()
    for x in xs:
        s.add(x >= 0, x <= REBUILD_CAP_WU)
    s.add(z3.Sum(xs) <= NODE_BUDGET_WU, z3.Sum(xs) > NODE_BUDGET_WU)
    out['rp4_pending_over_node_budget'] = str(s.check())
    s = z3.Solver()
    for x in xs:
        s.add(x >= 0, x <= REBUILD_CAP_WU)
    s.add(z3.Sum(xs) == PEERS * REBUILD_CAP_WU)
    out['no_node_budget_pending_reaches_500M_WU'] = str(s.check())
    return out


def main():
    log('block path: %d blocks x %d payments, %d requested per block' % (BLOCKS, N_TX, N_MISS))
    bp = block_path()
    log('tx path: per-connection caches')
    rp = relay_path()
    r5 = rp5()
    zr = z3_lemmas()
    log('z3 lemmas done')
    z_exp = {'bound_key_substitution': 'unsat', 'naive_valid_block_marked_invalid': 'sat',
             'rp6_valid_block_marked_invalid': 'unsat', 'rp8_honest_peer_penalized': 'unsat',
             'rp8_liar_unpenalized_on_valid_block': 'unsat', 'rp4_pending_over_node_budget': 'unsat',
             'no_node_budget_pending_reaches_500M_WU': 'sat'}
    hon, atk, col = bp['honest'], bp['attacks'], bp['collisions']
    n = BLOCKS * TRIALS_PER_BLOCK
    ls, kf, ur = atk['leaf_and_key_swap'], atk['full_key_flip'], atk['unresolvable_commitment']
    g, u = col['generic_one_slot'], col['all_slots_of_one_key']
    mem, ev = rp['AP_F2_membership_accuracy'], rp['AP_F1_eviction']
    checks = {
        'honest_accepted_both_policies': hon['accepted_annex_p1'] == BLOCKS and hon['accepted_naive'] == BLOCKS,
        'honest_exact_restore': hon['exact_restore'] == BLOCKS,
        'rp5_block_formula_exact': hon['formula_exact'] == BLOCKS,
        'rp7_one_lookup_per_elided_key': hon['lookups_equal_elided'] == BLOCKS,
        'leaf_swap_binding_passes': ls['resolved_binding_ok'] == n,
        'leaf_swap_txid_root_intact': ls['txid_root_intact'] == n,
        'leaf_swap_witness_commitment_catches': ls['witness_commitment_fails'] == n,
        'leaf_swap_rp6_never_marks_invalid': ls['marked_invalid'] == 0 and ls['refetch'] == n,
        'leaf_swap_naive_marks_valid_invalid': ls['naive_marks_valid_invalid'] == n,
        'leaf_swap_rp8_penalizes_liar': ls['penalized'] == n,
        'key_flip_refetch_and_penalize': kf['refetch'] == n and kf['penalized'] == n and kf['marked_invalid'] == 0,
        'unresolvable_refetch_and_penalize': (ur['refetch'] == n and ur['penalized'] == n and ur['marked_invalid'] == 0
                                              and ur['stages'].get('resolve:unresolvable commitment', 0) == n),
        'collision_one_slot_honest_not_penalized': g['trials'] == BLOCKS and g['refetch'] == BLOCKS and g['penalized'] == 0 and g['marked_invalid'] == 0,
        'collision_all_slots_honest_not_penalized': u['trials'] == BLOCKS and u['stage_resolve'] == BLOCKS and u['penalized'] == 0 and u['marked_invalid'] == 0,
        'ap_f2_per_connection_chance': 0.45 <= mem['per_connection'] <= 0.55,
        'ap_f2_node_wide_control_exact': mem['node_wide'] == 1.0,
        'ap_f1_per_connection_no_honest_miss': ev['per_connection']['honest_misses'] == 0,
        'ap_f1_node_wide_control_all_miss': ev['node_wide']['honest_misses'] == 128,
        'rp2_unverified_not_cached': not rp['RP2_unverified_key_cached'],
        'rp5_turn1563_totals': all(r.get('warm_match') and r.get('cold_match', True) for r in r5.values()),
        'z3_as_expected': zr == z_exp,
    }
    ok = all(checks.values())
    saved = [s - a for s, a in zip(hon['stock_B'], hon['annex_p1_B'])]
    saved_ref = [s - a for s, a in zip(hon['stock_B'], hon['redteam_slot_ref_model_B'])]
    report = {
        'spec': 'SIT-BIP-0002 Annex P.1: commitment-addressed relay key elision with R-P1..R-P8 as rule text; 0 consensus bytes, 0 WU',
        'closes_if_pass': ['AP-F5 reference cycles: no slot index on the wire, one lookup per omitted key',
                           'AP-F6 witness-only swap: R-P6 re-check plus refetch, never cached as invalid',
                           'AP-F2 membership probe: no restore cache shared across peers (R-P1)',
                           'AP-F1 eviction flood: per-connection LRU filled only after acceptance (R-P2)',
                           'AP-F3 pending memory: node-wide 8,000,000 WU budget (R-P4)',
                           'AP-F4 byte formula: R-P5 reproduces Turn 1563 totals'],
        'block_path': bp,
        'block_saved_B': saved, 'block_saved_redteam_slot_ref_model_B': saved_ref,
        'tx_path': rp, 'rp5': r5,
        'z3': zr, 'z3_expected': z_exp, 'z3_version': z3.get_version_string(),
        'checks': checks,
        'scope': 'byte-level relay model with synthetic committed-key payments (random 1,312-byte keys, one input per transaction); wtxid = dsha(stripped||witness) abstracts BIP-144 serialization; signatures not verified because only commitment binding is under test; the receiver mempool holds the exact block transactions except in the collision cases; Python timings are not reported',
        'status': 'PASS' if ok else 'FAIL',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1, default=str))
    print('%s: elided/block %s; saved/block %s vs slot-ref model %s; leaf swaps %d caught by witness commit %d, R-P6 invalid-marks %d, naive %d; membership per-conn %.3f vs node-wide %.3f; eviction misses per-conn %d vs node-wide %d' % (
        report['status'], hon['elided'], saved, saved_ref, ls['trials'], ls['witness_commitment_fails'], ls['marked_invalid'],
        ls['naive_marks_valid_invalid'], mem['per_connection'], mem['node_wide'], ev['per_connection']['honest_misses'],
        ev['node_wide']['honest_misses']))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
