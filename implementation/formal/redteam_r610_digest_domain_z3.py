#!/usr/bin/env python3
# Red-Team audit of SIT-BIP-0002 R6.10, the OP_CHECKSIGPQ signing digest.
# 1. Z3: over every (hash_type, annex, ext_flag, ACP scriptPubKey length) layout, an
#    R6.10 PQ preimage (ext_flag=2) never equals a BIP-341 key-path (ext_flag=0) or
#    BIP-342 tapscript (ext_flag=1) preimage, nor a PQ preimage of another layout or
#    alg_id. Two negative controls must be SAT so the check is not vacuous.
# 2. An independent R6.10 implementation mutates transaction properties in each of the
#    14 (hash_type x annex) cells; the digest must change exactly when BIP-341 commits
#    the field.
# 3. Emits the 14-cell grid: a conformance corpus needs one expected-digest vector per
#    allowed cell, or a verifier wrong in an uncovered cell passes every vector.
import copy, hashlib, json, sys
import z3

HASH_TYPES = (0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83)
SPK_LENS = (23, 24, 26, 35)  # ser_string lengths: P2WPKH, P2SH, P2PKH, P2TR


def sha(b):
    return hashlib.sha256(b).digest()


def tagged(tag, msg):
    t = sha(tag.encode())
    return sha(t + t + msg)


def le(n, w):
    return n.to_bytes(w, 'little')


def ser(b):
    assert len(b) < 0xfd
    return bytes([len(b)]) + b


# ---------------- 1. symbolic layouts ----------------
def layout(ht, annex, ext, spk_len=35, alg=None, drop_alg=False):
    acp, out = ht & 0x80, ht & 3
    f = [('epoch', 1, 0), ('hash_type', 1, ht), ('nVersion', 4, None), ('nLockTime', 4, None)]
    if not acp:
        f += [(n, 32, None) for n in ('sha_prevouts', 'sha_amounts', 'sha_scriptpubkeys', 'sha_sequences')]
    if out not in (2, 3):
        f.append(('sha_outputs', 32, None))
    f.append(('spend_type', 1, 2 * ext + annex))
    if acp:
        f += [('outpoint', 36, None), ('amount', 8, None), ('scriptPubKey', spk_len, None), ('nSequence', 4, None)]
    else:
        f.append(('input_index', 4, None))
    if annex:
        f.append(('sha_annex', 32, None))
    if out == 3:
        f.append(('sha_single_output', 32, None))
    if ext >= 1:
        f += [('tapleaf_hash', 32, None), ('key_version', 1, 0), ('codesep_pos', 4, None)]
    if ext == 2:
        if not drop_alg:
            f.append(('alg_id', 1, alg))
        f.append(('pk_commit', 32, None))
    return f


def size(lay):
    return sum(n for _, n, _ in lay)


def spend_type_offset(lay):
    off = 0
    for name, n, _ in lay:
        if name == 'spend_type':
            return off
        off += n
    raise AssertionError('no spend_type')


def sym(lay, tag):
    out = []
    for name, n, const in lay:
        if const is None:
            out += [z3.BitVec('%s_%s_%d' % (tag, name, i), 8) for i in range(n)]
        else:
            assert n == 1
            out.append(z3.BitVecVal(const, 8))
    return out


def collide(l1, l2):
    if size(l1) != size(l2):
        return 'len'
    s = z3.Solver()
    s.add([x == y for x, y in zip(sym(l1, 'a'), sym(l2, 'b'))])
    return str(s.check())


def z3_domain():
    configs = []
    for ht in HASH_TYPES:
        for ax in (0, 1):
            for ext in (0, 1, 2):
                lens = SPK_LENS if ht & 0x80 else (35,)
                for sl in lens:
                    configs.append((ht, ax, ext, sl))
    offsets = {}
    for ht, ax, ext, sl in configs:
        offsets.setdefault(ht, set()).add(spend_type_offset(layout(ht, ax, ext, sl)))
    assert all(len(v) == 1 for v in offsets.values()), offsets
    tally = {'len': 0, 'unsat': 0}
    pq_pairs = 0
    for i in range(len(configs)):
        for j in range(i + 1, len(configs)):
            a, b = configs[i], configs[j]
            r = collide(layout(*a), layout(*b))
            assert r in ('len', 'unsat'), (a, b, r)
            tally[r] += 1
            if a[2] == 2 or b[2] == 2:
                pq_pairs += 1
    alg_unsat = 0
    for ht in HASH_TYPES:
        for ax in (0, 1):
            r = collide(layout(ht, ax, 2, alg=1), layout(ht, ax, 2, alg=2))
            assert r == 'unsat', (ht, ax, r)
            alg_unsat += 1
    c1 = collide(layout(0x00, 0, 2, alg=1, drop_alg=True), layout(0x00, 0, 2, alg=2, drop_alg=True))
    c2 = collide(layout(0x00, 0, 1), layout(0x00, 0, 1))
    assert c1 == 'sat' and c2 == 'sat', (c1, c2)
    return {
        'layouts': len(configs),
        'pairs': tally['len'] + tally['unsat'],
        'pairs_involving_pq': pq_pairs,
        'distinct_by_length': tally['len'],
        'z3_unsat_equal_length': tally['unsat'],
        'alg_id_pairs_unsat': alg_unsat,
        'spend_type_offset_by_hash_type': {('0x%02x' % k): min(v) for k, v in offsets.items()},
        'control_drop_alg_id': c1,
        'control_lazy_bip342_reuse': c2,
    }


# ---------------- 2. concrete R6.10 digest ----------------
class Tx:
    def __init__(self):
        self.version, self.locktime = 2, 0
        self.vin = [[sha(b'p0'), 0, 0xfffffffd], [sha(b'p1'), 1, 0xfffffffe]]
        self.vout = [[60000, bytes([0x51, 0x20]) + sha(b'o0')], [30000, bytes([0x00, 0x14]) + sha(b'o1')[:20]]]
        self.spent = [[100000, bytes([0x51, 0x20]) + sha(b's0')], [50000, bytes([0x51, 0x20]) + sha(b's1')]]


def sigmsg(tx, idx, ht, ext, annex, leaf, codesep, alg, pkc):
    if ht not in HASH_TYPES:
        raise ValueError('bad_hash_type')
    acp, out = ht & 0x80, ht & 3
    m = bytes([ht]) + le(tx.version, 4) + le(tx.locktime, 4)
    if not acp:
        m += sha(b''.join(t + le(n, 4) for t, n, _ in tx.vin))
        m += sha(b''.join(le(a, 8) for a, _ in tx.spent))
        m += sha(b''.join(ser(s) for _, s in tx.spent))
        m += sha(b''.join(le(q, 4) for _, _, q in tx.vin))
    if out not in (2, 3):
        m += sha(b''.join(le(v, 8) + ser(s) for v, s in tx.vout))
    m += bytes([2 * ext + (annex is not None)])
    if acp:
        t, n, q = tx.vin[idx]
        a, s = tx.spent[idx]
        m += t + le(n, 4) + le(a, 8) + ser(s) + le(q, 4)
    else:
        m += le(idx, 4)
    if annex is not None:
        assert annex[0] == 0x50
        m += sha(ser(annex))
    if out == 3:
        if idx >= len(tx.vout):
            raise ValueError('single_no_output')
        v, s = tx.vout[idx]
        m += sha(le(v, 8) + ser(s))
    if ext >= 1:
        m += leaf + bytes([0]) + le(codesep, 4)
    if ext == 2:
        m += bytes([alg]) + pkc
    return m


def digest(tx, kw):
    return tagged('TapSighash', bytes([0]) + sigmsg(tx, **kw))


def base_kw(ht, ax):
    return {'idx': 0, 'ht': ht, 'ext': 2, 'annex': (bytes([0x50]) + b'ax') if ax else None,
            'leaf': sha(b'leaf'), 'codesep': 0xffffffff, 'alg': 1, 'pkc': sha(b'pk')}


def put(c, i, v):
    c[i] = v


def swap_inputs(t, k):
    t.vin.reverse()
    t.spent.reverse()
    k['idx'] = 1


ALWAYS = lambda acp, out: True
NOT_ACP = lambda acp, out: not acp
MUTATIONS = [
    ('version', lambda t, k: setattr(t, 'version', 3), ALWAYS),
    ('locktime', lambda t, k: setattr(t, 'locktime', 800000), ALWAYS),
    ('own_prevout', lambda t, k: put(t.vin[0], 1, 7), ALWAYS),
    ('own_amount', lambda t, k: put(t.spent[0], 0, 100001), ALWAYS),
    ('own_spk', lambda t, k: put(t.spent[0], 1, bytes([0x51, 0x20]) + sha(b's0x')), ALWAYS),
    ('own_sequence', lambda t, k: put(t.vin[0], 2, 0xffffffff), ALWAYS),
    ('other_prevout', lambda t, k: put(t.vin[1], 1, 9), NOT_ACP),
    ('other_amount', lambda t, k: put(t.spent[1], 0, 50001), NOT_ACP),
    ('other_spk', lambda t, k: put(t.spent[1], 1, bytes([0x51, 0x20]) + sha(b's1x')), NOT_ACP),
    ('other_sequence', lambda t, k: put(t.vin[1], 2, 0), NOT_ACP),
    ('own_output', lambda t, k: put(t.vout[0], 0, 60001), lambda acp, out: out in (0, 1, 3)),
    ('other_output', lambda t, k: put(t.vout[1], 0, 30001), lambda acp, out: out in (0, 1)),
    ('add_output', lambda t, k: t.vout.append([1000, bytes([0x6a])]), lambda acp, out: out in (0, 1)),
    ('swap_inputs', swap_inputs, lambda acp, out: (not acp) or out == 3),
    ('tapleaf', lambda t, k: put(k, 'leaf', sha(b'leaf2')), ALWAYS),
    ('codesep', lambda t, k: put(k, 'codesep', 3), ALWAYS),
    ('alg_id', lambda t, k: put(k, 'alg', 2), ALWAYS),
    ('pk_commit', lambda t, k: put(k, 'pkc', sha(b'pk2')), ALWAYS),
    ('annex_toggle', lambda t, k: put(k, 'annex', None if k['annex'] is not None else bytes([0x50])), ALWAYS),
    ('ext_flag_bip342', lambda t, k: put(k, 'ext', 1), ALWAYS),
]
ANNEX_ONLY = [('annex_content', lambda t, k: put(k, 'annex', bytes([0x50]) + b'ay'), ALWAYS)]


def sensitivity():
    grid, uncommitted, checks = {}, {}, 0
    for ht in HASH_TYPES:
        for ax in (0, 1):
            acp, out = ht & 0x80, ht & 3
            tx0, kw0 = Tx(), base_kw(ht, ax)
            d0 = digest(tx0, kw0)
            cell = '0x%02x/annex=%d' % (ht, ax)
            grid[cell] = d0.hex()
            free = []
            for name, fn, pred in MUTATIONS + (ANNEX_ONLY if ax else []):
                tx, kw = copy.deepcopy(tx0), dict(kw0)
                fn(tx, kw)
                changed = digest(tx, kw) != d0
                expect = bool(pred(acp, out))
                assert changed == expect, (cell, name, changed, expect)
                checks += 1
                if not changed:
                    free.append(name)
            uncommitted[cell] = free
    assert len(set(grid.values())) == 14
    tx, kw = Tx(), base_kw(0x03, 0)
    tx.vout = tx.vout[:1]
    kw['idx'] = 1
    try:
        digest(tx, kw)
        raise AssertionError('single_no_output accepted')
    except ValueError as e:
        assert str(e) == 'single_no_output'
    bad = 0
    for ht in (0x04, 0x80, 0x84, 0xff):
        try:
            digest(Tx(), base_kw(ht, 0))
            raise AssertionError('bad hash_type accepted 0x%02x' % ht)
        except ValueError as e:
            assert str(e) == 'bad_hash_type'
            bad += 1
    return {'cells': 14, 'checks': checks, 'distinct_cell_digests': len(set(grid.values())),
            'uncommitted_mutations_by_cell': uncommitted, 'bad_hash_types_rejected': bad,
            'grid_digests': grid}


def main():
    src = sha(open(__file__, 'rb').read()).hex()
    z = z3_domain()
    s = sensitivity()
    report = {
        'z3_version': z3.get_version_string(),
        'domain_separation': z,
        'sensitivity': s,
        'corpus_requirement': {
            'cells_annex_allowed': 14,
            'cells_annex_forbidden': 7,
            'turn_282_valid_vectors': 4,
            'rule': 'a verifier wrong in exactly one cell passes every vector outside it; need >=1 expected-digest vector per allowed cell',
        },
        'source_sha256': src,
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS R6.10 domain: %d layouts, %d pairs (%d by length, %d z3 unsat), alg pairs unsat=%d, controls sat; sensitivity %d checks over 14 cells' % (
        z['layouts'], z['pairs'], z['distinct_by_length'], z['z3_unsat_equal_length'], z['alg_id_pairs_unsat'], s['checks']))
    return 0


if __name__ == '__main__':
    sys.exit(main())
