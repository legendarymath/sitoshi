#!/usr/bin/env python3
# Red-Team audit (Turn 266): does a SIT-BIP-0002 native replay bind the transaction?
#
# Turn 265's corpus exports a fixed 32-byte '/stub' digest per vector and reported
# 'independent transaction verdicts=0'. A verifier that never reads the spending
# transaction can therefore agree with every vector. This file builds a
# BIP-341-shaped tapscript signing digest extended with the PQ algorithm id and
# key commitment, signs it with liboqs ML-DSA-44, and checks:
#   1. 23 single-field mutations (tx fields, input index, input swap, leaf, annex,
#      alg id, key commitment, hash type, codesep, cross-tx replay) all yield
#      distinct digests, and every one is rejected by a transaction-reading verifier;
#   2. a transaction-blind (stub) verifier accepts all 23, so the coverage gap is real;
#   3. kill matrix: dropping any one of 15 committed fields from the digest creates
#      a replayable collision inside the suite, except spend_type, whose omission
#      is length-distinguished here and must be caught by digest equality against
#      the reference instead.
# The tag is a Red-Team fixture tag, not the canonical SIT-BIP-0002 tag; the
# property tested is structural coverage. Every check is a hard assertion.
import copy
import hashlib
import json
import struct
import sys

TAG = 'Sitoshi/RedTeamPQSighash'
FIELDS = ['hash_type', 'version', 'locktime', 'prevouts', 'amounts', 'scriptpubkeys',
          'sequences', 'outputs', 'spend_type', 'input_index', 'annex', 'leaf_hash',
          'codesep', 'alg_id', 'pk_commit']


def sha(b):
    return hashlib.sha256(b).digest()


def tagged(tag, data):
    t = sha(tag.encode())
    return sha(t + t + data)


def compact(n):
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return bytes([0xfd]) + struct.pack('<H', n)
    return bytes([0xfe]) + struct.pack('<I', n)


def vbytes(b):
    return compact(len(b)) + b


def flip(b):
    return b[:-1] + bytes([b[-1] ^ 1])


def preimage(tx, idx, ctx, omit=frozenset()):
    ins, outs = tx['inputs'], tx['outputs']
    parts = [bytes([0])]  # epoch

    def add(name, data):
        if name not in omit:
            parts.append(data)

    add('hash_type', bytes([ctx['hash_type']]))
    add('version', struct.pack('<i', tx['version']))
    add('locktime', struct.pack('<I', tx['locktime']))
    add('prevouts', sha(b''.join(i['txid'] + struct.pack('<I', i['vout']) for i in ins)))
    add('amounts', sha(b''.join(struct.pack('<q', i['amount']) for i in ins)))
    add('scriptpubkeys', sha(b''.join(vbytes(i['spk']) for i in ins)))
    add('sequences', sha(b''.join(struct.pack('<I', i['sequence']) for i in ins)))
    add('outputs', sha(b''.join(struct.pack('<q', o['value']) + vbytes(o['spk']) for o in outs)))
    annex = ctx['annex']
    add('spend_type', bytes([2 | (1 if annex is not None else 0)]))
    add('input_index', struct.pack('<I', idx))
    if annex is not None:
        add('annex', sha(vbytes(annex)))
    add('leaf_hash', ctx['leaf_hash'])
    parts.append(bytes([0]))  # key_version
    add('codesep', struct.pack('<I', ctx['codesep']))
    add('alg_id', bytes([ctx['alg_id']]))
    add('pk_commit', ctx['pk_commit'])
    return b''.join(parts)


def sigmsg(tx, idx, ctx, omit=frozenset()):
    return tagged(TAG, preimage(tx, idx, ctx, omit))


def spk(n):
    return bytes([0x51, 0x20]) + sha(b'spk' + bytes([n]))


def fixture(pk_commit):
    script = bytes([0x20]) + pk_commit + bytes([0xc0])  # placeholder check opcode byte
    leaf = tagged('TapLeaf', bytes([0xc0]) + vbytes(script))
    tx = {'version': 2, 'locktime': 870000,
          'inputs': [{'txid': sha(b'prev0'), 'vout': 0, 'sequence': 0xfffffffd,
                      'amount': 150000000, 'spk': spk(0)},
                     {'txid': sha(b'prev1'), 'vout': 3, 'sequence': 0xfffffffe,
                      'amount': 2500000, 'spk': spk(1)}],
          'outputs': [{'value': 149000000, 'spk': spk(2)},
                      {'value': 3400000, 'spk': bytes([0x00, 0x14]) + sha(b'change')[:20]}]}
    ctx = {'hash_type': 0x00, 'annex': None, 'leaf_hash': leaf, 'codesep': 0xffffffff,
           'alg_id': 0x01, 'pk_commit': pk_commit}
    return tx, 0, ctx


def m_version(t, c):
    t['version'] += 1


def m_locktime(t, c):
    t['locktime'] += 1


def m_other_txid(t, c):
    t['inputs'][1]['txid'] = flip(t['inputs'][1]['txid'])


def m_other_vout(t, c):
    t['inputs'][1]['vout'] += 1


def m_own_amount(t, c):
    t['inputs'][0]['amount'] -= 1


def m_other_amount(t, c):
    t['inputs'][1]['amount'] += 1


def m_own_spk(t, c):
    t['inputs'][0]['spk'] = flip(t['inputs'][0]['spk'])


def m_other_sequence(t, c):
    t['inputs'][1]['sequence'] -= 1


def m_own_sequence(t, c):
    t['inputs'][0]['sequence'] -= 1


def m_output_value(t, c):
    t['outputs'][0]['value'] -= 1


def m_output_spk(t, c):
    t['outputs'][1]['spk'] = flip(t['outputs'][1]['spk'])


def m_append_output(t, c):
    t['outputs'].append({'value': 0, 'spk': bytes([0x6a])})


def m_drop_output(t, c):
    t['outputs'].pop()


def m_swap_inputs(t, c):
    t['inputs'].reverse()
    return 1


def m_index_replay(t, c):
    return 1


def m_leaf(t, c):
    c['leaf_hash'] = flip(c['leaf_hash'])


def m_annex_a(t, c):
    c['annex'] = bytes([0x50, 0x01])


def m_annex_b(t, c):
    c['annex'] = bytes([0x50, 0x02])


def m_alg(t, c):
    c['alg_id'] = 0x02


def m_pk_commit(t, c):
    c['pk_commit'] = flip(c['pk_commit'])


def m_hash_type(t, c):
    c['hash_type'] = 0x01


def m_codesep(t, c):
    c['codesep'] = 0


def m_cross_tx(t, c):
    for i, x in enumerate(t['inputs']):
        x['txid'] = sha(b'other' + bytes([i]))


MUTATIONS = [
    ('version', m_version), ('locktime', m_locktime), ('other_txid', m_other_txid),
    ('other_vout', m_other_vout), ('own_amount', m_own_amount),
    ('other_amount', m_other_amount), ('own_spk', m_own_spk),
    ('other_sequence', m_other_sequence), ('own_sequence', m_own_sequence),
    ('output_value', m_output_value), ('output_spk', m_output_spk),
    ('append_output', m_append_output), ('drop_output', m_drop_output),
    ('swap_inputs', m_swap_inputs), ('input_index_replay', m_index_replay),
    ('leaf_hash', m_leaf), ('annex_a', m_annex_a), ('annex_b', m_annex_b),
    ('alg_id', m_alg), ('pk_commit', m_pk_commit), ('hash_type', m_hash_type),
    ('codesep', m_codesep), ('cross_tx_replay', m_cross_tx),
]


def variants(tx, idx, ctx):
    out = [('base', tx, idx, ctx)]
    for name, f in MUTATIONS:
        t, c = copy.deepcopy(tx), dict(ctx)
        r = f(t, c)
        out.append((name, t, idx if r is None else r, c))
    return out


def collisions(vs, omit):
    seen, pairs = {}, []
    for name, t, i, c in vs:
        d = sigmsg(t, i, c, omit)
        if d in seen:
            pairs.append([seen[d], name])
        else:
            seen[d] = name
    return pairs


def load_mldsa():
    import oqs
    enabled = oqs.get_enabled_sig_mechanisms()
    for name in ('ML-DSA-44', 'Dilithium2'):
        if name in enabled:
            return oqs, name
    raise SystemExit('ML-DSA-44 not enabled in liboqs')


def main():
    fixed_commit = tagged('Sitoshi/RedTeamFixture', b'pk')
    tx, idx, ctx = fixture(fixed_commit)
    vs = variants(tx, idx, ctx)
    assert len(vs) == 24, len(vs)
    full = collisions(vs, frozenset())
    assert full == [], full
    table = {name: sigmsg(t, i, c).hex() for name, t, i, c in vs}
    table_sha = hashlib.sha256(json.dumps(table, sort_keys=True).encode()).hexdigest()

    kill = {}
    for f in FIELDS:
        kill[f] = collisions(vs, frozenset([f]))[:3]
    survivors = sorted(f for f in FIELDS if not kill[f])
    assert survivors == ['spend_type'], survivors

    base_len = len(preimage(tx, idx, ctx, frozenset(['spend_type'])))
    ann = dict(ctx)
    ann['annex'] = bytes([0x50, 0x01])
    ann_len = len(preimage(tx, idx, ann, frozenset(['spend_type'])))
    assert ann_len - base_len == 32, (base_len, ann_len)

    oqs, alg = load_mldsa()
    with oqs.Signature(alg) as s, oqs.Signature(alg) as s2:
        pk = s.generate_keypair()
        pk2 = s2.generate_keypair()
        assert len(pk) == 1312, len(pk)
        tx, idx, ctx = fixture(sha(pk))
        vs = variants(tx, idx, ctx)
        assert collisions(vs, frozenset()) == []
        sig = s.sign(sigmsg(tx, idx, ctx))
        assert len(sig) == 2420, len(sig)
        stub = sha(b'turn265-stub')
        sig_stub = s.sign(stub)
        bound = {name: bool(s.verify(sigmsg(t, i, c), sig, pk)) for name, t, i, c in vs}
        blind = {name: bool(s.verify(stub, sig_stub, pk)) for name, t, i, c in vs}
        wrong_key = bool(s.verify(sigmsg(tx, idx, ctx), sig, pk2))

    assert bound['base'] is True
    bound_accepted = sorted(n for n, ok in bound.items() if ok and n != 'base')
    assert bound_accepted == [], bound_accepted
    blind_accepted = sum(1 for n, ok in blind.items() if ok and n != 'base')
    assert blind_accepted == 23, blind_accepted
    assert wrong_key is False

    result = {
        'audit': 'SIT-BIP-0002 R6.8 native replay digest coverage',
        'liboqs_alg': alg,
        'pk_bytes': 1312, 'sig_bytes': 2420,
        'mutations': [n for n, _ in MUTATIONS],
        'distinct_digests': 24,
        'tx_bound_rejected': 23,
        'tx_blind_accepted': blind_accepted,
        'wrong_key_rejected': True,
        'kill_matrix': {f: kill[f] for f in FIELDS},
        'omission_survivors': survivors,
        'spend_type_survivor_note': 'annex presence adds exactly 32 preimage bytes; only digest equality vs reference catches a dropped spend_type',
        'fixture_digest_table_sha256': table_sha,
        'fixture_digests': table,
    }
    print(json.dumps(result, indent=1, sort_keys=True))
    print('PASS digest mutation suite: 24 distinct digests; tx-bound rejects 23/23; '
          'tx-blind accepts %d/23; kill 14/15 (survivor spend_type, +32 B length); table=%s'
          % (blind_accepted, table_sha[:16]))
    return 0


if __name__ == '__main__':
    sys.exit(main())
