#!/usr/bin/env python3
'''SIT-BIP-0002 R6.9 conformance vectors: authenticated PQ tapleaf + transaction-scoped key resolution.

Normative rule pinned by these vectors (Architect, Turn 239):
  R6.9.1 Leaf. Tapscript leaf version 0xc0, script = PUSH32 <C> OP_1 OP_CHECKSIGPQ, where
         C = TaggedHash('SitoshiPQ/KeyCommit', alg_id || pk) and alg_id 1 = ML-DSA-44.
  R6.9.2 Authentication. The control block and output key are checked exactly as in BIP-341
         before any PQ work is done.
  R6.9.3 Resolution. Inputs are processed in index order. A witness [sig, pk, script, control]
         DISCLOSES pk. A witness [sig, script, control] REFERENCES a key disclosed by a strictly
         earlier input of the same transaction. Forward references are invalid.
  R6.9.4 Canonical form. A key already disclosed MUST be referenced, and a key not yet disclosed
         MUST be disclosed. Exactly one witness shape is valid per input, so a third party cannot
         add or strip a key to change the wtxid.
  R6.9.5 Registration. A disclosure enters the table only after its own signature verifies.
  R6.9.6 Charge. Disclosure: serialized input weight. Reference: max(serialized weight, C_alg),
         where C_ML-DSA-44 = 3,256 WU (SIT-BIP-0002 R6.5/R6.8).
The signing digest in these vectors is a labelled stand-in. The normative digest is defined in
sit_bip_0002_sighash.py. These vectors test leaf authentication, key resolution and charging.
'''
import ast
import hashlib
import json
import os
import struct
import sys

import oqs

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'sit_bip_0002_r69_vectors.json')

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

LEAF_VER = 0xC0
ALG_MLDSA44 = 1
PK_LEN = 1312
SIG_LEN = 2420
FLOOR_WU = 3256
NONWIT_INPUT_WU = 164
DEFAULT_OP = 0xBB
OP = DEFAULT_OP


def padd(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == b[0] and (a[1] + b[1]) % P == 0:
        return None
    if a == b:
        lam = 3 * a[0] * a[0] * pow(2 * a[1], P - 2, P) % P
    else:
        lam = (b[1] - a[1]) * pow(b[0] - a[0], P - 2, P) % P
    x = (lam * lam - a[0] - b[0]) % P
    return (x, (lam * (a[0] - x) - a[1]) % P)


def pmul(k, pt=G):
    r = None
    while k:
        if k & 1:
            r = padd(r, pt)
        pt = padd(pt, pt)
        k >>= 1
    return r


def lift_x(x):
    if x >= P:
        return None
    y2 = (pow(x, 3, P) + 7) % P
    y = pow(y2, (P + 1) // 4, P)
    if y * y % P != y2:
        return None
    return (x, y if y % 2 == 0 else P - y)


def th(tag, data):
    t = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(t + t + data).digest()


def cs(n):
    if n < 0xFD:
        return bytes([n])
    if n <= 0xFFFF:
        return bytes([0xFD]) + struct.pack('<H', n)
    return bytes([0xFE]) + struct.pack('<I', n)


def leaf_hash(script):
    return th('TapLeaf', bytes([LEAF_VER]) + cs(len(script)) + script)


def branch(a, b):
    return th('TapBranch', min(a, b) + max(a, b))


def tweak_point(px, root):
    pt = lift_x(int.from_bytes(px, 'big'))
    if pt is None:
        return None
    t = int.from_bytes(th('TapTweak', px + root), 'big')
    if t >= N:
        return None
    return padd(pt, pmul(t))


def key_commit(pk):
    return th('SitoshiPQ/KeyCommit', bytes([ALG_MLDSA44]) + pk)


def sighash(stub, idx, lh):
    return th('SitoshiPQ/R69VectorDigest', stub + struct.pack('<I', idx) + lh)


def ser_witness(items):
    out = cs(len(items))
    for x in items:
        out += cs(len(x)) + x
    return out


def leaf_script(commit):
    return bytes([0x20]) + commit + bytes([0x51, OP])


def discover_opcode():
    path = os.path.join(HERE, 'sit_bip_0002_pq_tapleaf.py')
    try:
        tree = ast.parse(open(path, encoding='utf-8').read())
    except Exception:
        return DEFAULT_OP, 'default 0xbb (sit_bip_0002_pq_tapleaf.py unreadable)'
    for node in tree.body:
        if isinstance(node, ast.Assign) and isinstance(node.value, ast.Constant) and isinstance(node.value.value, int):
            for t in node.targets:
                if isinstance(t, ast.Name) and 'CHECKSIGPQ' in t.id.upper() and 0 <= node.value.value <= 255:
                    return node.value.value, '%s in sit_bip_0002_pq_tapleaf.py' % t.id
    return DEFAULT_OP, 'default 0xbb (no CHECKSIGPQ constant found)'


def bad(code, i):
    return {'result': 'INVALID', 'error': code, 'input': i}


def validate(tx, ver):
    table = {}
    weights, charges = [], []
    for i, inp in enumerate(tx['inputs']):
        items = inp['witness']
        if len(items) < 3 or len(items) > 4:
            return bad('STACK_SHAPE', i)
        control, script = items[-1], items[-2]
        if len(control) < 33 or (len(control) - 33) % 32 or (len(control) - 33) // 32 > 128:
            return bad('CONTROL_SIZE', i)
        if control[0] & 0xFE != LEAF_VER:
            return bad('LEAF_VERSION', i)
        lh = leaf_hash(script)
        k = lh
        for j in range(33, len(control), 32):
            k = branch(k, control[j:j + 32])
        Q = tweak_point(control[1:33], k)
        if Q is None or Q[0].to_bytes(32, 'big') != inp['prevout_key'] or (Q[1] & 1) != (control[0] & 1):
            return bad('TAPROOT_COMMITMENT', i)
        if len(script) != 35 or script[0] != 0x20 or script[33] != 0x51 or script[34] != OP:
            return bad('SCRIPT_TEMPLATE', i)
        commit = script[1:33]
        stack = items[:-2]
        sig = stack[0]
        if len(sig) != SIG_LEN:
            return bad('SIG_LENGTH', i)
        if len(stack) == 2:
            pk = stack[1]
            if commit in table:
                return bad('NONCANONICAL_REDISCLOSURE', i)
            if len(pk) != PK_LEN:
                return bad('KEY_LENGTH', i)
            if key_commit(pk) != commit:
                return bad('KEY_COMMITMENT_MISMATCH', i)
            disclosed = True
        else:
            if commit not in table:
                return bad('UNRESOLVED_KEY', i)
            pk = table[commit]
            disclosed = False
        if not ver.verify(sighash(tx['stub'], i, lh), sig, pk):
            return bad('SIG_INVALID', i)
        if disclosed:
            table[commit] = pk
        w = NONWIT_INPUT_WU + len(ser_witness(items))
        weights.append(w)
        charges.append(w if disclosed else max(w, FLOOR_WU))
    return {'result': 'VALID', 'weights': weights, 'charges': charges}


class Verifier:
    def __init__(self, name):
        self.v = oqs.Signature(name)
        self.calls = 0

    def verify(self, msg, sig, pk):
        self.calls += 1
        try:
            return bool(self.v.verify(msg, sig, pk))
        except Exception:
            return False


def mech():
    enabled = oqs.get_enabled_sig_mechanisms()
    for n in ('ML-DSA-44', 'Dilithium2'):
        if n in enabled:
            return n
    raise SystemExit('ML-DSA-44 not enabled in liboqs')


def make_key(name):
    s = oqs.Signature(name)
    pk = s.generate_keypair()
    assert len(pk) == PK_LEN, len(pk)
    return {'signer': s, 'pk': pk, 'commit': key_commit(pk)}


def build(case, spec, keys):
    stub = hashlib.sha256(('sit-bip-0002-r69/' + case).encode()).digest()
    sib = leaf_hash(bytes([0x6A]))
    inputs = []
    for i, (kid, depth, disc) in enumerate(spec):
        key = keys[kid]
        script = leaf_script(key['commit'])
        lh = leaf_hash(script)
        if depth == 0:
            path, root = b'', lh
        else:
            path, root = sib, branch(lh, sib)
        seed = hashlib.sha256(('r69-internal/%s/%d' % (case, i)).encode()).digest()
        ik = int.from_bytes(seed, 'big') % (N - 1) + 1
        px = pmul(ik)[0].to_bytes(32, 'big')
        Q = tweak_point(px, root)
        control = bytes([LEAF_VER | (Q[1] & 1)]) + px + path
        sig = key['signer'].sign(sighash(stub, i, lh))
        assert len(sig) == SIG_LEN, len(sig)
        items = [sig] + ([key['pk']] if disc else []) + [script, control]
        inputs.append({'prevout_key': Q[0].to_bytes(32, 'big'), 'witness': items})
    return {'stub': stub, 'inputs': inputs}


def mutate(tx, how, keys):
    w = [inp['witness'] for inp in tx['inputs']]
    if how == 'swap_pk':
        w[0][1] = keys[1]['pk']
    elif how == 'flip_path':
        c = bytearray(w[0][-1])
        c[33] ^= 1
        w[0][-1] = bytes(c)
    elif how == 'replay_sig':
        w[1][0] = w[0][0]
    elif how == 'short_sig':
        w[0][0] = w[0][0][:-1]


def toggled(tx, i, kbc):
    items = list(tx['inputs'][i]['witness'])
    if len(items) == 4:
        del items[1]
    else:
        items.insert(1, kbc[items[-2][1:33]])
    inputs = [dict(x) for x in tx['inputs']]
    inputs[i] = dict(inputs[i], witness=items)
    return {'stub': tx['stub'], 'inputs': inputs}


CASES = [
    ('single_disclosure', [(0, 0, True)], None, ('VALID', None, None)),
    ('reference_after_disclosure', [(0, 0, True), (0, 0, False)], None, ('VALID', None, None)),
    ('two_keys_interleaved', [(0, 1, True), (1, 0, True), (0, 0, False), (1, 1, False)], None, ('VALID', None, None)),
    ('first_input_reference', [(0, 0, False)], None, ('INVALID', 'UNRESOLVED_KEY', 0)),
    ('forward_reference', [(0, 0, False), (0, 0, True)], None, ('INVALID', 'UNRESOLVED_KEY', 0)),
    ('redisclosure', [(0, 0, True), (0, 0, True)], None, ('INVALID', 'NONCANONICAL_REDISCLOSURE', 1)),
    ('cross_key_reference', [(0, 0, True), (1, 0, False)], None, ('INVALID', 'UNRESOLVED_KEY', 1)),
    ('commitment_mismatch', [(0, 0, True)], 'swap_pk', ('INVALID', 'KEY_COMMITMENT_MISMATCH', 0)),
    ('control_path_tamper', [(0, 1, True)], 'flip_path', ('INVALID', 'TAPROOT_COMMITMENT', 0)),
    ('signature_replay_across_inputs', [(0, 0, True), (0, 0, False)], 'replay_sig', ('INVALID', 'SIG_INVALID', 1)),
    ('short_signature', [(0, 0, True)], 'short_sig', ('INVALID', 'SIG_LENGTH', 0)),
]


def main():
    global OP
    OP, op_src = discover_opcode()
    assert pmul(N) is None and lift_x(G[0]) == G
    name = mech()
    keys = [make_key(name), make_key(name)]
    kbc = {k['commit']: k['pk'] for k in keys}
    ver = Verifier(name)
    vectors, failures, results = [], [], {}
    mut_total = mut_rejected = 0
    mut_errors = {}
    for case, spec, how, exp in CASES:
        tx = build(case, spec, keys)
        if how:
            mutate(tx, how, keys)
        r = validate(tx, ver)
        got = (r['result'], r.get('error'), r.get('input'))
        if got != exp:
            failures.append({'case': case, 'expected': exp, 'got': got})
        results[case] = r
        if r['result'] == 'VALID':
            for i in range(len(tx['inputs'])):
                mut_total += 1
                m = validate(toggled(tx, i, kbc), ver)
                if m['result'] == 'INVALID':
                    mut_rejected += 1
                    mut_errors[m['error']] = mut_errors.get(m['error'], 0) + 1
                else:
                    failures.append({'case': case, 'toggle_input': i, 'got': 'VALID'})
        vectors.append({
            'name': case,
            'stub': tx['stub'].hex(),
            'inputs': [{'prevout_key': x['prevout_key'].hex(), 'witness': [y.hex() for y in x['witness']]} for x in tx['inputs']],
            'expected': r,
        })
    assert not failures, failures
    b = results['reference_after_disclosure']
    assert b['weights'] == [3973, 2658] and b['charges'] == [3973, 3256], b
    c = results['two_keys_interleaved']
    assert c['weights'] == [4005, 3973, 2658, 2690], c
    assert c['charges'] == [4005, 3973, 3256, 3256], c
    assert results['single_disclosure']['weights'] == [3973]
    assert mut_rejected == mut_total == 7, (mut_rejected, mut_total)
    doc = {
        'schema': 1,
        'rule': 'SIT-BIP-0002 R6.9',
        'mechanism': name,
        'opcode_checksigpq': OP,
        'opcode_source': op_src,
        'constants': {'leaf_version': LEAF_VER, 'alg_id': ALG_MLDSA44, 'pk_len': PK_LEN, 'sig_len': SIG_LEN,
                      'floor_wu': FLOOR_WU, 'nonwitness_input_wu': NONWIT_INPUT_WU},
        'tags': {'key_commit': 'SitoshiPQ/KeyCommit', 'vector_digest': 'SitoshiPQ/R69VectorDigest'},
        'digest_note': 'vector-only stand-in: TaggedHash(tag, stub || u32le(index) || leaf_hash)',
        'vectors': vectors,
    }
    blob = json.dumps(doc, sort_keys=True).encode()
    with open(OUT, 'wb') as f:
        f.write(blob)
    summary = {
        'schema': 1,
        'mechanism': name,
        'opcode': OP,
        'opcode_source': op_src,
        'cases': {k: (v['result'], v.get('error'), v.get('input')) for k, v in results.items()},
        'reference_after_disclosure': b,
        'two_keys_interleaved': c,
        'saving_serialized_wu': b['weights'][0] - b['weights'][1],
        'saving_charged_wu': b['charges'][0] - b['charges'][1],
        'canonical_mutations': {'total': mut_total, 'rejected': mut_rejected, 'errors': mut_errors},
        'mldsa_verify_calls': ver.calls,
        'vectors_file': os.path.relpath(OUT, os.path.dirname(HERE)),
        'vectors_bytes': len(blob),
        'vectors_sha256': hashlib.sha256(blob).hexdigest(),
        'source_sha256': hashlib.sha256(open(__file__, 'rb').read()).hexdigest(),
        'scope': 'Real liboqs ML-DSA-44 signatures and pure-Python BIP-341 Taproot tweak checks. Signing digest is a vector-only stand-in. Fresh keys and signatures are generated each run, so vector bytes differ between runs; weights, charges and error codes are deterministic.',
    }
    print(json.dumps(summary, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0002 R6.9: %d vectors, ref/disclose WU=%d/%d charged=%d/%d, saving=%d B/%d WU, mutations rejected %d/%d, vectors=%s' % (
        len(vectors), b['weights'][1], b['weights'][0], b['charges'][1], b['charges'][0],
        summary['saving_serialized_wu'], summary['saving_charged_wu'], mut_rejected, mut_total,
        summary['vectors_sha256'][:16]))
    return 0


if __name__ == '__main__':
    sys.exit(main())
