#!/usr/bin/env python3
'''
SIT-BIP-0002 section 5: normative signature message for 0xc2 PQ tapleaves.

Status: Sitoshi draft (02 Architect, specs/drafts). Replaces the fixed stand-in
digest used by sit_bip_0002_pq_tapleaf.py.

R5.1 Digest. Every signature check executed inside a leaf of version 0xc2
(BIP-340 OP_CHECKSIG / OP_CHECKSIGVERIFY / OP_CHECKSIGADD and
OP_CHECKPQSIGVERIFY) verifies against

    d = TaggedHash('SitPQ/Sighash', 0x00 || SigMsg(0x00, ext_flag=2) || ext_c2)

where SigMsg is the BIP-341 common signature message and

    ext_c2 = tapleaf_hash || key_version (0x00) || codesep_pos (u32 LE)
             || alg_id (u8, 0x00 = BIP-340) || SHA256(pk)

    tapleaf_hash = TaggedHash('TapLeaf', 0xc2 || compact_size(len(script)) || script)

R5.2 Fixed scope. hash_type is always SIGHASH_DEFAULT. The digest therefore
commits to every input outpoint, amount, scriptPubKey and nSequence, every
output, nVersion, nLockTime, the input index, the annex if present, and the
leaf. A BIP-340 signature in a 0xc2 leaf MUST be exactly 64 B and a PQ
signature exactly its registered length. A trailing hash_type byte fails the
script. An empty BIP-340 signature keeps its BIP-342 meaning: the check
returns false.

R5.3 Rationale. Once a CRQC exists, the BIP-340 half of a hybrid leaf can be
forged, so the coin is protected only by what the PQ signature covers. If the
PQ signature could carry its own weaker hash_type, a holder whose PQ signer
chose NONE|ANYONECANPAY would lose the coin to anyone able to forge the
Schnorr half. Fixing both halves to DEFAULT makes them authorize the same
transaction byte for byte. ANYONECANPAY, SINGLE and NONE are deferred to a
later leaf version in which the script, not the witness, names the scope.

R5.4 Domain separation. The tag 'SitPQ/Sighash', ext_flag 2 and the 0xc2
leaf hash keep 0xc2 signatures from verifying in BIP-341 key-path or 0xc0
tapscript contexts, and the reverse.

Registry used by these vectors (alg_id: liboqs name, pk B, sig B):
0x01 ML-DSA-44 1312/2420; 0x02 Falcon-padded-512 897/666;
0x03 SLH-DSA-SHA2-128s 32/7856.

Scope: transaction fields are serialized as BIP-341 specifies. The spent P2TR
output keys are synthetic: no taproot tweak or control block is checked. The
0xc2 leaf is evaluated by a fixed hybrid template, not a general interpreter.
The OP_CHECKPQSIGVERIFY byte (0xbb) only affects the leaf hash. BIP-340 is
pure Python, checked against BIP-340 test vector 0.
'''
import copy
import hashlib
import json
import struct
import sys

import oqs


def sha256(b):
    return hashlib.sha256(b).digest()


def tagged_hash(tag, msg):
    t = sha256(tag.encode())
    return sha256(t + t + msg)


# ---------------- BIP-340 (pure Python reference) ----------------
P = 2 ** 256 - 2 ** 32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


def point_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    if p1[0] == p2[0] and p1[1] != p2[1]:
        return None
    if p1 == p2:
        lam = 3 * p1[0] * p1[0] * pow(2 * p1[1], P - 2, P) % P
    else:
        lam = (p2[1] - p1[1]) * pow(p2[0] - p1[0], P - 2, P) % P
    x3 = (lam * lam - p1[0] - p2[0]) % P
    return (x3, (lam * (p1[0] - x3) - p1[1]) % P)


def point_mul(p, n):
    r = None
    for i in range(256):
        if (n >> i) & 1:
            r = point_add(r, p)
        p = point_add(p, p)
    return r


def lift_x(x):
    if x >= P:
        return None
    y_sq = (pow(x, 3, P) + 7) % P
    y = pow(y_sq, (P + 1) // 4, P)
    if pow(y, 2, P) != y_sq:
        return None
    return (x, y if y % 2 == 0 else P - y)


def b32(x):
    return x.to_bytes(32, 'big')


def i32(b):
    return int.from_bytes(b, 'big')


def pubkey_gen(sk):
    d = i32(sk)
    assert 1 <= d < N
    return b32(point_mul(G, d)[0])


def schnorr_sign(msg, sk, aux):
    d0 = i32(sk)
    pt = point_mul(G, d0)
    d = d0 if pt[1] % 2 == 0 else N - d0
    t = b32(d ^ i32(tagged_hash('BIP0340/aux', aux)))
    k0 = i32(tagged_hash('BIP0340/nonce', t + b32(pt[0]) + msg)) % N
    assert k0 != 0
    r = point_mul(G, k0)
    k = k0 if r[1] % 2 == 0 else N - k0
    e = i32(tagged_hash('BIP0340/challenge', b32(r[0]) + b32(pt[0]) + msg)) % N
    return b32(r[0]) + b32((k + e * d) % N)


def schnorr_verify(msg, pk, sig):
    if len(pk) != 32 or len(sig) != 64:
        return False
    pt = lift_x(i32(pk))
    r = i32(sig[:32])
    s = i32(sig[32:])
    if pt is None or r >= P or s >= N:
        return False
    e = i32(tagged_hash('BIP0340/challenge', sig[:32] + pk + msg)) % N
    rr = point_add(point_mul(G, s), point_mul(pt, N - e))
    if rr is None or rr[1] % 2 != 0 or rr[0] != r:
        return False
    return True


def bip340_kat():
    sk = (3).to_bytes(32, 'big')
    pk = pubkey_gen(sk)
    sig = schnorr_sign(bytes(32), sk, bytes(32))
    exp_pk = 'F9308A019258C31049344F85F89D5229B531C845836F99B08601F113BCE036F9'
    exp_sig = ('E907831F80848D1069A5371B402410364BDF1C5F8307B0084C55F1CE2DCA8215'
               '25F66A4A85EA8B71E482A74F382D2CE5EBEEE8FDB2172F477DF4900D310536C0')
    return (pk.hex().upper() == exp_pk and sig.hex().upper() == exp_sig
            and schnorr_verify(bytes(32), pk, sig))


# ---------------- BIP-341 serialization ----------------
def compact_size(n):
    if n < 253:
        return bytes([n])
    if n <= 0xffff:
        return bytes([0xfd]) + struct.pack('<H', n)
    return bytes([0xfe]) + struct.pack('<I', n)


def ser_spk(s):
    return compact_size(len(s)) + s


def ser_out(a, s):
    return struct.pack('<q', a) + ser_spk(s)


def tapleaf_hash(version, script):
    return tagged_hash('TapLeaf', bytes([version]) + compact_size(len(script)) + script)


def sigmsg(tx, spent, idx, hash_type, ext_flag, ext, annex=None):
    base = hash_type & 3
    acp = hash_type & 0x80
    m = bytes([hash_type]) + struct.pack('<i', tx['version']) + struct.pack('<I', tx['locktime'])
    if not acp:
        m += sha256(b''.join(txid + struct.pack('<I', n) for (txid, n, seq) in tx['vin']))
        m += sha256(b''.join(struct.pack('<q', a) for (a, s) in spent))
        m += sha256(b''.join(ser_spk(s) for (a, s) in spent))
        m += sha256(b''.join(struct.pack('<I', seq) for (txid, n, seq) in tx['vin']))
    if base not in (2, 3):
        m += sha256(b''.join(ser_out(a, s) for (a, s) in tx['vout']))
    m += bytes([ext_flag * 2 + (1 if annex is not None else 0)])
    if acp:
        txid, n, seq = tx['vin'][idx]
        a, s = spent[idx]
        m += txid + struct.pack('<I', n) + struct.pack('<q', a) + ser_spk(s) + struct.pack('<I', seq)
    else:
        m += struct.pack('<I', idx)
    if annex is not None:
        m += sha256(compact_size(len(annex)) + annex)
    if base == 3:
        a, s = tx['vout'][idx]
        m += sha256(ser_out(a, s))
    return m + ext


NO_CODESEP = 0xffffffff


def ext_c2(lh, codesep, alg_id, pk):
    return lh + bytes([0]) + struct.pack('<I', codesep) + bytes([alg_id]) + sha256(pk)


def sit_sighash(tx, spent, idx, ht, lh, codesep, alg_id, pk, annex=None):
    m = sigmsg(tx, spent, idx, ht, 2, ext_c2(lh, codesep, alg_id, pk), annex)
    return tagged_hash('SitPQ/Sighash', bytes([0]) + m)


def bip341_tapscript_sighash(tx, spent, idx, ht, lh, codesep, annex=None):
    ext = lh + bytes([0]) + struct.pack('<I', codesep)
    return tagged_hash('TapSighash', bytes([0]) + sigmsg(tx, spent, idx, ht, 1, ext, annex))


# ---------------- registry and hybrid leaf template ----------------
REG = {
    1: {'name': 'ML-DSA-44', 'oqs': 'ML-DSA-44', 'pk': 1312, 'sig': 2420},
    2: {'name': 'Falcon-padded-512', 'oqs': 'Falcon-padded-512', 'pk': 897, 'sig': 666},
    3: {'name': 'SLH-DSA-SHA2-128s', 'oqs': 'SLH_DSA_PURE_SHA2_128S', 'pk': 32, 'sig': 7856},
}
OP_CHECKSIGVERIFY = 0xad
OP_CHECKPQSIGVERIFY = 0xbb
OP_1 = 0x51

SK = sha256(b'sitoshi-sit-bip-0002-r5-schnorr')
AUX = bytes(32)
SPK_X = pubkey_gen(SK)
ATTACKER_SPK = bytes.fromhex('0014') + sha256(b'attacker')[:20]
ANNEX = bytes([0x50, 0x00])


def key_commit(alg, pk):
    return tagged_hash('SitPQ/KeyCommit', bytes([alg]) + pk)


def make_leaf(alg, schnorr_pk, pq_pk):
    commit = key_commit(alg, pq_pk)
    script = (bytes([0x20]) + schnorr_pk + bytes([OP_CHECKSIGVERIFY])
              + bytes([0x21, alg]) + commit + bytes([OP_CHECKPQSIGVERIFY, OP_1]))
    return {'alg': alg, 'schnorr_pk': schnorr_pk, 'pq_commit': commit, 'script': script}


def base_tx():
    return {
        'version': 2,
        'locktime': 0,
        'vin': [(sha256(b'sit-prev-0'), 0, 0xfffffffd), (sha256(b'sit-prev-1'), 1, 0xfffffffd)],
        'vout': [(150000000, bytes.fromhex('0014') + sha256(b'dest-a')[:20]),
                 (49990000, bytes.fromhex('5120') + sha256(b'change'))],
    }


def base_spent():
    spk = bytes.fromhex('5120') + sha256(b'synthetic-output-key')
    return [(100000000, spk), (100000000, spk)]


VERIFIERS = {}


def pq_verify(alg, msg, sig, pk):
    try:
        if alg not in VERIFIERS:
            VERIFIERS[alg] = oqs.Signature(REG[alg]['oqs'])
        return bool(VERIFIERS[alg].verify(msg, sig, pk))
    except Exception:
        return False


class PQ:
    def __init__(self, alg):
        self.alg = alg
        self.signer = oqs.Signature(REG[alg]['oqs'])
        self.pk = self.signer.generate_keypair()

    def sign(self, msg):
        return self.signer.sign(msg)


def reject(reason):
    return {'result': 'reject', 'reason': reason, 'schnorr_ok': None, 'pq_ok': None}


def evaluate(tx, spent, idx, leaf, wit, annex=None, codesep=NO_CODESEP,
             policy='r5', alg_override=None):
    s_sig, pq_pk, pq_sig = wit
    reg = REG[leaf['alg']]
    if policy == 'r5':
        if len(s_sig) != 64:
            return reject('R5.2: BIP-340 signature in 0xc2 must be exactly 64 B')
        if len(pq_sig) != reg['sig']:
            return reject('R5.2: PQ signature must be exactly %d B' % reg['sig'])
        s_ht, s_body, q_ht, q_body = 0, s_sig, 0, pq_sig
    else:
        s_ht = s_sig[64] if len(s_sig) == 65 else 0
        s_body = s_sig[:64]
        q_ht = pq_sig[-1] if len(pq_sig) == reg['sig'] + 1 else 0
        q_body = pq_sig[:reg['sig']]
    if key_commit(leaf['alg'], pq_pk) != leaf['pq_commit']:
        return reject('key commitment mismatch')
    lh = tapleaf_hash(0xc2, leaf['script'])
    d_s = sit_sighash(tx, spent, idx, s_ht, lh, codesep, 0, leaf['schnorr_pk'], annex)
    a = alg_override if alg_override is not None else leaf['alg']
    d_q = sit_sighash(tx, spent, idx, q_ht, lh, codesep, a, pq_pk, annex)
    s_ok = schnorr_verify(d_s, leaf['schnorr_pk'], s_body)
    q_ok = pq_verify(leaf['alg'], d_q, q_body, pq_pk)
    if s_ok and q_ok:
        reason = 'accepted'
    else:
        failed = [n for n, ok in (('schnorr', s_ok), ('pq', q_ok)) if not ok]
        reason = 'signature check failed: ' + ','.join(failed)
    return {'result': 'accept' if s_ok and q_ok else 'reject', 'reason': reason,
            'schnorr_ok': s_ok, 'pq_ok': q_ok}


def sign_hybrid(tx, spent, idx, leaf, pq, s_ht=0, q_ht=0, annex=None, codesep=NO_CODESEP):
    lh = tapleaf_hash(0xc2, leaf['script'])
    d_s = sit_sighash(tx, spent, idx, s_ht, lh, codesep, 0, leaf['schnorr_pk'], annex)
    d_q = sit_sighash(tx, spent, idx, q_ht, lh, codesep, leaf['alg'], pq.pk, annex)
    s_sig = schnorr_sign(d_s, SK, AUX) + (bytes([s_ht]) if s_ht else b'')
    q_sig = pq.sign(d_q) + (bytes([q_ht]) if q_ht else b'')
    return [s_sig, pq.pk, q_sig]


RESULTS = []


def record(alg_name, vec, expected, res, signers=None):
    ok = res['result'] == expected
    if signers is not None:
        ok = ok and (res['schnorr_ok'], res['pq_ok']) == signers
    RESULTS.append({'algorithm': alg_name, 'vector': vec, 'expected': expected,
                    'result': res['result'], 'reason': res['reason'],
                    'schnorr_ok': res['schnorr_ok'], 'pq_ok': res['pq_ok'],
                    'expected_signers': list(signers) if signers else None, 'match': ok})


def run_alg(alg):
    nm = REG[alg]['name']
    pq = PQ(alg)
    if len(pq.pk) != REG[alg]['pk']:
        raise SystemExit('%s public key is %d B, registry says %d' % (nm, len(pq.pk), REG[alg]['pk']))
    leaf = make_leaf(alg, SPK_X, pq.pk)
    tx0 = base_tx()
    sp = base_spent()
    w0 = sign_hybrid(tx0, sp, 0, leaf, pq)
    if len(w0[2]) != REG[alg]['sig']:
        raise SystemExit('%s signature is %d B, registry says %d' % (nm, len(w0[2]), REG[alg]['sig']))

    def mut(f):
        t = copy.deepcopy(tx0)
        f(t)
        return t

    def out0_amount(t):
        a, s = t['vout'][0]
        t['vout'][0] = (a + 1, s)

    def out0_spk(t):
        a, s = t['vout'][0]
        t['vout'][0] = (a, ATTACKER_SPK)

    def in1_seq(t):
        txid, n, seq = t['vin'][1]
        t['vin'][1] = (txid, n, 0xffffffff)

    def lock(t):
        t['locktime'] = 1

    both_fail = (False, False)
    record(nm, 'valid_hybrid_default', 'accept', evaluate(tx0, sp, 0, leaf, w0), (True, True))
    record(nm, 'output_amount_plus_1_sat', 'reject', evaluate(mut(out0_amount), sp, 0, leaf, w0), both_fail)
    record(nm, 'output_script_redirected', 'reject', evaluate(mut(out0_spk), sp, 0, leaf, w0), both_fail)
    record(nm, 'outputs_reordered', 'reject', evaluate(mut(lambda t: t['vout'].reverse()), sp, 0, leaf, w0), both_fail)
    sp_amt = list(sp)
    sp_amt[0] = (sp[0][0] - 1, sp[0][1])
    record(nm, 'spent_amount_understated', 'reject', evaluate(tx0, sp_amt, 0, leaf, w0), both_fail)
    sp_spk = list(sp)
    sp_spk[1] = (sp[1][0], bytes.fromhex('5120') + bytes(32))
    record(nm, 'other_input_spk_changed', 'reject', evaluate(tx0, sp_spk, 0, leaf, w0), both_fail)
    record(nm, 'other_input_sequence_changed', 'reject', evaluate(mut(in1_seq), sp, 0, leaf, w0), both_fail)
    record(nm, 'locktime_changed', 'reject', evaluate(mut(lock), sp, 0, leaf, w0), both_fail)
    record(nm, 'signature_moved_to_input_1', 'reject', evaluate(tx0, sp, 1, leaf, w0), both_fail)
    record(nm, 'annex_added', 'reject', evaluate(tx0, sp, 0, leaf, w0, annex=ANNEX), both_fail)
    leaf2 = dict(leaf)
    leaf2['script'] = leaf['script'] + bytes([0x61])
    record(nm, 'same_keys_other_leaf', 'reject', evaluate(tx0, sp, 0, leaf2, w0), both_fail)
    record(nm, 'codesep_position_changed', 'reject', evaluate(tx0, sp, 0, leaf, w0, codesep=0), both_fail)
    other = 1 if alg != 1 else 2
    record(nm, 'alg_id_relabelled', 'reject', evaluate(tx0, sp, 0, leaf, w0, alg_override=other), (True, False))

    lh_c0 = tapleaf_hash(0xc0, leaf['script'])
    d_c0 = bip341_tapscript_sighash(tx0, sp, 0, 0, lh_c0, NO_CODESEP)
    s_c0 = schnorr_sign(d_c0, SK, AUX)
    record(nm, 'bip341_0xc0_schnorr_replayed_into_0xc2', 'reject',
           evaluate(tx0, sp, 0, leaf, [s_c0, pq.pk, w0[2]]), (False, True))
    ok = schnorr_verify(d_c0, leaf['schnorr_pk'], w0[0])
    record(nm, 'sit_0xc2_schnorr_replayed_into_0xc0', 'reject',
           {'result': 'accept' if ok else 'reject',
            'reason': '0xc2 BIP-340 signature checked against BIP-341 0xc0 digest',
            'schnorr_ok': ok, 'pq_ok': None}, (False, None))
    record(nm, 'pq_signature_with_hash_type_byte', 'reject',
           evaluate(tx0, sp, 0, leaf, [w0[0], pq.pk, w0[2] + bytes([1])]))
    record(nm, 'schnorr_signature_65_B', 'reject',
           evaluate(tx0, sp, 0, leaf, [w0[0] + bytes([1]), pq.pk, w0[2]]))

    # Quantum adversary: knows the Schnorr secret (simulated CRQC), not the PQ secret.
    w_weak = sign_hybrid(tx0, sp, 0, leaf, pq, s_ht=0, q_ht=0x82)
    cf = 'per_signature_hash_type'
    record(nm, 'counterfactual_weak_pq_scope_honest', 'accept',
           evaluate(tx0, sp, 0, leaf, w_weak, policy=cf), (True, True))
    t_q = mut(lambda t: t.__setitem__('vout', [(t['vout'][0][0] + t['vout'][1][0], ATTACKER_SPK)]))
    lh = tapleaf_hash(0xc2, leaf['script'])
    forged = schnorr_sign(sit_sighash(t_q, sp, 0, 0, lh, NO_CODESEP, 0, leaf['schnorr_pk']), SK, AUX)
    record(nm, 'counterfactual_crqc_redirects_outputs', 'accept',
           evaluate(t_q, sp, 0, leaf, [forged, pq.pk, w_weak[2]], policy=cf), (True, True))
    record(nm, 'r5_crqc_redirects_outputs', 'reject',
           evaluate(t_q, sp, 0, leaf, [forged, pq.pk, w0[2]]), (True, False))
    record(nm, 'r5_weak_pq_scope_refused', 'reject', evaluate(tx0, sp, 0, leaf, w_weak))


def digest_kat():
    tx = base_tx()
    sp = base_spent()
    fake_pk = bytes(1312)
    leaf = make_leaf(1, SPK_X, fake_pk)
    lh = tapleaf_hash(0xc2, leaf['script'])
    lh_c0 = tapleaf_hash(0xc0, leaf['script'])
    m_c2 = sigmsg(tx, sp, 0, 0, 2, ext_c2(lh, NO_CODESEP, 1, fake_pk))
    m_c0 = sigmsg(tx, sp, 0, 0, 1, lh_c0 + bytes([0]) + struct.pack('<I', NO_CODESEP))
    assert len(m_c2) == 244 and len(m_c0) == 211, (len(m_c2), len(m_c0))
    d_s = sit_sighash(tx, sp, 0, 0, lh, NO_CODESEP, 0, SPK_X)
    return {
        'note': 'Deterministic: ML-DSA-44 slot filled with an all-zero 1312 B key.',
        'schnorr_xonly_pk': SPK_X.hex(),
        'leaf_script': leaf['script'].hex(),
        'tapleaf_hash_0xc2': lh.hex(),
        'sigmsg_0xc2_len_B': len(m_c2),
        'sigmsg_bip342_len_B': len(m_c0),
        'schnorr_digest_0xc2': d_s.hex(),
        'pq_digest_0xc2_alg1': sit_sighash(tx, sp, 0, 0, lh, NO_CODESEP, 1, fake_pk).hex(),
        'bip341_0xc0_digest_same_script': bip341_tapscript_sighash(tx, sp, 0, 0, lh_c0, NO_CODESEP).hex(),
        'schnorr_sig_0xc2_aux_zero': schnorr_sign(d_s, SK, AUX).hex(),
    }


def main():
    kat_ok = bip340_kat()
    enabled = set(oqs.get_enabled_sig_mechanisms())
    ran, skipped = [], []
    for alg in sorted(REG):
        if REG[alg]['oqs'] in enabled:
            run_alg(alg)
            ran.append(REG[alg]['name'])
        else:
            skipped.append(REG[alg]['name'])
    try:
        ver = oqs.oqs_version()
    except Exception:
        ver = 'unknown'
    mism = [r for r in RESULTS if not r['match']]
    report = {
        'rule': 'SIT-BIP-0002 R5: 0xc2 sighash, SIGHASH_DEFAULT only',
        'bip340_test_vector_0': kat_ok,
        'liboqs_version': ver,
        'algorithms_run': ran,
        'algorithms_skipped': skipped,
        'digest_kat': digest_kat(),
        'vectors': RESULTS,
        'vector_count': len(RESULTS),
        'mismatches': len(mism),
        'scope': ('BIP-341 field serialization with synthetic P2TR output keys; no taproot tweak, '
                  'control block or general 0xc2 interpreter. CRQC simulated by giving the '
                  'attacker the Schnorr secret key. PQ keys are fresh each run.'),
    }
    print(json.dumps(report, indent=2))
    for name in ran:
        rows = [r for r in RESULTS if r['algorithm'] == name]
        bad = [r['vector'] for r in rows if not r['match']]
        print('[%s] %-18s %d/%d vectors match%s' % ('PASS' if not bad else 'FAIL', name,
              len(rows) - len(bad), len(rows), (' mismatches=' + ','.join(bad)) if bad else ''))
    ok = kat_ok and 'ML-DSA-44' in ran and not mism
    print('[%s] BIP-340 vector 0=%s, %d vectors, %d mismatches, skipped=%s' % (
        'PASS' if ok else 'FAIL', kat_ok, len(RESULTS), len(mism), skipped))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
