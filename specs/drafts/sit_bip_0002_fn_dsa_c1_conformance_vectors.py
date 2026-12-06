#!/usr/bin/env python3
"""SIT-BIP-0002 FN-DSA C1: consensus conformance vectors for Falcon-padded-512 checks.

No new rule. 0 consensus bytes. G1 (T2024) bundled the evidence for the N1 accumulator
rule; C1 turns that rule plus the strict witness encoding into a vector set that any
second implementation (Core C++, rust, hardware verifier) can replay.

Classes:
  GENUINE   liboqs Falcon-padded-512 signatures (4 keys x 2 sighash messages): accept.
  ALGEBRA   wrong message / wrong key / one s2 coefficient +1 (re-encoded canonically): reject.
  ENCODING  header 0x3a / 0x29, 665 / 667 bytes, nonzero padding byte, nonzero unused bit,
            negative zero, magnitude 2048: reject by the strict decoder, with an expected reason.
  JUNK      8 deterministic witnesses (SHAKE-derived key, nonce, |s2|<=40) whose exact
            ||(s1,s2)||^2 exceeds 34,034,726 but which a wrapping signed int32 accumulator
            accepts: reject (N1).

Three verifiers: this file's numpy-int64 verifier, the stdlib replay verifier
(implementation/crypto/falcon_archive_independent_replay.py) and liboqs. Encoding
vectors that liboqs accepts are reported as informational findings: they are why
SIT-BIP-0002 requires strict decoding before verification.
"""
import hashlib, importlib.util, json, os, sys, time
import numpy as np

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
REPLAY = os.path.join(ROOT, 'implementation', 'crypto', 'falcon_archive_independent_replay.py')
N, Q, NORM_BOUND = 512, 12289, 34034726
PROFILE = 'Falcon-padded-512'
SIG_LEN, PK_LEN, NONCE_LEN = 666, 897, 40
BODY_LEN = SIG_LEN - 1 - NONCE_LEN
HDR_SIG, HDR_PK = 0x39, 0x09
T0 = time.time()


def log(m):
    print(f'[fn-dsa-c1 {time.time() - T0:7.2f}s] {m}', file=sys.stderr, flush=True)


class DecodeError(ValueError):
    pass


def decode_pk(pk):
    if len(pk) != PK_LEN or pk[0] != HDR_PK:
        raise DecodeError('pk')
    v = int.from_bytes(pk[1:], 'big')
    c = [(v >> (14 * (N - 1 - i))) & 0x3FFF for i in range(N)]
    if max(c) >= Q:
        raise DecodeError('pk')
    return c


def encode_pk(coeffs):
    v = 0
    for c in coeffs:
        v = (v << 14) | c
    return bytes([HDR_PK]) + v.to_bytes(PK_LEN - 1, 'big')


def decode_s2(sig):
    if len(sig) != SIG_LEN:
        raise DecodeError('width')
    if sig[0] != HDR_SIG:
        raise DecodeError('header')
    body = sig[1 + NONCE_LEN:]
    nbits = len(body) * 8
    state = {'pos': 0}

    def bit():
        p = state['pos']
        if p >= nbits:
            raise DecodeError('incomplete')
        state['pos'] = p + 1
        return (body[p >> 3] >> (7 - (p & 7))) & 1

    out = []
    for _ in range(N):
        neg = bit()
        mag = 0
        for _ in range(7):
            mag = (mag << 1) | bit()
        while bit() == 0:
            mag += 128
            if mag > 2047:
                raise DecodeError('magnitude')
        if neg and mag == 0:
            raise DecodeError('negative zero')
        out.append(-mag if neg else mag)
    end = state['pos']
    while state['pos'] % 8:
        if bit():
            raise DecodeError('unused bits')
    if any(body[state['pos'] >> 3:]):
        raise DecodeError('padding')
    return out, end


def encode_s2(nonce, coeffs, neg_zero_at=None):
    bits = []
    for i, v in enumerate(coeffs):
        m = abs(v)
        bits.append(1 if (v < 0 or i == neg_zero_at) else 0)
        for k in range(6, -1, -1):
            bits.append((m >> k) & 1)
        bits.extend([0] * (m >> 7))
        bits.append(1)
    if len(bits) > BODY_LEN * 8:
        return None
    while len(bits) % 8:
        bits.append(0)
    body = bytearray()
    for i in range(0, len(bits), 8):
        b = 0
        for x in bits[i:i + 8]:
            b = (b << 1) | x
        body.append(b)
    body += bytes(BODY_LEN - len(body))
    return bytes([HDR_SIG]) + nonce + bytes(body)


def hash_to_point(nonce, message):
    shake = hashlib.shake_256(nonce + message)
    pts, start, size = [], 0, 2 * N
    while len(pts) < N:
        block = shake.digest(size)
        for off in range(start, size, 2):
            w = (block[off] << 8) | block[off + 1]
            if w < 5 * Q:
                pts.append(w % Q)
                if len(pts) == N:
                    break
        start, size = size, size * 2
    return pts


def norm_sq(pk, msg, sig):
    h = np.array(decode_pk(pk), dtype=np.int64)
    s2l, _ = decode_s2(sig)
    s2 = np.array(s2l, dtype=np.int64)
    c = np.array(hash_to_point(sig[1:1 + NONCE_LEN], msg), dtype=np.int64)
    prod = np.concatenate([np.convolve(s2, h).astype(np.int64), np.zeros(1, dtype=np.int64)])
    s2h = prod[:N] - prod[N:]
    s1 = np.mod(c - s2h, Q)
    s1 = np.where(s1 > Q // 2, s1 - Q, s1)
    return int(np.dot(s1, s1)) + int(np.dot(s2, s2))


def consensus(pk, msg, sig):
    try:
        S = norm_sq(pk, msg, sig)
    except DecodeError as e:
        return False, None, str(e)
    return S <= NORM_BOUND, S, 'norm' if S > NORM_BOUND else 'ok'


def int32_wrap_accepts(S):
    w = S % (1 << 32)
    sv = w - (1 << 32) if w >= (1 << 31) else w
    return sv <= NORM_BOUND


def load_replay():
    spec = importlib.util.spec_from_file_location('falcon_replay_c1', REPLAY)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main():
    import oqs
    replay = load_replay()

    def oqs_ok(msg, sig, pk):
        try:
            with oqs.Signature(PROFILE) as v:
                return bool(v.verify(msg, sig, pk))
        except Exception:
            return False

    def replay_ok(pk, msg, sig):
        return bool(replay.verify(dict(profile=replay.PADDED, public_key=pk.hex(), message=msg.hex(), signature=sig.hex())))

    vectors = []

    def add(cls, label, pk, msg, sig, reason=None):
        vectors.append(dict(cls=cls, label=label, pk=pk, msg=msg, sig=sig, want_reason=reason))

    keys = []
    for k in range(4):
        s = oqs.Signature(PROFILE)
        keys.append((s, s.generate_keypair()))
    roundtrip = 0
    genuine_n = 0
    for k, (signer, pk) in enumerate(keys):
        for i in range(2):
            msg = hashlib.sha256(b'SIT-BIP-0002 C1 sighash' + bytes([k, i])).digest()
            sig = signer.sign(msg)
            genuine_n += 1
            add('GENUINE', f'k{k}m{i}', pk, msg, sig)
            s2, end = decode_s2(sig)
            nonce = sig[1:1 + NONCE_LEN]
            if encode_s2(nonce, s2) == sig:
                roundtrip += 1
            tag = f'k{k}m{i}'
            add('ALGEBRA', tag + ':wrong_message', pk, bytes([msg[0] ^ 1]) + msg[1:], sig)
            add('ALGEBRA', tag + ':wrong_key', keys[(k + 1) % 4][1], msg, sig)
            p1 = list(s2)
            p1[0] += 1
            e = encode_s2(nonce, p1)
            if e is not None:
                add('ALGEBRA', tag + ':coeff_plus_one', pk, msg, e)
            add('ENCODING', tag + ':header_0x3a', pk, msg, bytes([0x3a]) + sig[1:], 'header')
            add('ENCODING', tag + ':header_0x29', pk, msg, bytes([0x29]) + sig[1:], 'header')
            add('ENCODING', tag + ':len_665', pk, msg, sig[:-1], 'width')
            add('ENCODING', tag + ':len_667', pk, msg, sig + b'\x00', 'width')
            pad_start = 1 + NONCE_LEN + (end + 7) // 8
            if pad_start < SIG_LEN:
                b = bytearray(sig)
                b[SIG_LEN - 1] ^= 1
                add('ENCODING', tag + ':nonzero_padding', pk, msg, bytes(b), 'padding')
            if end % 8:
                b = bytearray(sig)
                b[1 + NONCE_LEN + end // 8] ^= 1 << (7 - end % 8)
                add('ENCODING', tag + ':nonzero_unused_bit', pk, msg, bytes(b), 'unused bits')
            if 0 in s2:
                e = encode_s2(nonce, s2, neg_zero_at=s2.index(0))
                if e is not None:
                    add('ENCODING', tag + ':negative_zero', pk, msg, e, 'negative zero')
            p2 = list(s2)
            p2[0] = -2048 if s2[0] < 0 else 2048
            e = encode_s2(nonce, p2)
            if e is not None:
                add('ENCODING', tag + ':magnitude_2048', pk, msg, e, 'magnitude')
    log(f'genuine {genuine_n} roundtrip {roundtrip}')

    det_pk = encode_pk(hash_to_point(b'', b'SIT-BIP-0002/FN-DSA/C1/pk'))
    det_msg = hashlib.sha256(b'SIT-BIP-0002 C1 junk').digest()
    junk, tries = [], 0
    while len(junk) < 8 and tries < 400:
        t = tries.to_bytes(4, 'big')
        tries += 1
        nonce = hashlib.shake_256(b'SIT-BIP-0002/FN-DSA/C1/nonce' + t).digest(NONCE_LEN)
        raw = hashlib.shake_256(b'SIT-BIP-0002/FN-DSA/C1/s2' + t).digest(N)
        s2 = [x % 81 - 40 for x in raw]
        sig = encode_s2(nonce, s2)
        if sig is None:
            continue
        S = norm_sq(det_pk, det_msg, sig)
        if S > NORM_BOUND and int32_wrap_accepts(S):
            junk.append((tries - 1, sig, S))
    for idx, sig, S in junk:
        add('JUNK', f'junk{idx}', det_pk, det_msg, sig, 'norm')
    junk_sha = hashlib.sha256(json.dumps([[det_pk.hex(), det_msg.hex(), s.hex()] for _, s, _ in junk]).encode()).hexdigest()
    log(f'junk {len(junk)} after {tries} tries sha {junk_sha[:16]}')

    rows = []
    for v in vectors:
        mine, S, reason = consensus(v['pk'], v['msg'], v['sig'])
        rows.append(dict(cls=v['cls'], label=v['label'], mine=mine, reason=reason, want_reason=v['want_reason'],
                         norm=S, replay=replay_ok(v['pk'], v['msg'], v['sig']), liboqs=oqs_ok(v['msg'], v['sig'], v['pk']),
                         int32=(int32_wrap_accepts(S) if S is not None else None)))
    log(f'evaluated {len(rows)} vectors')

    by = lambda c: [r for r in rows if r['cls'] == c]
    G, A, E, J = by('GENUINE'), by('ALGEBRA'), by('ENCODING'), by('JUNK')
    count = lambda suffix: sum(1 for r in E if r['label'].endswith(suffix))
    checks = {
        'C1_genuine_all_three_accept': len(G) == 8 and all(r['mine'] and r['replay'] and r['liboqs'] for r in G),
        'C2_encoder_roundtrip_8_of_8': roundtrip == 8,
        'C3_algebra_all_three_reject': len(A) >= 16 and not any(r['mine'] or r['replay'] or r['liboqs'] for r in A),
        'C4_encoding_strict_reject': len(E) >= 32 and not any(r['mine'] or r['replay'] for r in E),
        'C5_junk_int32_accepts_exact_rejects': (len(J) == 8 and all(r['int32'] for r in J)
                                                 and not any(r['mine'] or r['replay'] or r['liboqs'] for r in J)
                                                 and all(NORM_BOUND < r['norm'] < 2 ** 35 for r in J)),
        'C6_strict_verifiers_agree_all': all(r['mine'] == r['replay'] for r in rows),
        'C7_negzero_and_mag2048_present': count(':negative_zero') >= 1 and count(':magnitude_2048') >= 1,
        'C8_reject_reasons_match': all(r['reason'] == r['want_reason'] for r in E + J),
    }
    fails = [k for k, ok in checks.items() if not ok]
    lax = sorted(r['label'] for r in E if r['liboqs'])
    report = {
        'spec': 'SIT-BIP-0002 FN-DSA C1 conformance vectors', 'consensus_bytes': 0, 'new_rule': False,
        'profile': PROFILE, 'vectors_total': len(rows),
        'class_counts': {'GENUINE': len(G), 'ALGEBRA': len(A), 'ENCODING': len(E), 'JUNK': len(J)},
        'encoding_counts': {s: count(':' + s) for s in ('header_0x3a', 'header_0x29', 'len_665', 'len_667', 'nonzero_padding',
                                                       'nonzero_unused_bit', 'negative_zero', 'magnitude_2048')},
        'genuine_norm_range': [min(r['norm'] for r in G), max(r['norm'] for r in G)] if G else None,
        'junk_norm_range': [min(r['norm'] for r in J), max(r['norm'] for r in J)] if J else None,
        'junk_tries': tries, 'junk_vector_sha256': junk_sha,
        'liboqs_accepts_noncanonical_informational': lax,
        'replay_sha256': hashlib.sha256(open(REPLAY, 'rb').read()).hexdigest(),
        'file_sha256': hashlib.sha256(open(os.path.abspath(__file__), 'rb').read()).hexdigest(),
        'checks': checks, 'fails': fails,
        'verdict': 'C1_VECTORS_READY_FOR_REDTEAM_SIGNOFF' if not fails else 'HELD',
        'scope': ['consensus verification only', 'genuine vectors regenerate per run; junk vectors are deterministic',
                  'strict decode precedes N1 exact-norm check'],
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1))
    tag = 'PASS' if not fails else 'FAIL'
    print(f"{tag}: FN-DSA-C1 | {len(rows)} vectors G{len(G)} A{len(A)} E{len(E)} J{len(J)} | checks {len(checks) - len(fails)}/{len(checks)} failed {fails} | liboqs lax {len(lax)} | junk sha {junk_sha[:16]} | {report['runtime_s']} s")
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())
