#!/usr/bin/env python3
# RT-H1.1: over-cap coefficient conformance gate for SIT-BIP-0002 R6.6-H1.
#
# H1's normative rule rejects any s2 coefficient with magnitude > 2047, but the
# H1 vector classes never exercise it. A key holder can build a valid Falcon
# signature with such a coefficient using ring Babai nearest-plane over the
# secret NTRU basis (f, g, F, G):
#   target c'' = HashToPoint(nonce||m) - V * X^i0 * h  (mod q)
#   (s1, d)    = nearest-plane short preimage of c''
#   s2         = d + V * X^i0   ->   s1 + s2*h == c (mod q)
# Nearest-plane vectors have norm^2 around 1e6, far below beta^2 = 34,034,726,
# so the norm budget leaves room for one coefficient of up to 5,833.
# Such a signature cannot be encoded under the cap. A verifier that does not
# cap the unary field accepts it, and liboqs (which caps) rejects it. That
# disagreement is a chain-split vector.
# Controls: V=0 and |coef| in [1920, 2047] must be ACCEPTED by stock liboqs.
# Those controls show that the construction produces genuine Falcon signatures.
# Exit 0 iff every integrity check passes; the verdict is carried in the token.
# 0 consensus bytes.
import hashlib, json, os, random, statistics, sys, time, warnings
warnings.filterwarnings('ignore')
import numpy as np
import oqs
from z3 import Int, Solver, sat, unsat

T0 = time.time()
ALG = 'Falcon-padded-512'
N = 512
Q = 12289
BETA2 = 34034726
SIG_LEN = 666
NONCE_LEN = 40
HDR = 0x39
BODY = SIG_LEN - 1 - NONCE_LEN
KEYS = int(os.environ.get('RTH11_KEYS', '8'))
OVER_V = (2100, 2600, 3500, 5000)
INCAP_V = 1984
H1_SRC = 'specs/drafts/sit_bip_0002_r6_6_h1_falcon_row_freeze_vectors.py'
OUT_VEC = 'implementation/redteam/rt_h11_falcon_overcap_vectors.json'
FA_ROW = 1630
FE_ROW = 1817
rng = random.Random(0x4811)
OM = np.exp(1j * np.pi * np.arange(N) / N)


def rbytes(k):
    return bytes(rng.getrandbits(8) for _ in range(k))


def pmul(a, b):
    a = np.asarray(a, dtype=np.int64)
    b = np.asarray(b, dtype=np.int64)
    full = np.convolve(a, b)
    r = full[:N].copy()
    r[:N - 1] -= full[N:]
    return r


def fft(a):
    return np.fft.fft(np.asarray(a, dtype=float) * OM)


def ifft(A):
    return (np.fft.ifft(A) / OM).real


def center(a):
    a = np.asarray(a, dtype=np.int64) % Q
    return np.where(a > Q // 2, a - Q, a)


def trim_decode(buf, bits):
    total = len(buf) * 8
    assert total == N * bits
    v = int.from_bytes(buf, 'big')
    m = (1 << bits) - 1
    out = []
    for i in range(N):
        x = (v >> (total - bits * (i + 1))) & m
        if x >= 1 << (bits - 1):
            x -= 1 << bits
        out.append(x)
    return np.array(out, dtype=np.int64)


def decode_pk(pk):
    assert len(pk) == 897 and pk[0] == 0x09
    v = int.from_bytes(pk[1:], 'big')
    return np.array([(v >> (7168 - 14 * (i + 1))) & 0x3fff for i in range(N)], dtype=np.int64)


def h2p(nonce, msg):
    sh = hashlib.shake_256(nonce + msg).digest(4096)
    out = []
    i = 0
    while len(out) < N:
        w = (sh[i] << 8) | sh[i + 1]
        i += 2
        if w < 61445:
            out.append(w % Q)
    return np.array(out, dtype=np.int64)


def norm2(s1, s2):
    return int(sum(int(v) * int(v) for v in s1) + sum(int(v) * int(v) for v in s2))


def parse_key(pk, sk):
    assert len(sk) == 1281 and sk[0] == 0x59
    f = trim_decode(sk[1:385], 6)
    g = trim_decode(sk[385:769], 6)
    F = trim_decode(sk[769:1281], 8)
    h = decode_pk(pk)
    G = center(pmul(h, F))
    ntru = pmul(f, G) - pmul(g, F)
    ok_ntru = bool(abs(int(ntru[0])) == Q and not ntru[1:].any())
    ok_pk = bool(((pmul(f, h) - g) % Q == 0).all())
    b1 = (fft(-g), fft(f))
    b2 = (fft(-G), fft(F))
    n1 = (b1[0] * np.conj(b1[0]) + b1[1] * np.conj(b1[1])).real
    mu = (b2[0] * np.conj(b1[0]) + b2[1] * np.conj(b1[1])) / n1
    bt = (b2[0] - mu * b1[0], b2[1] - mu * b1[1])
    n2 = (bt[0] * np.conj(bt[0]) + bt[1] * np.conj(bt[1])).real
    K = dict(f=f, g=g, F=F, G=G, h=h, b1=b1, bt=bt, n1=n1, n2=n2)
    return K, ok_ntru, ok_pk


def preimage(K, target):
    y = np.rint(ifft(fft(target) * np.conj(K['bt'][0]) / K['n2'])).astype(np.int64)
    t0 = target - pmul(y, -K['G'])
    t1 = -pmul(y, K['F'])
    x = np.rint(ifft((fft(t0) * np.conj(K['b1'][0]) + fft(t1) * np.conj(K['b1'][1])) / K['n1'])).astype(np.int64)
    assert max(int(np.abs(x).max()), int(np.abs(y).max())) < (1 << 24)
    s1 = t0 - pmul(x, -K['g'])
    s2 = t1 - pmul(x, K['f'])
    return s1, s2


def craft(K, msg, V, i0):
    nonce = rbytes(NONCE_LEN)
    c = h2p(nonce, msg)
    e = np.zeros(N, dtype=np.int64)
    e[i0] = 1
    tgt = (c - V * pmul(e, K['h'])) % Q
    s1, s2 = preimage(K, tgt)
    s2 = s2.copy()
    s2[i0] += V
    exact = bool(((s1 + pmul(s2, K['h']) - c) % Q == 0).all())
    return nonce, s1, s2, exact


def encode(nonce, s2, cap):
    parts = []
    for x in s2:
        x = int(x)
        t = abs(x)
        if cap and t > 2047:
            return None, 0
        parts.append('1' if x < 0 else '0')
        parts.append(format(t & 127, '07b'))
        parts.append('0' * (t >> 7) + '1')
    s = ''.join(parts)
    nbits = len(s)
    if nbits > BODY * 8:
        return None, nbits
    s = s + '0' * (BODY * 8 - nbits)
    return bytes([HDR]) + nonce + int(s, 2).to_bytes(BODY, 'big'), nbits


def decode_norm(sig, msg, h, cap):
    if len(sig) != SIG_LEN or sig[0] != HDR:
        return None
    nonce = sig[1:1 + NONCE_LEN]
    total = BODY * 8
    bits = bin(int.from_bytes(sig[1 + NONCE_LEN:], 'big'))[2:].zfill(total)
    pos = 0
    s2 = []
    for _ in range(N):
        if pos + 9 > total:
            return None
        neg = bits[pos] == '1'
        low = int(bits[pos + 1:pos + 8], 2)
        pos += 8
        lim = min(total, pos + 16) if cap else total
        j = bits.find('1', pos, lim)
        if j < 0:
            return None
        t = ((j - pos) << 7) | low
        pos = j + 1
        if neg and t == 0:
            return None
        s2.append(-t if neg else t)
    if '1' in bits[pos:]:
        return None
    c = h2p(nonce, msg)
    s1 = center(c - pmul(s2, h))
    return norm2(s1, s2)


def oracle(sig, msg, h, cap):
    n = decode_norm(sig, msg, h, cap)
    return n is not None and n <= BETA2


def stock_ok(stock, msg, sig, pk):
    try:
        return bool(stock.verify(msg, sig, pk))
    except Exception:
        return False


def h1_coverage():
    try:
        src = open(H1_SRC).read()
    except OSError:
        return None, None, None
    i = src.find('CLASSES = [')
    j = src.find(']', i)
    classes = src[i:j].lower()
    gap = not any(w in classes for w in ('overcap', 'magnitude', '2048', 'over_cap', 'bigcoef'))
    pins = 'magnitude > 2047' in src
    return gap, pins, hashlib.sha256(src.encode()).hexdigest()


def main():
    stock = oqs.Signature(ALG)
    stats = {k: [0, 0, 0, 0] for k in ('honest', 'v0', 'incap_high', 'overcap')}
    vectors = []
    ntru_ok = True
    pk_ok = True
    exact_ok = True
    built_fail = 0
    over_norms, over_rest, over_coefs, incap_coefs, v0_norms, honest_norms = [], [], [], [], [], []
    over_nbits = []
    wrong_msg_uncapped = 0
    th, tc = [], []
    for k in range(KEYS):
        signer = oqs.Signature(ALG)
        pk = signer.generate_keypair()
        sk = signer.export_secret_key()
        K, a, b = parse_key(pk, sk)
        ntru_ok = ntru_ok and a
        pk_ok = pk_ok and b
        h = K['h']
        msg = rbytes(32)

        def judge(kind, sig, extra):
            r = (stock_ok(stock, msg, sig, pk), oracle(sig, msg, h, True), oracle(sig, msg, h, False))
            st = stats[kind]
            st[0] += 1
            for i in range(3):
                st[i + 1] += int(r[i])
            rec = dict(kind=kind, key=k, expected='reject' if kind == 'overcap' else 'accept',
                       stock=r[0], strict=r[1], uncapped=r[2], pk=pk.hex(), msg=msg.hex(), sig=sig.hex())
            rec.update(extra)
            vectors.append(rec)
            return r

        hs = signer.sign(msg)
        judge('honest', hs, {})
        hn = decode_norm(hs, msg, h, True)
        if hn is not None:
            honest_norms.append(hn)

        sig = None
        for _ in range(20):
            nonce, s1, s2, ex = craft(K, msg, 0, 0)
            exact_ok = exact_ok and ex
            sig, nb = encode(nonce, s2, True)
            if sig is not None and norm2(s1, s2) <= BETA2:
                break
            sig = None
        if sig is None:
            built_fail += 1
        else:
            v0_norms.append(norm2(s1, s2))
            judge('v0', sig, dict(norm2=norm2(s1, s2), nbits=nb))

        i0 = rng.randrange(N)
        sgn = 1 if k % 2 == 0 else -1
        incap = None
        for _ in range(60):
            nonce, s1, s2, ex = craft(K, msg, sgn * INCAP_V, i0)
            exact_ok = exact_ok and ex
            c0 = abs(int(s2[i0]))
            if 1920 <= c0 <= 2047 and int(np.abs(s2).max()) <= 2047 and norm2(s1, s2) <= BETA2:
                sig, nb = encode(nonce, s2, True)
                if sig is not None:
                    incap = sig
                    incap_coefs.append(int(s2[i0]))
                    judge('incap_high', sig, dict(coef=int(s2[i0]), index=i0, norm2=norm2(s1, s2), nbits=nb))
                    break
        if incap is None:
            built_fail += 1
        else:
            for _ in range(5):
                t = time.perf_counter_ns()
                for _ in range(40):
                    stock.verify(msg, hs, pk)
                th.append((time.perf_counter_ns() - t) / 40)
                t = time.perf_counter_ns()
                for _ in range(40):
                    stock.verify(msg, incap, pk)
                tc.append((time.perf_counter_ns() - t) / 40)

        for vi, V in enumerate(OVER_V):
            sgn = 1 if (k + vi) % 2 == 0 else -1
            i0 = rng.randrange(N)
            done = False
            for _ in range(60):
                nonce, s1, s2, ex = craft(K, msg, sgn * V, i0)
                exact_ok = exact_ok and ex
                c0 = abs(int(s2[i0]))
                others = np.delete(np.abs(s2), i0)
                n = norm2(s1, s2)
                if c0 >= 2048 and int(others.max()) <= 2047 and n <= BETA2:
                    sig, nb = encode(nonce, s2, False)
                    capped, _ = encode(nonce, s2, True)
                    if sig is not None and capped is None:
                        judge('overcap', sig, dict(coef=int(s2[i0]), index=i0, target_v=sgn * V, norm2=n, nbits=nb))
                        over_norms.append(n)
                        over_rest.append(n - c0 * c0)
                        over_coefs.append(int(s2[i0]))
                        over_nbits.append(nb)
                        m2 = bytes([msg[0] ^ 1]) + msg[1:]
                        if oracle(sig, m2, h, False):
                            wrong_msg_uncapped += 1
                        done = True
                        break
            if not done:
                built_fail += 1

    n_over = KEYS * len(OVER_V)
    R = max(over_rest) if over_rest else BETA2
    v = Int('v')
    s = Solver()
    s.add(v >= 2048, v * v + R <= BETA2)
    z_sat = s.check() == sat
    s2 = Solver()
    s2.add(v >= 5834, v * v <= BETA2)
    z_unsat = s2.check() == unsat
    gap, pins, h1_sha = h1_coverage()

    st = stats
    checks = {
        'keys_ntru_identity': ntru_ok,
        'pk_matches_sk': pk_ok,
        'crafted_relation_exact': exact_ok,
        'honest_all_three_accept': st['honest'][1:] == [KEYS, KEYS, KEYS],
        'v0_stock_accepts_all': st['v0'][0] == KEYS and st['v0'][1] == KEYS,
        'v0_oracles_accept_all': st['v0'][2] == KEYS and st['v0'][3] == KEYS,
        'incap_built_all': st['incap_high'][0] == KEYS,
        'incap_stock_accepts_all': st['incap_high'][1] == KEYS,
        'incap_oracles_accept_all': st['incap_high'][2] == KEYS and st['incap_high'][3] == KEYS,
        'overcap_built_all': st['overcap'][0] == n_over and built_fail == 0,
        'overcap_norm_valid_all': all(n <= BETA2 for n in over_norms) and len(over_norms) == n_over,
        'overcap_strict_rejects_all': st['overcap'][2] == 0,
        'overcap_uncapped_accepts_all': st['overcap'][3] == n_over,
        'wrong_msg_uncapped_rejects': wrong_msg_uncapped == 0,
        'z3_overcap_window_sat': z_sat,
        'z3_no_coef_ge_5834_unsat': z_unsat,
        'h1_source_read': gap is not None,
    }
    stock_over = st['overcap'][1]
    if stock_over > 0:
        token = 'RT_H11_STOCK_ACCEPTS_OVERCAP_H1_RULE_CONTRADICTED'
        verdict = 'BROKEN'
    elif gap:
        token = 'RT_H11_OVERCAP_SPLIT_VECTORS_ABSENT_FROM_H1_SET'
        verdict = 'VECTOR_GAP'
    else:
        token = 'RT_H11_OVERCAP_COVERED'
        verdict = 'COVERED'

    vec_doc = dict(schema='sit-falcon-e1-vectors/1-overcap', alg=ALG, beta2=BETA2,
                   rule='E1-prime: len 666, header 0x39, canonical decode, every |s2_i| <= 2047, norm <= beta2',
                   note='overcap vectors are norm-valid and satisfy s1+s2*h=c; only the 2047 cap rejects them. incap_high and v0 vectors are signer-crafted and MUST be accepted.',
                   vectors=vectors)
    blob = json.dumps(vec_doc, indent=1, sort_keys=True).encode()
    with open(OUT_VEC, 'wb') as fh:
        fh.write(blob)
    ok = all(checks.values())
    summary = {
        'gate': 'RT-H1.1',
        'verdict': verdict,
        'token': token,
        'keys': KEYS,
        'stats_n_stock_strict_uncapped': st,
        'stock_accepts_overcap': stock_over,
        'overcap_coefs': over_coefs,
        'overcap_norm2_max': max(over_norms) if over_norms else None,
        'overcap_rest_norm2_max': R,
        'overcap_nbits_max': max(over_nbits) if over_nbits else None,
        'incap_high_coefs': incap_coefs,
        'v0_norm2_median': statistics.median(v0_norms) if v0_norms else None,
        'honest_norm2_median': statistics.median(honest_norms) if honest_norms else None,
        'timing_info_ns': {
            'honest_median': statistics.median(th) if th else None,
            'crafted_incap_median': statistics.median(tc) if tc else None,
            'ratio': (statistics.median(tc) / statistics.median(th)) if th and tc else None,
            'note': 'informational only; one host, 5x40 interleaved batches per key',
        },
        'h1_classes_lack_overcap': gap,
        'h1_rule_text_pins_2047': pins,
        'h1_source_sha256': h1_sha,
        'vectors_file': OUT_VEC,
        'vectors_count': len(vectors),
        'vectors_sha256': hashlib.sha256(blob).hexdigest(),
        'z3': {'overcap_window_2048_sat': z_sat, 'coef_ge_5834_unsat': z_unsat},
        'fa_row_wu': FA_ROW,
        'fe1_row_wu': FE_ROW,
        'scope': 'One liboqs build, x86_64. Signatures are crafted with ring Babai nearest-plane over the parsed secret basis; they are not Gaussian and leak the key, but they verify. Only a key holder can produce these vectors, so they create no third-party malleability. They decide implementation conformance and chain-split risk only. FA/FE pricing is unaffected.',
        'checks': checks,
        'checks_passed': sum(1 for x in checks.values() if x),
        'checks_total': len(checks),
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(summary, indent=1))
    line = '%s: RT-H1.1 | %s | overcap n=%d stock=%d strict=%d uncapped=%d | incap stock=%d/%d | h1_gap=%s | %d/%d checks' % (
        'PASS' if ok else 'FAIL', token, st['overcap'][0], stock_over, st['overcap'][2], st['overcap'][3],
        st['incap_high'][1], st['incap_high'][0], gap, summary['checks_passed'], summary['checks_total'])
    print(line)
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
