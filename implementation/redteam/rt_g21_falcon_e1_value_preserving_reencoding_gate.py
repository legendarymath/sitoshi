#!/usr/bin/env python3
# RT-G2.1: value-preserving re-encoding gate for SIT-BIP-0002 R6.6-G2.
#
# G2 (T2553) lowers the Falcon row 1,728 -> 1,630 WU on the claim that stock
# liboqs Falcon-padded-512 verify already rejects every non-canonical encoding
# except a length change, so E1 == (len == 666) AND stock_verify.
# G2's fuzz mutants were random bit flips that mostly break the signature for
# unrelated reasons. The only mutants that matter for E1 keep the signed value:
#   neg_zero    : a zero coefficient re-encoded as -0 (sign bit set)
#   pad_bits    : nonzero padding bits in the last used byte
#   tail_byte   : nonzero bytes after the compressed s2
#   tail_random : whole random nonzero tail
#   length      : every length from the minimal trim up to 668 bytes
# plus controls: 255 wrong headers, one value flip, one wrong message, one
# truncation below the minimal encoding.
#
# Three verifiers judge every mutant:
#   stock   : liboqs Falcon-padded-512
#   strict  : independent Python Falcon verifier implementing E1 from rule text
#             (len 666, header 0x39, canonical decode, SHAKE256 hash-to-point,
#             negacyclic s1 = c - s2*h mod q, ||s1||^2+||s2||^2 <= 34034726)
#   lenient : same verifier with the canonical-encoding rule omitted
# gap666 = stock accepts at len 666 while strict rejects -> G2 broken, FA 1728.
# strict accepting what stock rejects = oracle bug -> integrity failure.
import hashlib, json, os, random, statistics, sys, time, warnings
warnings.filterwarnings('ignore')
import numpy as np
import oqs
from z3 import Real, RealVal, Solver

KEYS = int(os.environ.get('RTG21_KEYS', '24'))
DIGESTS = 4
Q = 12289
N = 512
BETA2 = 34034726
PAD_LEN = 666
PREFIX = 41
HDR = 0x39
BODY = PAD_LEN - PREFIX
STOCK_NS = '37680.604'
D_LEN_NS = '43.1'
D_WIN_NS = '2294.537'
FA_PRE = 1628
FA_G2 = 1630
FA_G1 = 1728
G2_SRC = 'specs/drafts/sit_bip_0002_r6_6_g2_falcon_length_only_e1.py'
VALUE_PRESERVING = ('neg_zero', 'pad_bits', 'tail_byte', 'tail_random', 'length')
rng = random.Random(0x6721)


def decode(body, strict):
    total = len(body) * 8
    if total == 0:
        return None
    bits = bin(int.from_bytes(body, 'big'))[2:].zfill(total)
    pos = 0
    coefs = []
    starts = []
    for _ in range(N):
        if pos + 9 > total:
            return None
        starts.append(pos)
        s = bits[pos] == '1'
        low = int(bits[pos + 1:pos + 8], 2)
        pos += 8
        j = bits.find('1', pos, min(total, pos + 16))
        if j < 0:
            return None
        t = ((j - pos) << 7) | low
        pos = j + 1
        if s and t == 0:
            if strict:
                return None
            coefs.append(0)
        else:
            coefs.append(-t if s else t)
    nb = (pos + 7) // 8
    if strict:
        if '1' in bits[pos:nb * 8]:
            return None
        if any(body[nb:]):
            return None
    return coefs, starts, pos, nb


def decode_pk(pk):
    if len(pk) != 897 or pk[0] != 0x09:
        return None
    v = int.from_bytes(pk[1:], 'big')
    h = [(v >> (7168 - 14 * (i + 1))) & 0x3fff for i in range(N)]
    if max(h) >= Q:
        return None
    return np.array(h, dtype=np.int64)


def hash_to_point(nonce, msg):
    sh = hashlib.shake_256(nonce + msg)
    size = 2048
    buf = sh.digest(size)
    out = []
    i = 0
    while len(out) < N:
        if i + 2 > size:
            size *= 2
            buf = sh.digest(size)
        w = (buf[i] << 8) | buf[i + 1]
        i += 2
        if w < 61445:
            out.append(w % Q)
    return np.array(out, dtype=np.int64)


def short_enough(c, s2, h):
    s2a = np.array(s2, dtype=np.int64)
    full = np.convolve(s2a, h)
    prod = full[:N].copy()
    prod[:N - 1] -= full[N:]
    s1 = (c - prod) % Q
    s1 = np.where(s1 > Q // 2, s1 - Q, s1)
    return int(np.dot(s1, s1)) + int(np.dot(s2a, s2a)) <= BETA2


def indep_verify(msg, sig, h, strict):
    if strict and len(sig) != PAD_LEN:
        return False
    if len(sig) < PREFIX + 2 or sig[0] != HDR:
        return False
    d = decode(sig[PREFIX:], strict)
    if d is None:
        return False
    c = hash_to_point(sig[1:PREFIX], msg)
    return short_enough(c, d[0], h)


def stock(v, msg, sig, pk):
    try:
        return bool(v.verify(msg, sig, pk))
    except Exception:
        return False


def mutants(sig, dec):
    coefs, starts, endpos, nb = dec
    base = bytearray(sig)
    out = []
    for i, c in enumerate(coefs):
        if c == 0:
            m = bytearray(base)
            p = starts[i]
            m[PREFIX + (p >> 3)] |= 0x80 >> (p & 7)
            out.append(('neg_zero', bytes(m)))
    pb = nb * 8 - endpos
    if pb:
        full = (1 << pb) - 1
        if full <= 31:
            pats = list(range(1, full + 1))
        else:
            pats = sorted(set([1 << k for k in range(pb)] + [full] +
                              [rng.randrange(1, full + 1) for _ in range(8)]))
        for p in pats:
            m = bytearray(base)
            m[PREFIX + nb - 1] |= p
            out.append(('pad_bits', bytes(m)))
    for j in range(nb, BODY):
        for val in (0x01, 0x80):
            m = bytearray(base)
            m[PREFIX + j] = val
            out.append(('tail_byte', bytes(m)))
    if nb < BODY:
        for _ in range(4):
            m = bytearray(base)
            tail = bytearray(rng.randbytes(BODY - nb))
            tail[0] |= 1
            m[PREFIX + nb:] = tail
            out.append(('tail_random', bytes(m)))
    minlen = PREFIX + nb
    out.append(('truncated', bytes(base[:minlen - 1])))
    for L in range(minlen, PAD_LEN + 3):
        if L == PAD_LEN:
            continue
        m = bytes(base[:L]) if L < PAD_LEN else bytes(base) + bytes(L - PAD_LEN)
        out.append(('length', m))
    for hb in range(256):
        if hb != HDR:
            m = bytearray(base)
            m[0] = hb
            out.append(('header', bytes(m)))
    for i, c in enumerate(coefs):
        if abs(c) >= 2:
            m = bytearray(base)
            p = starts[i] + 7
            m[PREFIX + (p >> 3)] ^= 0x80 >> (p & 7)
            out.append(('value_flip', bytes(m)))
            break
    return out


def z3_rows():
    base = RealVal(STOCK_NS)
    fa = Real('fa')
    res = {}
    for name, row, d in (('g2_row_covers_len_guard', FA_G2, D_LEN_NS),
                         ('g2_row_minus1_control', FA_G2 - 1, D_LEN_NS),
                         ('g1_row_covers_window_guard', FA_G1, D_WIN_NS)):
        s = Solver()
        s.add(fa == row, fa * base < FA_PRE * (base + RealVal(d)))
        res[name] = str(s.check())
    return res


def main():
    t0 = time.time()
    v = oqs.Signature('Falcon-padded-512')
    recs = []
    for k in range(KEYS):
        with oqs.Signature('Falcon-padded-512') as signer:
            pk = signer.generate_keypair()
            for j in range(DIGESTS):
                msg = hashlib.sha256(b'RT-G2.1|%d|%d' % (k, j)).digest()
                recs.append((pk, msg, signer.sign(msg)))

    keys = ('n', 'stock', 'strict', 'lenient', 'e1p', 'gap666', 'oracle_overaccept')
    cls = {}
    orig = {'n': 0, 'shape_ok': 0, 'stock': 0, 'strict': 0, 'lenient': 0}
    wrong_msg_accepts = 0
    stock_len_offsets = set()
    lenient_per_payment = []
    nbs = []

    for pk, msg, sig in recs:
        h = decode_pk(pk)
        if h is None:
            print(json.dumps({'error': 'pk decode failed'}))
            sys.exit(1)
        orig['n'] += 1
        if len(sig) == PAD_LEN and sig[0] == HDR:
            orig['shape_ok'] += 1
        orig['stock'] += stock(v, msg, sig, pk)
        orig['strict'] += indep_verify(msg, sig, h, True)
        orig['lenient'] += indep_verify(msg, sig, h, False)
        bad = hashlib.sha256(msg + b'|wrong').digest()
        wrong_msg_accepts += stock(v, bad, sig, pk) + indep_verify(bad, sig, h, True) + indep_verify(bad, sig, h, False)
        dec = decode(sig[PREFIX:], True)
        if dec is None:
            print(json.dumps({'error': 'canonical decode failed on stock signature'}))
            sys.exit(1)
        nbs.append(dec[3])
        minlen = PREFIX + dec[3]
        lenient_ok = 1
        for c, m in mutants(sig, dec):
            st = cls.setdefault(c, {k2: 0 for k2 in keys})
            a_stock = stock(v, msg, m, pk)
            a_strict = indep_verify(msg, m, h, True)
            a_len = indep_verify(msg, m, h, False)
            a_e1p = len(m) == PAD_LEN and a_stock
            st['n'] += 1
            st['stock'] += a_stock
            st['strict'] += a_strict
            st['lenient'] += a_len
            st['e1p'] += a_e1p
            st['gap666'] += a_e1p and not a_strict
            st['oracle_overaccept'] += a_strict and not a_stock
            if a_stock and len(m) != PAD_LEN:
                stock_len_offsets.add(len(m) - minlen)
            if c in VALUE_PRESERVING and a_len:
                lenient_ok += 1
        lenient_per_payment.append(lenient_ok)

    vp_n = sum(cls[c]['n'] for c in VALUE_PRESERVING if c in cls)
    vp_len = sum(cls[c]['lenient'] for c in VALUE_PRESERVING if c in cls)
    gap666 = sum(s['gap666'] for s in cls.values())
    overaccept = sum(s['oracle_overaccept'] for s in cls.values())
    non_len_stock = sum(s['stock'] for c, s in cls.items() if c != 'length')
    z3r = z3_rows()
    n = orig['n']
    g = lambda c, k2: cls.get(c, {}).get(k2, 0)

    checks = {
        'originals_count': n == KEYS * DIGESTS,
        'originals_len666_hdr39': orig['shape_ok'] == n,
        'originals_all_three_accept': orig['stock'] == n and orig['strict'] == n and orig['lenient'] == n,
        'wrong_message_rejected_by_all': wrong_msg_accepts == 0,
        'value_flip_rejected_by_all': g('value_flip', 'n') == n and g('value_flip', 'stock') + g('value_flip', 'strict') + g('value_flip', 'lenient') == 0,
        'truncated_rejected_by_all': g('truncated', 'stock') + g('truncated', 'strict') + g('truncated', 'lenient') == 0,
        'header_full_sweep': g('header', 'n') == 255 * n and g('header', 'stock') + g('header', 'strict') == 0,
        'coverage_neg_zero_min16': g('neg_zero', 'n') >= 16,
        'coverage_pad_min64': g('pad_bits', 'n') >= 64,
        'coverage_tail_min64': g('tail_byte', 'n') + g('tail_random', 'n') >= 64,
        'coverage_length_min_n': g('length', 'n') >= n,
        'strict_oracle_never_overaccepts': overaccept == 0,
        'lenient_accepts_every_value_preserving': vp_len == vp_n and vp_n > 0,
        'z3_g2_row_unsat': z3r['g2_row_covers_len_guard'] == 'unsat',
        'z3_g2_minus1_sat': z3r['g2_row_minus1_control'] == 'sat',
        'z3_g1_row_unsat': z3r['g1_row_covers_window_guard'] == 'unsat',
    }
    if gap666 == 0 and non_len_stock == 0:
        token = 'RT_G21_G2_LENGTH_RULE_HOLDS_FA_1630'
        fa = FA_G2
    else:
        token = 'RT_G21_STOCK_ACCEPTS_NONCANONICAL_FA_REVERTS_1728'
        fa = FA_G1
    checks['decision_consistent'] = (fa == FA_G2) == (gap666 == 0 and non_len_stock == 0)

    g2_sha = None
    if os.path.exists(G2_SRC):
        g2_sha = hashlib.sha256(open(G2_SRC, 'rb').read()).hexdigest()
    passed = sum(1 for x in checks.values() if x)
    out = {
        'gate': 'RT-G2.1',
        'target': 'SIT-BIP-0002 R6.6-G2 (T2553) FA 1728 -> 1630',
        'g2_source_sha256': g2_sha,
        'payments': n,
        'compressed_body_bytes': {'min': min(nbs), 'median': statistics.median(nbs), 'max': max(nbs)},
        'classes': cls,
        'gap666': gap666,
        'stock_accepts_outside_length_class': non_len_stock,
        'stock_accepted_length_offsets_from_minimal': sorted(stock_len_offsets),
        'lenient_spec_encodings_per_payment': {'min': min(lenient_per_payment), 'median': statistics.median(lenient_per_payment), 'max': max(lenient_per_payment)},
        'z3': z3r,
        'fa_row_wu': fa,
        'fe1_row_wu': 1817,
        'scope': 'Value-preserving re-encodings on one liboqs build (x86_64). Strict verifier is an independent Python reimplementation of E1 from the rule text; lenient twin omits canonical decode to price the malleability an implicit rule would allow. Guard timing (43.1 ns) is taken from G2, not re-timed. R6.5 physical arm64/apple_m/riscv64 reports remain outstanding.',
        'checks': checks,
        'checks_passed': passed,
        'checks_total': len(checks),
        'token': token,
        'runtime_s': round(time.time() - t0, 2),
    }
    print(json.dumps(out, indent=1))
    ok = passed == len(checks)
    print('%s: RT-G2.1 | %s | gap666=%d non_len_stock=%d | stock_len_offsets=%s | lenient_enc/payment median=%s | FA=%d FE=1817 | %d/%d checks' % (
        'PASS' if ok else 'FAIL', token, gap666, non_len_stock, sorted(stock_len_offsets),
        statistics.median(lenient_per_payment), fa, passed, len(checks)))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
