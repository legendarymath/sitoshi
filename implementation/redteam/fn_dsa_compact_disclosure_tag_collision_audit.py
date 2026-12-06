#!/usr/bin/env python3
"""Red-Team FN-1: Falcon compact-disclosure codecs collide on format tag 0xa1.

Three research codecs serialize a Falcon-padded-512 public key as 871 bytes
(1 tag byte + 870 payload bytes), and all three use tag 0xa1:
  G  grouped radix-q        implementation/formal/release_falcon_grouped_disclosure_z3.py (Turn 1379)
  T  ternary (+grouped fb)  implementation/formal/release_falcon_ternary_disclosure_z3.py (Turn 1388)
  P  trit planes            implementation/crypto/falcon_disclosure_trit_planes.c       (Turn 1390)
The key commitment covers the RESTORED 897-byte key. If two nodes decode the
same witness bytes with different codecs, they restore different keys, and
one of them rejects the spend: a consensus split.

This audit compiles each author's own native decoder (unmodified source),
uses each author's own encoder, and measures:
  * the cross-decode matrix over honest wires (reject / same key / different valid key)
  * real-signature split cases (the signature verifies under one node, fails under another)
  * malleability inside each codec (bit flips, random wires, re-encode identity)
  * a fix model: one codec per tag
Run from any directory. The single JSON report goes to the original stdout;
per-stage timings go to stderr.
"""
import ctypes
import hashlib
import importlib.util
import json
import os
import random
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
P_SRC = ROOT / 'implementation/crypto/falcon_disclosure_trit_planes.c'
G_PY = ROOT / 'implementation/formal/release_falcon_grouped_disclosure_z3.py'
T_PY = ROOT / 'implementation/formal/release_falcon_ternary_disclosure_z3.py'
Q, N, RAW, SHORT, TAG = 12289, 512, 897, 871, 0xa1
ALG = 'Falcon-padded-512'
REAL_KEYS, SYNTH_KEYS, EXC_PER_M, FLIP_KEYS, RANDOM_WIRES = 64, 2048, 32, 8, 20000
Z3_TIMEOUT_MS = 60000
LINK = ['-I/usr/local/include', '-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib']
_T0 = time.monotonic()


def stage(name):
    sys.stderr.write('[rt-fn1 %7.2fs] %s\n' % (time.monotonic() - _T0, name))
    sys.stderr.flush()


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL ' + msg)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def coeffs(pk):
    v = int.from_bytes(pk[1:], 'big')
    return [(v >> (14 * (511 - i))) & 16383 for i in range(N)]


def valid_key(pk):
    return pk is not None and len(pk) == RAW and pk[0] == 9 and max(coeffs(pk)) < Q


def ordinary(d):
    v = 0
    for x in d:
        v = (v << 14) | x
    return b'\x09' + v.to_bytes(896, 'big')


def synth_digits(seed):
    out, ctr = [], 0
    while len(out) < N:
        h = hashlib.sha256(b'Sitoshi-RT-FN1-%d-%d' % (seed, ctr)).digest()
        ctr += 1
        for j in range(0, 32, 2):
            v = int.from_bytes(h[j:j + 2], 'little') & 0x3fff
            if v < Q and len(out) < N:
                out.append(v)
    return out


def build_native(tmp, T, G):
    tn = T.bind(tmp)
    gsrc, glib_path = tmp / 'grouped.cpp', tmp / 'grouped.so'
    gsrc.write_text(G.NATIVE, encoding='utf-8')
    subprocess.run(['g++', '-std=c++17', '-O2', '-fPIC', '-shared', str(gsrc), '-o', str(glib_path)] + LINK + ['-loqs', '-pthread'], check=True)
    glib = ctypes.CDLL(str(glib_path))
    glib.unpack.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_void_p]
    glib.unpack.restype = ctypes.c_int
    psrc, plib_path = tmp / 'planes.c', tmp / 'planes.so'
    psrc.write_text('#define main falcon_trit_planes_unused_main\n'
                    '#include "%s"\n#undef main\n'
                    'int p_decode(const uint8_t *in, size_t len, uint8_t *raw) { return decode(in, len, raw); }\n'
                    'size_t p_encode(const uint8_t *raw, uint8_t *out) { return encode(raw, out); }\n' % P_SRC, encoding='utf-8')
    subprocess.run(['gcc', '-O2', '-fPIC', '-shared', str(psrc), '-o', str(plib_path)] + LINK + ['-loqs', '-lcrypto', '-pthread'], check=True)
    plib = ctypes.CDLL(str(plib_path))
    plib.p_decode.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_void_p]
    plib.p_decode.restype = ctypes.c_int
    plib.p_encode.argtypes = [ctypes.c_char_p, ctypes.c_void_p]
    plib.p_encode.restype = ctypes.c_size_t
    return tn, glib, plib


def z3_checks(z3):
    """Both claims stated in linear integer arithmetic with explicit quotient/remainder
    witnesses (no div/mod terms), which Z3's LIA core decides immediately."""
    res = {}

    # Claim 1 (expected sat): a 46-bit T window value x < 3^29 whose low 27 bits l
    # are also a legal P rank (< 3^17), yet x mod 3 != l mod 3, so T and P both
    # accept the window but disagree on trit 0.
    x, h, l, a, r, b, s = z3.Ints('x h l a r b s')
    sv = z3.Solver()
    sv.set(timeout=Z3_TIMEOUT_MS)
    sv.add(x >= 0, x < 3 ** 29,
           x == 2 ** 27 * h + l, h >= 0, l >= 0, l < 2 ** 27,
           l < 3 ** 17,
           x == 3 * a + r, a >= 0, r >= 0, r < 3,
           l == 3 * b + s, b >= 0, s >= 0, s < 3,
           r != s)
    res['p_and_t_both_accept_window_but_disagree_on_trit0'] = str(sv.check())

    # Claim 2 (expected unsat): two distinct P group ranks x1 != x2, both < 3^17,
    # with identical 17 trits.  Trit j of x is (x / 3^j) % 3; we name the quotient
    # chain u_j = x / 3^j explicitly: u_0 = x, u_j = 3*u_{j+1} + t_j, 0 <= t_j < 3,
    # and x < 3^17 iff u_17 = 0.
    sv = z3.Solver()
    sv.set(timeout=Z3_TIMEOUT_MS)
    ranks = []
    trits = []
    for side in (1, 2):
        u = [z3.Int('u%d_%d' % (side, j)) for j in range(18)]
        t = [z3.Int('t%d_%d' % (side, j)) for j in range(17)]
        sv.add(u[0] >= 0, u[0] < 3 ** 17, u[17] == 0)
        for j in range(17):
            sv.add(u[j] == 3 * u[j + 1] + t[j], u[j + 1] >= 0, t[j] >= 0, t[j] < 3)
        ranks.append(u[0])
        trits.append(t)
    sv.add(ranks[0] != ranks[1])
    for j in range(17):
        sv.add(trits[0][j] == trits[1][j])
    res['p_group_rank_two_preimages_same_trits'] = str(sv.check())
    return res


def main():
    report_fd = os.fdopen(os.dup(1), 'w')
    os.dup2(2, 1)
    stage('import')
    import oqs
    import z3
    T = load(T_PY, 'rt_fn1_ternary')
    G = load(G_PY, 'rt_fn1_grouped')
    tmp = Path(tempfile.mkdtemp(prefix='rt_fn1_'))
    stage('compile native decoders')
    tn, glib, plib = build_native(tmp, T, G)

    def dec_P(w):
        out = ctypes.create_string_buffer(RAW)
        return out.raw if plib.p_decode(w, len(w), out) else None

    def dec_G(w):
        out = ctypes.create_string_buffer(RAW)
        return out.raw if glib.unpack(w, len(w), out) else None

    def dec_T(w):
        return T.decoded(tn, 2, w)

    def enc_P(raw):
        out = ctypes.create_string_buffer(RAW)
        n = plib.p_encode(raw, out)
        require(n in (SHORT, RAW), 'P encode length')
        return out.raw[:n]

    def enc_T(raw):
        return T.encodings(T.coefficients(raw))[1]

    def enc_G(raw):
        return G.reference_encode(raw)

    codecs = {'P_trit_planes_T1390': (enc_P, dec_P), 'T_ternary_T1388': (enc_T, dec_T), 'G_grouped_T1379': (enc_G, dec_G)}
    names = list(codecs)

    # Key panel
    stage('key panel')
    signers, real = [], []
    for i in range(REAL_KEYS):
        s = oqs.Signature(ALG)
        pk = bytes(s.generate_keypair())
        require(len(pk) == RAW and valid_key(pk), 'real Falcon key format')
        signers.append(s)
        real.append(pk)
    synth = [ordinary(synth_digits(i)) for i in range(SYNTH_KEYS)]
    exc = []
    for m in range(1, 5):
        for k in range(EXC_PER_M):
            d = synth_digits(1_000_000 + 100 * m + k)
            for v in range(Q - 4, Q):
                d = [0 if x == v else x for x in d]
            for j in range(m):
                d[(7 * k + 61 * j) % N] = Q - 1 - j
            exc.append((m, ordinary(d)))
    panel = [('real', pk) for pk in real] + [('synthetic', pk) for pk in synth] + [('exceptional_m%d' % m, pk) for m, pk in exc]

    # Same layout, opposite tags: T's 0xa0 grouped payload vs G's 0xa1 payload
    inverted = sum(T.encodings(T.coefficients(pk))[0][1:] == enc_G(pk)[1:] for pk in real)

    # Cross-decode matrix
    stage('cross-decode matrix')
    matrix = {f'{s}->{d}': {'reject': 0, 'same_key': 0, 'different_valid_key': 0, 'source_raw_fallback': 0} for s in names for d in names if s != d}
    by_class = {}
    p_selector = [0] * 5
    wires = []
    tag_sets = {n: set() for n in names}
    for cls, pk in panel:
        w = {}
        for n in names:
            enc, dec = codecs[n]
            w[n] = enc(pk)
            require(dec(w[n]) == pk, f'{n} self round-trip ({cls})')
            if len(w[n]) == SHORT:
                tag_sets[n].add(w[n][0])
        pw = w[names[0]]
        p_selector[4 if len(pw) == RAW else pw[-1] >> 6] += 1
        wires.append((cls, pk, w))
        for s in names:
            for d in names:
                if s == d:
                    continue
                cell = matrix[f'{s}->{d}']
                if len(w[s]) != SHORT:
                    cell['source_raw_fallback'] += 1
                    continue
                r = codecs[d][1](w[s])
                if r is None:
                    cell['reject'] += 1
                elif r == pk:
                    cell['same_key'] += 1
                else:
                    require(valid_key(r), 'cross-decoded key out of field')
                    cell['different_valid_key'] += 1
                    by_class.setdefault(cls, {})
                    by_class[cls][f'{s}->{d}'] = by_class[cls].get(f'{s}->{d}', 0) + 1
    tag_bytes = {n: ['0x%02x' % t for t in sorted(tag_sets[n])] for n in names}
    honest_short = {f'{s}->{d}': sum(1 for _, _, w in wires if len(w[s]) == SHORT) for s in names for d in names if s != d}
    divergence_rate = {k: round(v['different_valid_key'] / max(1, honest_short[k]), 4) for k, v in matrix.items()}

    # Real-signature split: same witness bytes, the funded key verifies on the source-codec node and a different key fails on the other
    stage('real-signature split')
    split_cases, wrong_key_verifies, example = 0, 0, None
    v = oqs.Signature(ALG)
    for i, pk in enumerate(real):
        msg = hashlib.sha256(b'Sitoshi RT-FN1 payment %d' % i).digest()
        sig = bytes(signers[i].sign(msg))
        require(v.verify(msg, sig, pk), 'honest signature')
        w = wires[i][2]
        for s in names:
            for d in names:
                if s == d or len(w[s]) != SHORT:
                    continue
                r = codecs[d][1](w[s])
                if r is not None and r != pk:
                    ok_wrong = v.verify(msg, sig, r)
                    wrong_key_verifies += int(bool(ok_wrong))
                    if not ok_wrong:
                        split_cases += 1
                        if example is None:
                            example = {'real_key_index': i, 'source': s, 'other_node': d, 'wire_sha256': hashlib.sha256(w[s]).hexdigest(), 'funded_key_sha256': hashlib.sha256(pk).hexdigest(), 'other_node_key_sha256': hashlib.sha256(r).hexdigest(), 'source_node_verifies': True, 'other_node_verifies': False}

    # Within-codec malleability: bit flips on honest wires
    stage('bit flips')
    flips = {}
    for n in names:
        enc, dec = codecs[n]
        st = {'flips': 0, 'reject': 0, 'same_key_malleable': 0, 'different_key': 0}
        for pk in real[:FLIP_KEYS]:
            w = enc(pk)
            if len(w) != SHORT:
                continue
            for bit in range(SHORT * 8):
                b = bytearray(w)
                b[bit // 8] ^= 1 << (bit % 8)
                r = dec(bytes(b))
                st['flips'] += 1
                if r is None:
                    st['reject'] += 1
                elif r == pk:
                    st['same_key_malleable'] += 1
                else:
                    st['different_key'] += 1
        flips[n] = st

    # Random 0xa1 wires: acceptance, re-encode identity, multi-codec acceptance
    stage('random wires')
    rng = random.Random(0x5171)
    rand = {n: {'accepted': 0, 'reencode_mismatch': 0} for n in names}
    multi = {'accepted_by_2plus': 0, 'accepted_by_2plus_distinct_keys': 0, 'accepted_by_all_3': 0}
    for _ in range(RANDOM_WIRES):
        w = bytes([TAG]) + rng.getrandbits(870 * 8).to_bytes(870, 'little')
        got = {}
        for n in names:
            enc, dec = codecs[n]
            r = dec(w)
            if r is not None:
                require(valid_key(r), f'{n} random decode out of field')
                rand[n]['accepted'] += 1
                if enc(r) != w:
                    rand[n]['reencode_mismatch'] += 1
                got[n] = r
        if len(got) >= 2:
            multi['accepted_by_2plus'] += 1
            if len(set(got.values())) >= 2:
                multi['accepted_by_2plus_distinct_keys'] += 1
        if len(got) == 3:
            multi['accepted_by_all_3'] += 1

    # Fix model R6.21.2: one codec per tag. Old node {0xa1: P}; new node also learns 0xa2 = T and 0xa3 = G.
    stage('fix model')
    old_table = {0xa1: dec_P}
    new_table = {0xa1: dec_P, 0xa2: lambda x: dec_T(b'\xa1' + x[1:]), 0xa3: lambda x: dec_G(b'\xa1' + x[1:])}
    retag = {names[0]: 0xa1, names[1]: 0xa2, names[2]: 0xa3}

    def dispatch(table, x):
        f = table.get(x[0]) if len(x) == SHORT else None
        return f(x) if f else None
    fix = {'honest_wires': 0, 'same_key_both_nodes': 0, 'old_node_rejects_unknown_tag': 0, 'different_keys': 0}
    for _, pk, w in wires:
        for n in names:
            if len(w[n]) != SHORT:
                continue
            x = bytes([retag[n]]) + w[n][1:]
            a, b = dispatch(old_table, x), dispatch(new_table, x)
            fix['honest_wires'] += 1
            require(b == pk, 'fix: new node restores funded key')
            if a is None:
                fix['old_node_rejects_unknown_tag'] += 1
            elif a == b:
                fix['same_key_both_nodes'] += 1
            else:
                fix['different_keys'] += 1

    stage('z3')
    zres = z3_checks(z3)
    z_expected = {'p_and_t_both_accept_window_but_disagree_on_trit0': 'sat', 'p_group_rank_two_preimages_same_trits': 'unsat'}
    require(zres == z_expected, f'z3 {zres}')
    require(wrong_key_verifies == 0, 'a signature verified under a different restored key')
    require(all(v['same_key_malleable'] == 0 for v in flips.values()), 'within-codec bit-flip malleability')
    require(all(v['reencode_mismatch'] == 0 for v in rand.values()), 'within-codec non-canonical acceptance')
    require(fix['different_keys'] == 0, 'fix model still diverges')

    total_div = sum(v['different_valid_key'] for v in matrix.values())
    p_present = 1 - (1 - 1 / Q) ** N
    shared_tag = all(tag_bytes[n] == ['0x%02x' % TAG] for n in names)
    if shared_tag and (total_div > 0 or split_cases > 0 or multi['accepted_by_2plus_distinct_keys'] > 0):
        verdict = ('VETO: all three codecs emit tag 0x%02x; honest wires cross-decode to a different valid key '
                   '%d times, %d real-signature splits, %d random wires accepted by 2+ codecs as distinct keys. '
                   'Assign one codec per tag (fix model: %d/%d honest wires restore the same key or are rejected as unknown tag by old nodes, 0 divergent).'
                   % (TAG, total_div, split_cases, multi['accepted_by_2plus_distinct_keys'], fix['same_key_both_nodes'] + fix['old_node_rejects_unknown_tag'], fix['honest_wires']))
    elif shared_tag:
        verdict = 'SHARED TAG, NO MEASURED DIVERGENCE: codecs share tag 0x%02x but no cross-decode produced a different valid key in this panel; still assign one codec per tag.' % TAG
    else:
        verdict = 'NO TAG COLLISION in emitted short wires: %s' % json.dumps(tag_bytes)

    report = {
        'finding': 'FN-1 (fn-dsa-512 compact disclosure)',
        'targets': [str(G_PY.relative_to(ROOT)), str(T_PY.relative_to(ROOT)), str(P_SRC.relative_to(ROOT))],
        'tag_bytes_emitted_by_codec': tag_bytes,
        'grouped_layout_tag_inversion': {'T1388_tag_0xa0_payload_equals_T1379_tag_0xa1_payload_of_real_keys': inverted, 'real_keys': REAL_KEYS},
        'panel': {'real_liboqs_keys': REAL_KEYS, 'synthetic_uniform_keys': SYNTH_KEYS, 'exceptional_keys': 4 * EXC_PER_M},
        'cross_decode_matrix': matrix,
        'cross_divergence_rate_of_honest_short_wires': divergence_rate,
        'cross_divergence_by_key_class': by_class,
        'total_cross_divergences': total_div,
        'real_signature_split': {'split_cases': split_cases, 'signature_verifies_under_wrong_key': wrong_key_verifies, 'example': example},
        'within_codec_bit_flips': flips,
        'within_codec_random_wires': {'wires': RANDOM_WIRES, 'per_codec': rand, 'multi_codec': multi},
        'p_selector_distribution': {'m0': p_selector[0], 'm1': p_selector[1], 'm2': p_selector[2], 'm3': p_selector[3], 'raw_fallback': p_selector[4]},
        'uniform_key_has_q_minus_1_probability': round(p_present, 6),
        'fix_model_one_codec_per_tag': fix,
        'z3': zres,
        'z3_timeout_ms': Z3_TIMEOUT_MS,
        'elapsed_s': round(time.monotonic() - _T0, 2),
        'verdict': verdict,
    }
    stage('done')
    json.dump(report, report_fd, indent=2, sort_keys=True)
    report_fd.write('\n')
    report_fd.flush()


if __name__ == '__main__':
    main()
