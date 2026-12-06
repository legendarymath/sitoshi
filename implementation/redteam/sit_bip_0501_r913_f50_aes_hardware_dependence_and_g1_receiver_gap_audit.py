#!/usr/bin/env python3
"""Red-Team SR1-F50 (SIT-BIP-0501 R9.13 / release gates G1 and G2).

Two questions about the frozen SR-1H debit D = 480,000 WU, both on the same
195,590-bit, 16-tree opening that Turn 1780 timed.

F50-a (G1, the 5.47x receiver gap). Turn 1780's receiver and Turn 1768's
receiver implement the same opening walk, yet F49 recorded ~111 ms against
~20.4 ms. Hypothesis: T1780 XORs rows through std::vector<unsigned char>
operator[]. A char store may alias the vector's own data pointer, so gcc must
reload it every byte and cannot vectorize the ~200 MB of row XORs per proof.
T1780 also re-selects the cipher on every leaf. This gate compiles T1780's
NATIVE source unchanged (A), then with only the XOR loop moved to
restrict-qualified raw pointers (B), then B plus a one-time cipher selection
(B2). Every variant must reproduce T1780's Python sender keys exactly, and
gcc -fopt-info-vec reports whether each XOR loop vectorized.

F50-b (G2, hosts without AES instructions). R9.10 mandates AES-128-CTR leaf
expansion: ~100 MB of keystream per proof. R9.13's sensitivity formula with
F48's measured rest leaves only ~1.033x prefix headroom at 480,000 WU.
Consumer node boards such as Cortex-A72 without the ARMv8 crypto extension
have no AES instructions. As a same-host proxy this gate reruns B2 with
OpenSSL's AES-NI path masked through OPENSSL_ia32cap: 'vpaes' (constant-time
SSSE3 AES, the technique OpenSSL also uses on ARMv8 without crypto
extensions) and 'table' (SSSE3 also masked, so hashing slows as well).
Honest block work P (Schnorr/ECDSA/SHA-256) uses no AES, so the measured
prefix ratio feeds R9.13's D(t) directly. The checks, transcript and reserve
terms are cited from F48 and are not re-timed under the masks.
Only verify_cmd counts. v0.9 is unaffected.
"""
import ctypes as ct
import hashlib
import json
import math
import os
import re
import statistics
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as Fr
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
T1780_PATH = ROOT / 'implementation' / 'consensus' / 'sr1h_quadratic_width_tree_frontier.py'
WIDTH, TREES = 195590, 16
ROW = (WIDTH + 7) // 8
LEAVES = TREES * 256 - TREES          # rows expanded per proof (hidden leaf skipped)
ROUNDS, TRIALS = 3, 5
FLAGS = ['-std=c++11', '-O3', '-msse2', '-fPIC', '-shared', '-Wno-deprecated-declarations']
# bit 57 = AES-NI, bit 33 = PCLMULQDQ, bit 41 = SSSE3 (first OPENSSL_ia32cap word)
MASKS = {'native': None, 'vpaes': '~0x200000200000000', 'table': '~0x200020200000000'}

# R9.13 / F48 constants
BLOCK_WU = 4_000_000
GRID_WU = 40_000
RATIO = Fr(6, 5)
P_MS = Fr(20977, 100)
D_FROZEN = 480_000
ENVELOPE = 393_859
PREFIX_MS = Fr('20.5023')
REST_MS = Fr('7.721') + Fr('0.2165') + Fr('1.0862')   # F48: checks + transcript + measured reserve
T1768_MS = 20.43     # T1768 195,590-bit SSE2 medians 20.409-20.445 ms (cited)
T1780_MS = 111.4     # T1780 195,590-bit 16-tree medians 111.17-111.85 ms (cited)

XOR_OLD = '        for (int i=0;i<stride;++i) { col[i]^=other[i]; total[i]^=other[i]; }'
XOR_NEW = ('        { Byte* __restrict c=col.data(); Byte* __restrict s=total.data(); const Byte* __restrict o=other.data();\n'
           '          for (int i=0;i<stride;++i) { c[i]^=o[i]; s[i]^=o[i]; } }')
INIT_OLD = '        if (!aes) throw std::runtime_error("AES context");'
INIT_NEW = ('        if (!aes || EVP_EncryptInit_ex(aes.get(),EVP_aes_128_ctr(),nullptr,nullptr,nullptr)!=1)'
            ' throw std::runtime_error("AES context");')
ROW_OLD = '        if (EVP_EncryptInit_ex(aes.get(),EVP_aes_128_ctr(),nullptr,seed,iv)!=1 ||'
ROW_NEW = '        if (EVP_EncryptInit_ex(aes.get(),nullptr,nullptr,seed,iv)!=1 ||'

VA, VB, VB2 = 'A_t1780_unchanged', 'B_restrict_xor', 'B2_restrict_xor_cipher_once'
MARKERS = {VA: 'col[i]^=other[i]', VB: 'c[i]^=o[i]', VB2: 'c[i]^=o[i]'}
CONFIGS = [(VA, 'native'), (VB, 'native'), (VB2, 'native'), (VB2, 'vpaes'), (VB2, 'table')]


def sha(b):
    return hashlib.sha256(b).digest()


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def sub(src, old, new):
    require(src.count(old) == 1, 'replacement anchor not unique/absent: ' + old.strip()[:60])
    return src.replace(old, new)


# ---------------------------------------------------------------- child side
def prg_bench(lib):
    P = ct.c_void_p
    lib.EVP_CIPHER_CTX_new.argtypes = []
    lib.EVP_CIPHER_CTX_new.restype = P
    lib.EVP_CIPHER_CTX_free.argtypes = [P]
    lib.EVP_CIPHER_CTX_free.restype = None
    lib.EVP_EncryptInit_ex.argtypes = [P] * 5
    lib.EVP_EncryptInit_ex.restype = ct.c_int
    lib.EVP_EncryptUpdate.argtypes = [P, P, ct.POINTER(ct.c_int), P, ct.c_int]
    lib.EVP_EncryptUpdate.restype = ct.c_int
    zeros = ct.create_string_buffer(ROW)
    buf = ct.create_string_buffer(ROW)
    n = ct.c_int()
    iv = bytes(16)
    res = {}
    for name, sym, klen, kat in (('aes128ctr', 'EVP_aes_128_ctr', 16, '66e94bd4ef8a2c3b884cfa59ca342b2e'),
                                 ('chacha20', 'EVP_chacha20', 32, '76b8e0ada0f13d90')):
        fn = getattr(lib, sym)
        fn.argtypes = []
        fn.restype = P
        ctx = lib.EVP_CIPHER_CTX_new()
        require(ctx and lib.EVP_EncryptInit_ex(ctx, fn(), None, None, None) == 1, name + ' init')
        require(lib.EVP_EncryptInit_ex(ctx, None, None, bytes(klen), iv) == 1 and
                lib.EVP_EncryptUpdate(ctx, buf, ct.byref(n), zeros, ROW) == 1 and n.value == ROW, name + ' KAT run')
        kat_ok = buf.raw[:len(kat) // 2].hex() == kat
        if name == 'aes128ctr':
            require(kat_ok, 'AES-128-CTR known answer failed')
        keys = [sha(b'prg' + i.to_bytes(4, 'little'))[:klen] for i in range(LEAVES)]

        def loop(length):
            t0 = time.thread_time_ns()
            for k in keys:
                if (lib.EVP_EncryptInit_ex(ctx, None, None, k, iv) != 1 or
                        lib.EVP_EncryptUpdate(ctx, buf, ct.byref(n), zeros, length) != 1):
                    raise RuntimeError(name + ' update')
            return time.thread_time_ns() - t0

        loop(16)
        full = min(loop(ROW) for _ in range(2))
        tiny = min(loop(16) for _ in range(2))
        lib.EVP_CIPHER_CTX_free(ctx)
        res[name] = {'kat_ok': kat_ok, 'full_ns': full, 'call_overhead_ns': tiny,
                     'net_ms_per_proof_volume': (full - tiny) / 1e6}
    return res


def child(argv):
    so, wire_p, stmt_p, keys_hex, core, trials, want_prg = argv
    core, trials = int(core), int(trials)
    os.sched_setaffinity(0, {core})
    require(os.sched_getaffinity(0) == {core}, 'child affinity')
    lib = ct.CDLL(so)
    run = lib.receive
    run.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_void_p, ct.c_int, ct.c_int, ct.c_void_p, ct.c_size_t]
    run.restype = ct.c_int
    wire = Path(wire_p).read_bytes()
    stmt = Path(stmt_p).read_bytes()
    want = bytes.fromhex(keys_hex)
    out = ct.create_string_buffer(WIDTH * 16)
    require(run(wire, len(wire), stmt, WIDTH, TREES, out, len(out)) == 0 and sha(out.raw) == want,
            'warm receiver / sender mismatch')
    for off in (4, len(wire) - 1):
        bad = bytearray(wire)
        bad[off] ^= 1
        require(run(bytes(bad), len(bad), stmt, WIDTH, TREES, out, len(out)) == 5, 'tamper not rejected at %d' % off)
    samples = []
    for _ in range(trials):
        ct.memset(out, 0, len(out))
        t0 = time.thread_time_ns()
        rc = run(wire, len(wire), stmt, WIDTH, TREES, out, len(out))
        el = time.thread_time_ns() - t0
        require(rc == 0 and sha(out.raw) == want, 'timed receiver / sender mismatch')
        samples.append(el)
    prg = prg_bench(lib) if want_prg == '1' else None
    print(json.dumps({'samples_ns': samples, 'prg': prg, 'ia32cap': os.environ.get('OPENSSL_ia32cap'), 'core': core}))


# --------------------------------------------------------------- parent side
def compile_variant(tmp, name, src):
    cpp, so, info = tmp / (name + '.cpp'), tmp / (name + '.so'), tmp / (name + '.vec')
    cpp.write_text(src, encoding='utf-8')
    subprocess.run(['g++', *FLAGS, '-fopt-info-vec-optimized=' + str(info), str(cpp), '-o', str(so), '-lcrypto'], check=True)
    lines = set()
    if info.exists():
        for ln in info.read_text(errors='replace').splitlines():
            m = re.search(r':(\d+):\d+: .*loop vectorized', ln)
            if m:
                lines.add(int(m.group(1)))
    xor_line = next(i + 1 for i, l in enumerate(src.splitlines()) if MARKERS[name] in l)
    return {'so': str(so), 'xor_line': xor_line, 'xor_loop_vectorized': xor_line in lines,
            'vectorized_lines': sorted(lines), 'native_sha256': sha(src.encode()).hex()}


def allow_ms(d):
    return RATIO * P_MS * d / BLOCK_WU


def debit(t_ms):
    dmin = math.ceil(t_ms * BLOCK_WU / (RATIO * P_MS))
    d = -(-dmin // GRID_WU) * GRID_WU
    d = max(d, ENVELOPE)
    return d if d <= BLOCK_WU else None


def mix_exceeds(d, t):
    import z3
    s = z3.Solver()
    n, w = z3.Int('n'), z3.Real('w')
    pq = z3.Q(P_MS.numerator, P_MS.denominator)
    tq = z3.Q(t.numerator, t.denominator)
    s.add(n >= 0, w >= 0, n * d + w <= BLOCK_WU)
    s.add(z3.ToReal(n) * tq + z3.Q(6, 5) * pq * w / BLOCK_WU > z3.Q(6, 5) * pq)
    return str(s.check())


def project(s):
    sf = Fr(s).limit_denominator(10 ** 6)
    t = PREFIX_MS * sf + REST_MS
    d = debit(t)
    frozen_n = BLOCK_WU // D_FROZEN
    frozen_block = (frozen_n * t + allow_ms(BLOCK_WU - frozen_n * D_FROZEN)) / P_MS
    return {'prefix_slowdown': round(float(sf), 4), 't_proof_ms': round(float(t), 4), 'd_of_t_wu': d,
            'proofs_per_block_at_d': (BLOCK_WU // d) if d else 0,
            'frozen_480k_full_block_over_P': round(float(frozen_block), 4),
            'z3_frozen_480k_mix_exceeds_1p2P': mix_exceeds(D_FROZEN, t),
            'z3_d_of_t_mix_exceeds_1p2P': mix_exceeds(d, t) if d else 'no_fit'}


def main():
    if len(sys.argv) > 1 and sys.argv[1] == '--child':
        child(sys.argv[2:])
        return
    T0 = time.time()
    require(sys.platform.startswith('linux'), 'Linux x86-64 required')
    import importlib.util
    spec = importlib.util.spec_from_file_location('t1780_receiver', T1780_PATH)
    t1780 = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(t1780)
    base = t1780.NATIVE
    srcs = {VA: base}
    srcs[VB] = sub(base, XOR_OLD, XOR_NEW)
    srcs[VB2] = sub(sub(srcs[VB], INIT_OLD, INIT_NEW), ROW_OLD, ROW_NEW)
    core = min(os.sched_getaffinity(0))
    openssl = subprocess.check_output(['openssl', 'version'], text=True).strip()
    compiler = subprocess.check_output(['g++', '--version'], text=True).splitlines()[0]

    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        built = {name: compile_variant(tmp, name, src) for name, src in srcs.items()}
        lib = ct.CDLL(built[VA]['so'])
        stmt, wire, oracle = t1780.build_fixture(lib, 0, WIDTH, TREES)
        require(len(wire) == 393780, 'T1768/T1780 control framing length')
        require(len(oracle) == WIDTH * 16, 'field-key count')
        (tmp / 'wire.bin').write_bytes(wire)
        (tmp / 'stmt.bin').write_bytes(stmt)
        keys_hex = sha(oracle).hex()
        raw = {v + '|' + m: {'samples_ns': [], 'prg': []} for v, m in CONFIGS}
        for r in range(ROUNDS):
            order = CONFIGS[r % len(CONFIGS):] + CONFIGS[:r % len(CONFIGS)]
            for v, m in order:
                env = {k: val for k, val in os.environ.items() if k != 'OPENSSL_ia32cap'}
                if MASKS[m]:
                    env['OPENSSL_ia32cap'] = MASKS[m]
                p = subprocess.run([sys.executable, str(Path(__file__).resolve()), '--child', built[v]['so'],
                                    str(tmp / 'wire.bin'), str(tmp / 'stmt.bin'), keys_hex, str(core), str(TRIALS),
                                    '1' if v == VB2 else '0'], env=env, capture_output=True, text=True, timeout=600)
                require(p.returncode == 0, 'child %s|%s failed: %s' % (v, m, p.stderr[-800:]))
                rec = json.loads(p.stdout.strip().splitlines()[-1])
                require(rec['ia32cap'] == MASKS[m], 'mask not delivered to child')
                raw[v + '|' + m]['samples_ns'] += rec['samples_ns']
                if rec['prg']:
                    raw[v + '|' + m]['prg'].append(rec['prg'])

    med = {k: statistics.median(x['samples_ns']) / 1e6 for k, x in raw.items()}
    prg = {}
    for m in ('native', 'vpaes', 'table'):
        lst = raw[VB2 + '|' + m]['prg']
        prg[m] = {c: round(statistics.median(e[c]['net_ms_per_proof_volume'] for e in lst), 3) for c in ('aes128ctr', 'chacha20')}
        prg[m]['chacha20_kat_ok'] = all(e['chacha20']['kat_ok'] for e in lst)
    aes_vp_ratio = prg['vpaes']['aes128ctr'] / prg['native']['aes128ctr']
    aes_tb_ratio = prg['table']['aes128ctr'] / prg['native']['aes128ctr']
    require(aes_vp_ratio >= 1.5, 'AES-NI mask ineffective (vpaes/native AES %.3f)' % aes_vp_ratio)

    a, b, b2 = med[VA + '|native'], med[VB + '|native'], med[VB2 + '|native']
    s_vp = med[VB2 + '|vpaes'] / b2
    s_tb = med[VB2 + '|table'] / b2
    base_row = project(1)
    require(base_row['d_of_t_wu'] == D_FROZEN and abs(base_row['t_proof_ms'] - 29.5261) < 1e-3, 'F48 baseline not reproduced')
    s_max = (allow_ms(D_FROZEN) - REST_MS) / PREFIX_MS
    vp_row, tb_row = project(s_vp), project(s_tb)

    g1_explained = (not built[VA]['xor_loop_vectorized']) and built[VB]['xor_loop_vectorized'] and a / b2 >= 3
    f50_open = s_vp > float(s_max)
    demands = []
    if g1_explained:
        demands.append('G1: the 5.47x gap is an implementation artifact (unvectorized char-aliased XOR). R9.13 must publish one reference receiver plus a timing vector; D may only be set from a receiver whose row-XOR and AES loops are verified vectorized/accelerated.')
    else:
        demands.append('G1: vectorization does not explain the T1780/T1768 gap on this run; the gap stays an open blocker.')
    if f50_open:
        demands.append('F50: frozen 480,000 WU assumes AES instructions. Without them (vpaes proxy) one proof costs %.2f ms, D(t)=%s WU, and a full frozen-debit block reaches %.3fx P. Either set D from the worst qualified non-AES host before activation (G2) or replace the leaf PRG with one that has no hardware cliff, measured on Cortex-A72.' % (vp_row['t_proof_ms'], vp_row['d_of_t_wu'], vp_row['frozen_480k_full_block_over_P']))
    demands.append('F36 stays open: no independent end-to-end payment verifier yet.')

    result = {
        'audit': 'SR1-F50 AES hardware dependence of the frozen SR-1H debit + G1 receiver gap',
        'fixture': {'width_bits': WIDTH, 'trees': TREES, 'wire_bytes': len(wire), 'keys_sha256': keys_hex,
                    'rows_expanded_per_proof': LEAVES, 'aes_bytes_per_proof': LEAVES * ROW},
        'variants': {k: {kk: vv for kk, vv in v.items() if kk != 'so'} for k, v in built.items()},
        'median_prefix_ms': {k: round(v, 4) for k, v in med.items()},
        'raw_thread_cpu_ns': {k: v['samples_ns'] for k, v in raw.items()},
        'g1': {'A_over_B2': round(a / b2, 3), 'A_over_B': round(a / b, 3), 'B_over_B2': round(b / b2, 3),
               'A_vs_cited_T1780': round(a / T1780_MS, 3), 'B2_vs_cited_T1768': round(b2 / T1768_MS, 3),
               'explained_by_vectorization': g1_explained},
        'prg_ms_per_proof_volume': prg,
        'aes_slowdown': {'vpaes_over_aesni': round(aes_vp_ratio, 3), 'table_over_aesni': round(aes_tb_ratio, 3)},
        'prefix_slowdown': {'vpaes': round(s_vp, 4), 'table': round(s_tb, 4),
                            'max_tolerated_by_480k': round(float(s_max), 4)},
        'r913_projection': {'aesni_f48': base_row, 'no_aesni_vpaes': vp_row, 'no_aesni_table': tb_row},
        'verdict': ('F50 OPEN: the frozen 480,000 WU debit does not cover hosts without AES instructions.' if f50_open
                    else 'F50 CLOSED on this proxy: masked-AES slowdown stays within 480,000 WU headroom.'),
        'demands': demands,
        'release_blockers_next': (['F50/G2 non-AES debit'] if f50_open else []) + ['F36 independent end-to-end verifier'],
        'vote': 'VETO',
        'env': {'pinned_cpu': core, 'openssl': openssl, 'compiler': compiler, 'flags': FLAGS,
                'masks': MASKS, 'rounds': ROUNDS, 'trials_per_child': TRIALS},
        'scope': 'Exact T1780 NATIVE source plus 1-2 line variants; same T1780 sender oracle. Masked OpenSSL on x86 is a proxy for AES-less ARM, not a measurement of one. Checks/transcript/reserve cited from F48, not re-timed under masks; P assumed AES-free. Prefix scaled from the R9.13 PREFIX constant by same-host ratios. No bitcoind; v0.9 unaffected.',
        'status': 'PASS',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(result, indent=1))
    print('PASS: F50 %s | prefix A %.2f B %.2f B2 %.2f ms (A/B2 %.2fx, vec A=%s B=%s) | no-AESNI s_vpaes %.3f s_table %.3f (max %.4f) | D_vpaes %s D_table %s | frozen block %.3fxP' % (
        'OPEN' if f50_open else 'CLOSED', a, b, b2, a / b2, built[VA]['xor_loop_vectorized'], built[VB]['xor_loop_vectorized'],
        s_vp, s_tb, float(s_max), vp_row['d_of_t_wu'], tb_row['d_of_t_wu'], vp_row['frozen_480k_full_block_over_P']))


if __name__ == '__main__':
    main()
