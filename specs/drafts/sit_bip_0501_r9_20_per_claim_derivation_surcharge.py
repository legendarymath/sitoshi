#!/usr/bin/env python3
# SIT-BIP-0501 R9.20: per-claim derivation surcharge U (answers Red-Team SR1-F51).
# 0 wire bytes. Adds U WU of charged weight per claim and per envelope chain step.
# D, tau, width, E, carrier class and the R9.17 envelope charge are unchanged.
import ctypes, ctypes.util, glob, hashlib, hmac, json, math, os, statistics, subprocess, sys, time
from fractions import Fraction as Fr
import z3

T0 = time.time()
P_MS = Fr('209.77')
HSTAR_MS = Fr('219.0685')
MAX_WU = 4000000
RHO_P = Fr(6, 5) * P_MS * 10**6 / MAX_WU
RHO_H = Fr(6, 5) * HSTAR_MS * 10**6 / MAX_WU
CLAIM_WU = 239
MAX_CLAIMS = 255
STD_CLAIMS = 23
D_WU = 1280000
T_ENV_NS = (Fr('27.7651') + Fr('63.12') - Fr('12.28')) * 10**6
ROWS = {'ML-DSA-44': (3256, Fr('5.6144')), 'Falcon-padded-512': (1446, Fr('25.5851')), 'SLH-DSA-SHA2-128s': (6721, Fr('65.715'))}

try:
    os.sched_setaffinity(0, {8})
    PINNED = 8
except Exception:
    PINNED = None

PP = 2**256 - 2**32 - 977
NN = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798, 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

def padd(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == b[0] and (a[1] + b[1]) % PP == 0:
        return None
    if a == b:
        l = 3 * a[0] * a[0] * pow(2 * a[1], -1, PP) % PP
    else:
        l = (b[1] - a[1]) * pow(b[0] - a[0], -1, PP) % PP
    x = (l * l - a[0] - b[0]) % PP
    return (x, (l * (a[0] - x) - a[1]) % PP)

def pmul(k, q):
    r = None
    while k:
        if k & 1:
            r = padd(r, q)
        q = padd(q, q)
        k >>= 1
    return r

def lift_x(x):
    y2 = (pow(x, 3, PP) + 7) % PP
    y = pow(y2, (PP + 1) // 4, PP)
    if y * y % PP != y2:
        raise ValueError('not on curve')
    return (x, y if y % 2 == 0 else PP - y)

def parse(b):
    q = lift_x(int.from_bytes(b[1:], 'big'))
    if (q[1] & 1) != (b[0] & 1):
        q = (q[0], PP - q[1])
    return q

def ser(q):
    return bytes([2 + (q[1] & 1)]) + q[0].to_bytes(32, 'big')

TAG = hashlib.sha256(b'TapTweak').digest()

def tagged(x):
    return hashlib.sha256(TAG + TAG + x).digest()

def ta_py(k33, t32):
    t = int.from_bytes(t32, 'big')
    if t >= NN:
        raise ValueError('tweak')
    q = padd(parse(k33), pmul(t, G))
    if q is None:
        raise ValueError('inf')
    return ser(q)

def make_claim(ta):
    # One R9.3-3 claim: public CKD (HMAC-SHA512 + tweak_add) then BIP-86 key-path taptweak.
    def claim(k33, cc, i):
        I = hmac.new(cc, k33 + i.to_bytes(4, 'big'), hashlib.sha512).digest()
        c = ta(k33, I[:32])
        x = c[1:]
        return ta(bytes([2]) + x, tagged(x))[1:]
    return claim

KPRIV = int.from_bytes(hashlib.sha256(b'sitoshi-r9.20-parent').digest(), 'big') % NN
K = ser(pmul(KPRIV, G))
CC = hashlib.sha256(b'sitoshi-r9.20-chaincode').digest()
INTERNAL = bytes.fromhex('cc8a4bc64d897bddc5fbc2f670f7a8ba0b386779106cf1223c6fc5d7cd6fc115')
OUTPUT = bytes.fromhex('a60869f0dbcf1dc659c9cecbaf8050135ea9e8cdc487053f1dc6880949dc684c')

def load_libsecp():
    cands = [ctypes.util.find_library('secp256k1')] + glob.glob('/usr/lib/**/libsecp256k1.so*', recursive=True) + glob.glob('/usr/local/lib/**/libsecp256k1.so*', recursive=True)
    for c in cands:
        if not c:
            continue
        try:
            lib = ctypes.CDLL(c)
            lib.secp256k1_context_create.restype = ctypes.c_void_p
            lib.secp256k1_context_create.argtypes = [ctypes.c_uint]
            ctx = lib.secp256k1_context_create(257)
            if not ctx:
                continue
            lib.secp256k1_ec_pubkey_parse.restype = ctypes.c_int
            lib.secp256k1_ec_pubkey_parse.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_size_t]
            lib.secp256k1_ec_pubkey_tweak_add.restype = ctypes.c_int
            lib.secp256k1_ec_pubkey_tweak_add.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p]
            lib.secp256k1_ec_pubkey_serialize.restype = ctypes.c_int
            lib.secp256k1_ec_pubkey_serialize.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.POINTER(ctypes.c_size_t), ctypes.c_char_p, ctypes.c_uint]
        except Exception:
            continue
        def ta(k33, t32, lib=lib, ctx=ctx):
            pk = ctypes.create_string_buffer(64)
            if lib.secp256k1_ec_pubkey_parse(ctx, pk, k33, 33) != 1:
                raise ValueError('parse')
            if lib.secp256k1_ec_pubkey_tweak_add(ctx, pk, t32) != 1:
                raise ValueError('tweak')
            out = ctypes.create_string_buffer(33)
            ol = ctypes.c_size_t(33)
            lib.secp256k1_ec_pubkey_serialize(ctx, out, ctypes.byref(ol), pk, 258)
            return out.raw[:33]
        return ta, c
    return None

def load_openssl():
    name = ctypes.util.find_library('crypto')
    if not name:
        return None
    L = ctypes.CDLL(name)
    vp = ctypes.c_void_p
    sigs = {'EC_GROUP_new_by_curve_name': (vp, [ctypes.c_int]), 'BN_CTX_new': (vp, []), 'EC_POINT_new': (vp, [vp]), 'EC_POINT_free': (None, [vp]),
            'EC_POINT_oct2point': (ctypes.c_int, [vp, vp, ctypes.c_char_p, ctypes.c_size_t, vp]),
            'EC_POINT_point2oct': (ctypes.c_size_t, [vp, vp, ctypes.c_int, ctypes.c_char_p, ctypes.c_size_t, vp]),
            'BN_bin2bn': (vp, [ctypes.c_char_p, ctypes.c_int, vp]), 'BN_free': (None, [vp]), 'BN_value_one': (vp, []),
            'EC_POINT_mul': (ctypes.c_int, [vp, vp, vp, vp, vp, vp])}
    for k, (r, a) in sigs.items():
        f = getattr(L, k)
        f.restype = r
        f.argtypes = a
    grp = L.EC_GROUP_new_by_curve_name(714)
    bctx = L.BN_CTX_new()
    if hasattr(L, 'EC_GROUP_precompute_mult'):
        try:
            L.EC_GROUP_precompute_mult.restype = ctypes.c_int
            L.EC_GROUP_precompute_mult.argtypes = [vp, vp]
            L.EC_GROUP_precompute_mult(grp, bctx)
        except Exception:
            pass
    one = L.BN_value_one()
    def ta(k33, t32):
        p = L.EC_POINT_new(grp)
        r = L.EC_POINT_new(grp)
        try:
            if L.EC_POINT_oct2point(grp, p, k33, 33, bctx) != 1:
                raise ValueError('oct2point')
            bn = L.BN_bin2bn(t32, 32, None)
            ok = L.EC_POINT_mul(grp, r, bn, p, one, bctx)
            L.BN_free(bn)
            if ok != 1:
                raise ValueError('mul')
            out = ctypes.create_string_buffer(33)
            if L.EC_POINT_point2oct(grp, r, 2, out, 33, bctx) != 33:
                raise ValueError('point2oct')
            return out.raw[:33]
        finally:
            L.EC_POINT_free(p)
            L.EC_POINT_free(r)
    return ta, name

backends = []
notes = []

def add_coincurve():
    import coincurve
    ver = getattr(coincurve, '__version__', '?')
    backends.append({'name': 'coincurve-libsecp256k1 ' + str(ver), 'reference': True, 'ta': lambda k, t: coincurve.PublicKey(k).add(t).format(compressed=True)})

try:
    add_coincurve()
except Exception as ex:
    notes.append('coincurve import: ' + type(ex).__name__)
try:
    ls = load_libsecp()
    if ls:
        backends.append({'name': 'ctypes-libsecp256k1 ' + ls[1], 'reference': True, 'ta': ls[0]})
except Exception as ex:
    notes.append('libsecp ctypes: ' + repr(ex)[:100])
if not any(b['reference'] for b in backends):
    tgt = '/tmp/sitoshi_r920_pydeps'
    try:
        subprocess.run([sys.executable, '-m', 'pip', 'install', '--quiet', '--disable-pip-version-check', '--timeout', '15', '--target', tgt, 'coincurve'], capture_output=True, text=True, timeout=100)
        sys.path.insert(0, tgt)
        add_coincurve()
        notes.append('coincurve installed to ' + tgt)
    except Exception as ex:
        notes.append('coincurve pip: ' + type(ex).__name__)
try:
    osl = load_openssl()
    if osl:
        backends.append({'name': 'openssl-libcrypto ' + osl[1], 'reference': False, 'ta': osl[0]})
except Exception as ex:
    notes.append('openssl: ' + repr(ex)[:100])
backends.append({'name': 'pure-python', 'reference': False, 'ta': ta_py})

def time_claims(claim, n, trials):
    claim(K, CC, 0)
    per = []
    for _ in range(trials):
        t0 = time.thread_time_ns()
        for i in range(n):
            claim(K, CC, i)
        per.append((time.thread_time_ns() - t0) / n)
    return statistics.median(per), per

fails = []
ref_claim = make_claim(ta_py)
expect = [ref_claim(K, CC, i) for i in range(16)]
bip86_py = ta_py(bytes([2]) + INTERNAL, tagged(INTERNAL))[1:] == OUTPUT
if not bip86_py:
    fails.append('pure-python BIP-86 vector mismatch')

timed = {}
for b in backends:
    claim = make_claim(b['ta'])
    try:
        kat = b['ta'](bytes([2]) + INTERNAL, tagged(INTERNAL))[1:] == OUTPUT
        match = all(claim(K, CC, i) == expect[i] for i in range(16))
    except Exception as ex:
        kat, match = False, False
        notes.append(b['name'] + ' error ' + repr(ex)[:100])
    if not (kat and match):
        notes.append(b['name'] + ' excluded: bip86=' + str(kat) + ' cross_check=' + str(match))
        continue
    n, trials = (16, 3) if b['name'] == 'pure-python' else (MAX_CLAIMS, 9)
    med, per = time_claims(claim, n, trials)
    u_b = max(0, math.ceil(Fr(math.ceil(med)) / RHO_P) - CLAIM_WU)
    timed[b['name']] = {'reference': b['reference'], 'claims_per_trial': n, 'trials': trials, 'median_claim_ns': round(med, 1), 'trial_claim_ns': [round(x, 1) for x in per], 'bip86_vector': kat, 'cross_check_16': match, 'U_wu': u_b}

if not timed:
    fails.append('no backend timed')
    print(json.dumps({'status': 'FAIL', 'fails': fails, 'notes': notes}, indent=1))
    sys.exit(1)

refs = [k for k in timed if timed[k]['reference']]
pool = refs if refs else list(timed)
priced = min(pool, key=lambda k: timed[k]['median_claim_ns'])
c_ns = Fr(math.ceil(timed[priced]['median_claim_ns']))
U = max(0, math.ceil(c_ns / RHO_P) - CLAIM_WU)
u_covers = c_ns <= (CLAIM_WU + U) * RHO_P
if not u_covers:
    fails.append('U does not cover c')

def cstar_us(n):
    return float((D_WU * RHO_P - T_ENV_NS + n * CLAIM_WU * RHO_P) / (n + 1) / 1000)

def charged(n, u):
    return D_WU + n * (CLAIM_WU + u) + u

def Q(fr):
    fr = Fr(fr)
    return z3.RealVal('%d/%d' % (fr.numerator, fr.denominator))

def exceeds(u, c, classes, bound_ns, max_claims=MAX_CLAIMS):
    s = z3.Solver()
    e, n, leg = z3.Ints('e n leg')
    rv = {k: z3.Int('r_' + k.replace('-', '_')) for k in classes}
    s.add(e >= 0, n >= e, n <= max_claims * e, leg >= 0)
    for v in rv.values():
        s.add(v >= 0)
    ch = D_WU * e + (CLAIM_WU + u) * n + u * e + leg + z3.Sum([ROWS[k][0] * rv[k] for k in classes] + [z3.IntVal(0)])
    work = Q(T_ENV_NS) * z3.ToReal(e) + Q(c) * z3.ToReal(n + e) + Q(RHO_P) * z3.ToReal(leg) + z3.Sum([Q(ROWS[k][0] * ROWS[k][1]) * z3.ToReal(rv[k]) for k in classes] + [z3.RealVal(0)])
    s.add(ch <= MAX_WU, work > Q(bound_ns))
    r = s.check()
    out = {'result': str(r)}
    if r == z3.sat:
        m = s.model()
        out['witness'] = {'envelopes': m[e].as_long(), 'claims': m[n].as_long(), 'legacy_wu': m[leg].as_long()}
    return out

B_P = Fr(6, 5) * P_MS * 10**6
B_H = Fr(6, 5) * HSTAR_MS * 10**6
lemmas = {
    'A_no_surcharge_exceeds_1p2P': exceeds(0, c_ns, [], B_P),
    'A23_no_surcharge_std_carriers_exceeds_1p2P': exceeds(0, c_ns, [], B_P, STD_CLAIMS),
    'B_with_U_exceeds_1p2P_ml_falcon_legacy': exceeds(U, c_ns, ['ML-DSA-44', 'Falcon-padded-512'], B_P),
    'C_with_U_exceeds_1p2Hstar_all_classes': exceeds(U, c_ns, list(ROWS), B_H),
}
if U > 0:
    lemmas['D_U_minus_1_exceeds_1p2P'] = exceeds(U - 1, c_ns, [], B_P)
if lemmas['B_with_U_exceeds_1p2P_ml_falcon_legacy']['result'] != 'unsat':
    fails.append('lemma B not unsat')
if lemmas['C_with_U_exceeds_1p2Hstar_all_classes']['result'] != 'unsat':
    fails.append('lemma C not unsat')

cap = {}
for n in (1, STD_CLAIMS, MAX_CLAIMS):
    cap['n=%d' % n] = {'charged_wu': charged(n, U), 'proofs_per_block': MAX_WU // charged(n, U), 'charged_wu_r917_only': charged(n, 0), 'proofs_per_block_r917_only': MAX_WU // charged(n, 0)}

status = 'PASS' if not fails else 'FAIL'
res = {
    'rule': 'SIT-BIP-0501 R9.20 per-claim derivation surcharge (answers SR1-F51)',
    'constants': {'P_ms': str(P_MS), 'Hstar_ms_W1': str(HSTAR_MS), 'rho_P_ns_per_wu': float(RHO_P), 'rho_H_ns_per_wu': float(RHO_H), 'D_wu': D_WU, 't_env_ms_R918': float(T_ENV_NS / 10**6), 'claim_raw_wu': CLAIM_WU},
    'allowance_per_claim_without_U_us': float(CLAIM_WU * RHO_P / 1000),
    'break_threshold_us': {'n=255': round(cstar_us(MAX_CLAIMS), 3), 'n=23': round(cstar_us(STD_CLAIMS), 3), 'n=1': round(cstar_us(1), 3)},
    'backends': timed,
    'priced_backend': priced,
    'priced_is_reference_libsecp256k1': priced in refs,
    'c_claim_ns': int(c_ns),
    'U_wu': U,
    'u_covers_c': u_covers,
    'capacity': cap,
    'lemmas': lemmas,
    'rule_text': {
        'R9.20-a': 'W_charged = W_tx + p*(max(E,D)-E) + U*(N_claims + 1). The +1 prices the shared account chain step once per envelope.',
        'R9.20-b': 'U = max(0, ceil(c_hat*4,000,000/(1.2*P)) - 239), c_hat = per-claim CKDpub + BIP-86 taptweak CPU on host h divided by s_h (R9.19-b normalization). U = max over qualified hosts.',
        'R9.20-c': 'Reference receiver backend is libsecp256k1 (as vendored by Bitcoin Core). Until T-120 shards arrive, U is this host value; if no libsecp256k1 backend is available, the fastest verified fallback sets U, which can only overcharge.',
        'R9.20-d': 'U is block space paid to miners, not a burn. Raw claim weight (239 WU), relay vsize and the <=23-claim carrier class are unchanged.',
        'unchanged': 'tau=16, width 225,601, E=453,891 B, ChaCha12 leaf PRG, D=1,280,000 WU floor (R9.18/R9.19), W1 H* anchor.'
    },
    'gates': ['T-120: per-claim timing with libsecp256k1 plus R9.19 kernels on ARM64/Apple/RISC-V; U = max over hosts', 'G4 full receiver at n=255 claims cross-checks U*(n+1) + D', 'F36 independent end-to-end verifier still open'],
    'env': {'pinned_cpu': PINNED, 'python': sys.version.split()[0], 'z3': z3.get_version_string()},
    'notes': notes,
    'scope': 'Per-claim CPU via Python bindings on one pinned core (call overhead included, which overstates c and so overcharges). PQ densities are W1 constants. Attacker-favourable model: an envelope is charged exactly D. No bitcoind. v0.9 unaffected.',
    'fails': fails,
    'status': status,
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(res, indent=1))
print('%s: R9.20 U=%d WU from %s (c=%.2f us) | c* n255 %.2f us n23 %.2f us | A %s | B %s | C %s' % (status, U, priced, float(c_ns) / 1000, cstar_us(MAX_CLAIMS), cstar_us(STD_CLAIMS), lemmas['A_no_surcharge_exceeds_1p2P']['result'], lemmas['B_with_U_exceeds_1p2P_ml_falcon_legacy']['result'], lemmas['C_with_U_exceeds_1p2Hstar_all_classes']['result']))
sys.exit(0 if status == 'PASS' else 1)
