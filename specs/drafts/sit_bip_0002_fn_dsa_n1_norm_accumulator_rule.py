"""SIT-BIP-0002 / SIT-BIP-0304 FN-DSA verify conformance rule N1: norm-accumulator width.

Falcon-512 verification in consensus is integer-only: decode s2, c = HashToPoint(nonce||msg),
s1 = c - s2*h in Z_q[X]/(X^512+1), accept iff ||s1||^2 + ||s2||^2 <= 34,034,726.

For a forged (junk) witness s1 is close to uniform mod q, so E||s1||^2 = 512*(q^2-1)/12 =
6,443,499,520, almost exactly 1.5 * 2^32 (1.500244 x 2^32). A verifier that keeps the squared
norm in a wrapping signed 32-bit accumulator sees that value land near -2^31 about half of the
time, and a negative value passes the '<= bound' test.

Rule N1 (0 consensus bytes; conformance only):
  N1-1  The consensus verify path is integer-only. Checked statically (AST) and at runtime
        (type trace) on the independent stdlib verifier
        implementation/crypto/falcon_archive_independent_replay.py.
  N1-2  The squared-norm accumulator MUST be exact to at least 2^35 (every reachable norm is
        < 2^35) or saturate / early-reject as the Falcon reference does. int32 and uint32
        wrap-around accumulators do not conform.
  N1-3  Conformance vectors: junk Falcon-padded-512 witnesses that a signed-int32
        accumulator accepts. Every conforming verifier (liboqs, the stdlib replay) must
        reject all of them. Print them with --emit-vectors.

Scope: this is a rule for alternative node implementations. liboqs is expected to reject
every vector, and the script checks that it does.
"""
import ast
import hashlib
import importlib.util
import json
import os
import subprocess
import sys
import time
from pathlib import Path

import numpy as np
import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
VERIFIER = ROOT / 'implementation/crypto/falcon_archive_independent_replay.py'
R1_AUDIT = ROOT / 'implementation/redteam/fn_dsa_512_r1_keyed_signing_timing_audit.py'
PROFILE = 'Falcon-padded-512'
N, Q, NORM_BOUND = 512, 12289, 34034726
SIG_BYTES, NONCE_BYTES = 666, 40
TRIALS = int(os.environ.get('N1_TRIALS', '2000'))
LIBOQS_CHECK = 64
REPLAY_CHECK = 12
EXACT_CHECK = 3
S2_SPREAD = 40
INT32_RATE_BAND = (0.40, 0.60)
S1_MEAN_TOL = 0.01
VERIFY_PATH = ('verify', 'public_polynomial', 'signature_polynomial', 'hash_to_point', 'take', '__init__')
FLOAT_CALLS = {'float', 'complex', 'sqrt', 'exp', 'log', 'fsum', 'round'}
FLOAT_MODULES = {'math', 'cmath', 'numpy', 'np', 'decimal', 'fractions', 'statistics'}
VERIFY_CMD = 'python3 specs/drafts/sit_bip_0002_fn_dsa_n1_norm_accumulator_rule.py'


def log(msg):
    print(f'[n1-fndsa {time.time() - T0:6.2f}s] {msg}', flush=True)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


# ---------------------------------------------------------------- N1-1 static
def static_scan():
    tree = ast.parse(VERIFIER.read_text())
    mods = set()
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            mods |= {a.name.split('.')[0] for a in n.names}
        elif isinstance(n, ast.ImportFrom) and n.module:
            mods.add(n.module.split('.')[0])
    found = {}
    for n in ast.walk(tree):
        if isinstance(n, ast.FunctionDef) and n.name in VERIFY_PATH:
            found[n.name] = n
    hits = []
    for name, fn in found.items():
        for n in ast.walk(fn):
            if isinstance(n, ast.Constant) and isinstance(n.value, (float, complex)):
                hits.append(f'{name}:{n.lineno}:float-literal')
            elif isinstance(n, (ast.BinOp, ast.AugAssign)) and isinstance(n.op, ast.Div):
                hits.append(f'{name}:{n.lineno}:true-division')
            elif isinstance(n, ast.Call):
                f = n.func
                fname = f.id if isinstance(f, ast.Name) else (f.attr if isinstance(f, ast.Attribute) else None)
                if fname in FLOAT_CALLS:
                    hits.append(f'{name}:{n.lineno}:call-{fname}')
            elif isinstance(n, ast.Name) and n.id in FLOAT_MODULES:
                hits.append(f'{name}:{n.lineno}:module-{n.id}')
            elif isinstance(n, (ast.Import, ast.ImportFrom)):
                hits.append(f'{name}:{n.lineno}:local-import')
    consts = {}
    for n in tree.body:
        if (isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name)
                and isinstance(n.value, ast.Constant)):
            consts[n.targets[0].id] = n.value.value
    cap = False
    if 'signature_polynomial' in found:
        for c in ast.walk(found['signature_polynomial']):
            if isinstance(c, ast.Compare) and any(isinstance(x, ast.Constant) and x.value == 2047 for x in c.comparators):
                cap = True
    return dict(sha256=sha(VERIFIER), functions_found=sorted(found), float_hits=hits,
                module_imports=sorted(mods), float_modules_imported=sorted(mods & FLOAT_MODULES),
                constants={k: consts.get(k) for k in ('N', 'Q', 'NORM_BOUND')}, s2_cap_2047=cap)


def load_verifier():
    spec = importlib.util.spec_from_file_location('falcon_replay_n1', str(VERIFIER))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def run_replay():
    p = subprocess.run([sys.executable, str(VERIFIER)], cwd=str(ROOT), capture_output=True, text=True, timeout=200)
    lines = [l for l in p.stdout.splitlines() if l.strip().startswith('{')]
    res = json.loads(lines[-1]) if lines else {}
    return dict(rc=p.returncode, result=res.get('result'), verified_originals=res.get('verified_originals'),
                rejected_controls=res.get('rejected_controls'),
                padded_widths=(res.get('signature_bytes') or {}).get(PROFILE))


# ---------------------------------------------------------------- N1-1 runtime
def has_float(v):
    if isinstance(v, (float, complex)):
        return True
    if isinstance(v, (list, tuple)):
        return any(isinstance(x, (float, complex)) for x in v)
    return False


def traced_verify(mod, record):
    target = str(VERIFIER.resolve())
    seen = {'returns': 0, 'float_values': []}

    def prof(frame, event, arg):
        if event != 'return':
            return
        code = frame.f_code
        if code.co_name not in VERIFY_PATH:
            return
        try:
            if str(Path(code.co_filename).resolve()) != target:
                return
        except OSError:
            return
        seen['returns'] += 1
        if has_float(arg):
            seen['float_values'].append(f'{code.co_name}:return')
        for k, v in frame.f_locals.items():
            if has_float(v):
                seen['float_values'].append(f'{code.co_name}:{k}')

    sys.setprofile(prof)
    try:
        ok = mod.verify(record)
    finally:
        sys.setprofile(None)
    return ok, seen


# ---------------------------------------------------------------- encoding / norms
def encode_sig(nonce, s2):
    bits = []
    for x in s2:
        x = int(x)
        m = abs(x)
        if m > 2047:
            raise ValueError('coefficient too large')
        bits.append(1 if x < 0 else 0)
        low = m & 127
        bits.extend((low >> (6 - i)) & 1 for i in range(7))
        bits.extend([0] * (m >> 7))
        bits.append(1)
    while len(bits) % 8:
        bits.append(0)
    body = bytearray()
    for i in range(0, len(bits), 8):
        v = 0
        for b in bits[i:i + 8]:
            v = (v << 1) | b
        body.append(v)
    sig = bytes([0x39]) + nonce + bytes(body)
    if len(sig) > SIG_BYTES:
        raise ValueError('witness exceeds 666 bytes')
    return sig + bytes(SIG_BYTES - len(sig))


def np_norms(h_np, c, s2):
    s2n = np.asarray(s2, dtype=np.int64)
    prod = np.convolve(s2n, h_np)
    t = prod[:N].copy()
    t[:N - 1] -= prod[N:]
    s1 = (np.asarray(c, dtype=np.int64) - t) % Q
    s1 = np.where(s1 > Q // 2, s1 - Q, s1)
    return int((s2n * s2n).sum()), int((s1 * s1).sum())


def exact_norm(h, s2, c):
    product = [0] * (2 * N)
    for j, a in enumerate(s2):
        if a:
            for k, b in enumerate(h):
                product[j + k] += a * b
    norm = sum(v * v for v in s2)
    for i, p in enumerate(c):
        s1 = (p - product[i] + product[i + N]) % Q
        if s1 > Q // 2:
            s1 -= Q
        norm += s1 * s1
    return norm


def acc_int32(norm):
    w = ((norm + 2 ** 31) % 2 ** 32) - 2 ** 31
    return w <= NORM_BOUND


def acc_uint32(norm):
    return norm % 2 ** 32 <= NORM_BOUND


def acc_exact(norm):
    return norm <= NORM_BOUND


# ---------------------------------------------------------------- bounds
def reachable_bounds():
    s1_max = N * (Q // 2) ** 2
    budget = (SIG_BYTES - 1 - NONCE_BYTES) * 8
    spare = budget - 9 * N
    full, rem = divmod(spare, 15)
    s2_max = full * 2047 ** 2 + (N - full - (1 if rem else 0)) * 127 ** 2 + ((128 * rem + 127) ** 2 if rem else 0)
    S1, S2 = z3.Int('S1'), z3.Int('S2')
    base = [S1 >= 0, S1 <= s1_max, S2 >= 0, S2 <= s2_max]

    def q(extra):
        s = z3.Solver()
        s.add(*base, *extra)
        return str(s.check())
    lemmas = {
        'Z1_norm_reaches_2^35': q([S1 + S2 >= 2 ** 35]),
        'Z2_norm_reaches_2^32_uint32_wraps': q([S1 + S2 >= 2 ** 32]),
        'Z3_int32_negative_band_reachable_over_bound': q([S1 + S2 >= 2 ** 31, S1 + S2 < 2 ** 32, S1 + S2 > NORM_BOUND]),
        'Z4_accepted_norm_needs_26_bits': q([S1 + S2 <= NORM_BOUND, S1 + S2 >= 2 ** 26]),
    }
    expect = {'Z1_norm_reaches_2^35': 'unsat', 'Z2_norm_reaches_2^32_uint32_wraps': 'sat',
              'Z3_int32_negative_band_reachable_over_bound': 'sat', 'Z4_accepted_norm_needs_26_bits': 'unsat'}
    return dict(s1_max=s1_max, s2_max_padded=s2_max, total_max=s1_max + s2_max, bit_budget=budget,
                junk_mean_s1=N * (Q * Q - 1) // 12,
                junk_mean_over_2_32=round(N * (Q * Q - 1) / 12 / 2 ** 32, 6),
                z3=lemmas, z3_ok=lemmas == expect)


# ---------------------------------------------------------------- main
def main():
    import oqs
    emit = '--emit-vectors' in sys.argv[1:]
    fails = []

    st = static_scan()
    log(f"static: funcs {len(st['functions_found'])}/6 float hits {st['float_hits']} float modules {st['float_modules_imported']} consts {st['constants']} cap {st['s2_cap_2047']}")
    if len(st['functions_found']) != 6:
        fails.append('static_functions_missing')
    if st['float_hits'] or st['float_modules_imported']:
        fails.append('static_float_on_verify_path')
    if st['constants'] != {'N': N, 'Q': Q, 'NORM_BOUND': NORM_BOUND}:
        fails.append('static_constants_mismatch')
    if not st['s2_cap_2047']:
        fails.append('static_s2_cap_missing')

    rp = {'skipped': True} if emit else run_replay()
    if not emit:
        log(f'replay unchanged: {rp}')
        if not (rp['rc'] == 0 and rp['result'] == 'PASS' and rp['verified_originals'] == 8 and rp['rejected_controls'] == 32):
            fails.append('replay_unchanged_failed')

    mod = load_verifier()
    bounds = reachable_bounds()
    log(f"bounds: s1_max {bounds['s1_max']} s2_max {bounds['s2_max_padded']} total {bounds['total_max']} < 2^35 | junk mean {bounds['junk_mean_s1']} = {bounds['junk_mean_over_2_32']}x2^32 | z3 {bounds['z3']}")
    if not bounds['z3_ok'] or bounds['total_max'] >= 2 ** 35 or NORM_BOUND >= 2 ** 26:
        fails.append('bounds')

    signer = oqs.Signature(PROFILE)
    pk = signer.generate_keypair()
    h = mod.public_polynomial(pk)
    h_np = np.asarray(h, dtype=np.int64)
    msg = b'SIT-BIP-0002 N1 norm accumulator conformance'

    # positive control: genuine signatures pass every model and every verifier
    genuine = []
    trace_float = []
    trace_returns = 0
    for i in range(4):
        m = msg + bytes([i])
        sig = signer.sign(m)
        s2 = mod.signature_polynomial(PROFILE, sig)
        c = mod.hash_to_point(sig[1:41], m)
        n2, n1 = np_norms(h_np, c, s2)
        rec = dict(profile=PROFILE, public_key=pk.hex(), message=m.hex(), signature=sig.hex())
        ok_r, seen = traced_verify(mod, rec)
        trace_float += seen['float_values']
        trace_returns += seen['returns']
        genuine.append(dict(norm=n1 + n2, int32=acc_int32(n1 + n2), uint32=acc_uint32(n1 + n2), exact=acc_exact(n1 + n2),
                            liboqs=bool(signer.verify(m, sig, pk)), replay=bool(ok_r)))
    g_ok = all(all(v for k, v in g.items() if k != 'norm') for g in genuine)
    log(f"genuine: {[(g['norm'], g['liboqs'], g['replay']) for g in genuine]} all-accept {g_ok}")
    if not g_ok:
        fails.append('genuine_control')

    # junk trials
    rng = np.random.default_rng(int.from_bytes(hashlib.sha256(b'SIT-BIP-0002 N1').digest()[:8], 'big'))
    trials = 64 if emit else TRIALS
    acc = {'int32': 0, 'uint32': 0, 'exact': 0}
    s1_norms = []
    vectors = []
    for _ in range(trials):
        nonce = rng.bytes(NONCE_BYTES)
        s2 = [int(x) for x in rng.integers(-S2_SPREAD, S2_SPREAD + 1, N)]
        c = mod.hash_to_point(nonce, msg)
        n2, n1 = np_norms(h_np, c, s2)
        norm = n1 + n2
        s1_norms.append(n1)
        a32, u32, ex = acc_int32(norm), acc_uint32(norm), acc_exact(norm)
        acc['int32'] += int(a32)
        acc['uint32'] += int(u32)
        acc['exact'] += int(ex)
        if a32 and len(vectors) < LIBOQS_CHECK:
            vectors.append((nonce, s2, c, norm))
    log(f'junk: {trials} trials accepted {acc} | s1 norm mean {np.mean(s1_norms):.0f} sd {np.std(s1_norms):.0f}')

    checked = []
    for idx, (nonce, s2, c, norm) in enumerate(vectors):
        sig = encode_sig(nonce, s2)
        rt = mod.signature_polynomial(PROFILE, sig) == s2
        lib = bool(signer.verify(msg, sig, pk))
        row = dict(sig_sha256=hashlib.sha256(sig).hexdigest(), norm=norm, roundtrip=rt, liboqs=lib, sig_hex=sig.hex())
        if idx < REPLAY_CHECK and not emit:
            rec = dict(profile=PROFILE, public_key=pk.hex(), message=msg.hex(), signature=sig.hex())
            ok_r, seen = traced_verify(mod, rec)
            trace_float += seen['float_values']
            trace_returns += seen['returns']
            row['replay'] = bool(ok_r)
            if idx < EXACT_CHECK:
                row['exact_norm_match'] = exact_norm(h, s2, c) == norm
        checked.append(row)

    n_rt = sum(1 for r in checked if r['roundtrip'])
    n_lib = sum(1 for r in checked if r['liboqs'])
    replayed = [r for r in checked if 'replay' in r]
    n_rep = sum(1 for r in replayed if r['replay'])
    exact_rows = [r for r in checked if 'exact_norm_match' in r]
    exact_ok = all(r['exact_norm_match'] for r in exact_rows)
    int32_rate = acc['int32'] / trials
    s1_mean = float(np.mean(s1_norms))
    s1_mean_rel = s1_mean / bounds['junk_mean_s1'] - 1
    log(f'vectors: {len(checked)} roundtrip {n_rt} liboqs-accept {n_lib} | replay checked {len(replayed)} accept {n_rep} | exact-norm cross-check {len(exact_rows)} ok {exact_ok}')
    log(f'trace: {trace_returns} verify-path returns, float values {trace_float}')
    log(f'int32 accept rate {int32_rate:.4f} band {INT32_RATE_BAND} | s1 mean rel err {s1_mean_rel:+.5f} tol {S1_MEAN_TOL}')

    if not checked:
        fails.append('no_int32_vectors')
    if n_rt != len(checked):
        fails.append('encode_roundtrip')
    if n_lib:
        fails.append('liboqs_accepted_vector')
    if acc['exact']:
        fails.append('exact_accumulator_accepted_junk')
    if trace_returns == 0 or trace_float:
        fails.append('runtime_trace')
    if not emit:
        if len(checked) != LIBOQS_CHECK:
            fails.append('too_few_int32_vectors')
        if len(replayed) != REPLAY_CHECK or n_rep:
            fails.append('replay_accepted_vector')
        if len(exact_rows) != EXACT_CHECK or not exact_ok:
            fails.append('exact_norm_mismatch')
        if not INT32_RATE_BAND[0] <= int32_rate <= INT32_RATE_BAND[1]:
            fails.append('int32_rate_out_of_band')
        if abs(s1_mean_rel) > S1_MEAN_TOL:
            fails.append('junk_s1_mean_off')

    if emit:
        print(json.dumps(dict(rule='SIT-BIP-0002 N1-3', profile=PROFILE, public_key=pk.hex(), message=msg.hex(),
                              expect='reject',
                              vectors=[dict(signature=r['sig_hex'], norm=r['norm'], int32_accepts=True) for r in checked]),
                         sort_keys=True), flush=True)

    result = dict(
        result='FAIL' if fails else 'PASS', fails=fails, rule='SIT-BIP-0002 N1', profile=PROFILE,
        consensus_bytes=0, mode='emit-vectors' if emit else 'verify', trials=trials, accepted=acc,
        int32_accept_rate=round(int32_rate, 4), s1_norm_mean=round(s1_mean), s1_mean_rel_err=round(s1_mean_rel, 6),
        vectors_checked=len(checked), roundtrip_ok=n_rt, liboqs_accepts=n_lib,
        replay_checked=len(replayed), replay_accepts=n_rep, exact_norm_checked=len(exact_rows), exact_norm_ok=exact_ok,
        trace_returns=trace_returns, trace_float_values=trace_float, genuine=genuine,
        static=dict(functions_found=st['functions_found'], float_hits=st['float_hits'],
                    float_modules_imported=st['float_modules_imported'], constants=st['constants'],
                    s2_cap_2047=st['s2_cap_2047']),
        replay_unchanged=rp, bounds=bounds, verifier_sha256=st['sha256'],
        r1_audit_sha256=sha(R1_AUDIT) if R1_AUDIT.exists() else None,
        vector_sha256_first8=[r['sig_sha256'] for r in checked[:8]],
        seconds=round(time.time() - T0, 2), verify_cmd=VERIFY_CMD)
    print(json.dumps(result, sort_keys=True), flush=True)
    if fails:
        sys.exit(1)


if __name__ == '__main__':
    main()
