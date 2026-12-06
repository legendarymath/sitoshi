#!/usr/bin/env python3
'''SIT-BIP-0002 R6.23: one global CPU anchor for the frozen check table (answers Red-Team R621-F1).

Finding (R621-F1, Turn 1337). The frozen R6.8.3 floors C = ceil(5*4,000,000/(6*H)) with
H = 1024 / 2306 / 496 bound each algorithm only against its own honest block. Under R6.21's
ML-DSA anchor the frozen Falcon and SLH-DSA rows exceed 1.2x. Under the per-algorithm reading,
an honest SLH-DSA block already costs about 11x an ML-DSA block, and a slower scheme (SQIsign)
could raise the ceiling again.

Rule text (R6.23, zero consensus bytes changed):
  R6.23.1 Anchor. H is a CPU unit, not a weight unit. The block verification budget is
          1.2 * T_B, where T_B is the reference-verifier time for 496 honest first-use
          SLH-DSA-SHA2-128s spends (the heaviest honest block the adopted table admits).
          This replaces both the per-algorithm reading and R6.21's ML-DSA anchor.
  R6.23.2 Frozen table kept. ML-DSA-44 3,256 / Falcon-512 1,446 / SLH-DSA-128s 6,721 WU stay
          unchanged. A row is admissible iff charge >= C23 = ceil(4,000,000*rho*(1+mu)/595.2),
          rho = worst paired verify-time ratio to SLH-DSA, mu = 1/4 cross-architecture margin.
  R6.23.3 No ratchet. Registering a scheme only adds its own C23 row; T_B never moves.
  R6.23.4 Deferral. R6.22's lower floors (ML-DSA 278, Falcon 576, MAYO-2 336 WU) wait for
          T-R623-XARCH: per-architecture rho on ARM64 / Apple Silicon / RISC-V.
  R6.23.5 Context. Today's BIP-342 tapscript limit admits about 80,000 Schnorr checks per
          block (T_C). The script reports 1.2*T_B / T_C where libsecp256k1 is reachable.

Test. Python/liboqs verify timings on one pinned core, rotating and repeated keys, 10 interleaved
panels. Calibrate rho on even panels; check every frozen-table mixture in Z3 on odd panels;
compute each frozen row's headroom (how far its rho may grow on another CPU before 1.2*T_B
breaks) and confirm each boundary in Z3 at 0.99x and 1.01x headroom.
'''
import ctypes as ct
import ctypes.util
import gc
import glob
import hashlib
import json
import math
import os
import platform
import random
import statistics
import subprocess
import sys
import time
import warnings
from contextlib import ExitStack
from fractions import Fraction

warnings.filterwarnings('ignore')
import oqs  # noqa: E402
import z3  # noqa: E402

BLOCK_WU = 4_000_000
H_SLH = 496
H_ML = 1024
MU = Fraction(1, 4)
KEYS = 8
REPS = 12
PANELS = 10
CHECKS = KEYS * REPS
STRIPPED_WU = 164
WITNESS_FIXED = 71
BIP342_SCHNORR_CAP = BLOCK_WU // 50
ML, SLH = 'ML-DSA-44', 'SLH-DSA-SHA2-128s'
FALCONS = ('Falcon-512', 'Falcon-padded-512')
FROZEN = {ML: 3256, 'Falcon-512': 1446, 'Falcon-padded-512': 1446, SLH: 6721}
WANT = [
    (ML, ['ML-DSA-44']),
    ('Falcon-512', ['Falcon-512']),
    ('Falcon-padded-512', ['Falcon-padded-512']),
    ('MAYO-1', ['MAYO-1', 'MAYO_1']),
    ('MAYO-2', ['MAYO-2', 'MAYO_2']),
    ('SQIsign-p324-3', ['SQIsign-p324-3']),
    (SLH, ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple']),
]
WORKLOADS = ('rotating_keys', 'repeated_fixture')


def pick(mechs, names):
    low = {m.lower(): m for m in mechs}
    for n in names:
        if n.lower() in low:
            return low[n.lower()]
    return None


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def c23(rho, margin=MU):
    return math.ceil(Fraction(BLOCK_WU) * rho * (1 + margin) / (Fraction(6, 5) * H_SLH))


def mix_check(charges, ns, rhs):
    # Violation: a mixture fits 4,000,000 WU yet 5*sum(n*t) > rhs, rhs = 6*H*t_anchor.
    s = z3.Solver()
    keys = sorted(charges)
    n = {k: z3.Int('n%d' % i) for i, k in enumerate(keys)}
    for v in n.values():
        s.add(v >= 0)
    s.add(z3.Sum([n[k] * int(charges[k]) for k in keys]) <= BLOCK_WU)
    s.add(5 * z3.Sum([n[k] * int(ns[k]) for k in keys]) > int(rhs))
    return str(s.check())


def pin():
    if not hasattr(os, 'sched_setaffinity'):
        return None
    allowed = sorted(os.sched_getaffinity(0))
    core = allowed[len(allowed) // 2]
    os.sched_setaffinity(0, {core})
    return core


def cpuinfo():
    model = platform.processor() or platform.machine()
    try:
        for line in open('/proc/cpuinfo').read().splitlines():
            if line.startswith('model name'):
                return line.split(':', 1)[1].strip(), platform.machine()
    except OSError:
        pass
    return model, platform.machine()


def make_corpus(mech):
    rows = []
    for i in range(KEYS):
        msg = hashlib.sha256(b'SIT-BIP-0002/R6.23|' + mech.encode() + i.to_bytes(4, 'little')).digest()
        with oqs.Signature(mech) as s:
            pk = s.generate_keypair()
            sig = s.sign(msg)
        rows.append((msg, sig, pk))
    with oqs.Signature(mech) as v:
        for m, s_, k in rows:
            if not v.verify(m, s_, k):
                raise RuntimeError('fixture does not verify: ' + mech)
            if v.verify(bytes([m[0] ^ 1]) + m[1:], s_, k):
                raise RuntimeError('changed payment verifies: ' + mech)
    return rows


def time_job(verifier, rows, reps):
    vf = verifier.verify
    t0 = time.perf_counter_ns()
    for _ in range(reps):
        for m, s_, k in rows:
            if not vf(m, s_, k):
                raise RuntimeError('verify failed during timing')
    return time.perf_counter_ns() - t0


# ---------------- anchor C (today's BIP-342 worst case), run in an isolated child ----------------

def secp_candidates():
    c = []
    n = ctypes.util.find_library('secp256k1')
    if n:
        c.append(n)
    pats = ['/usr/lib/x86_64-linux-gnu/libsecp256k1.so*', '/usr/lib/aarch64-linux-gnu/libsecp256k1.so*',
            '/usr/lib/libsecp256k1.so*', '/usr/lib64/libsecp256k1.so*', '/usr/local/lib/libsecp256k1.so*',
            '/usr/local/lib64/libsecp256k1.so*', '/opt/*/lib/libsecp256k1.so*',
            '/workspace/*/lib/libsecp256k1.so*', '/workspace/sitoshi/*/lib/libsecp256k1.so*',
            sys.prefix + '/lib/python3*/site-packages/*/libsecp256k1*.so*',
            sys.prefix + '/lib/python3*/site-packages/*.libs/libsecp256k1*.so*']
    for p in pats:
        c.extend(sorted(glob.glob(p)))
    out = []
    for x in c:
        if x not in out:
            out.append(x)
    return out


def bench(fn, rows, reps=250, panels=5):
    for m, s_, k in rows[:2]:
        fn(m, s_, k)
    meds = []
    gc.disable()
    try:
        for _ in range(panels):
            t0 = time.perf_counter_ns()
            for _ in range(reps):
                for m, s_, k in rows:
                    fn(m, s_, k)
            meds.append((time.perf_counter_ns() - t0) / (reps * len(rows)))
    finally:
        gc.enable()
    return statistics.median(meds)


def time_ctypes_secp(path, n_keys=16):
    lib = ct.CDLL(path)
    for f in ('secp256k1_context_create', 'secp256k1_keypair_create', 'secp256k1_keypair_xonly_pub',
              'secp256k1_xonly_pubkey_serialize', 'secp256k1_xonly_pubkey_parse', 'secp256k1_schnorrsig_verify'):
        getattr(lib, f)
    new_api = hasattr(lib, 'secp256k1_schnorrsig_sign32')
    sign = lib.secp256k1_schnorrsig_sign32 if new_api else lib.secp256k1_schnorrsig_sign
    lib.secp256k1_context_create.restype = ct.c_void_p
    lib.secp256k1_context_create.argtypes = [ct.c_uint]
    raw = lib.secp256k1_context_create(0x0301)
    if not raw:
        raise RuntimeError('context')
    ctx = ct.c_void_p(raw)
    rows = []
    for i in range(n_keys):
        sk = hashlib.sha256(b'R6.23 anchor C sk' + bytes([i])).digest()
        msg = hashlib.sha256(b'R6.23 anchor C msg' + bytes([i])).digest()
        kp = ct.create_string_buffer(96)
        if lib.secp256k1_keypair_create(ctx, kp, sk) != 1:
            raise RuntimeError('keypair')
        xo = ct.create_string_buffer(64)
        par = ct.c_int()
        lib.secp256k1_keypair_xonly_pub(ctx, xo, ct.byref(par), kp)
        ser = ct.create_string_buffer(32)
        lib.secp256k1_xonly_pubkey_serialize(ctx, ser, xo)
        sig = ct.create_string_buffer(64)
        if sign(ctx, sig, msg, kp, bytes(32)) != 1:
            raise RuntimeError('sign')
        rows.append((msg, sig.raw, ser.raw))
    buf = ct.create_string_buffer(64)
    vfy = lib.secp256k1_schnorrsig_verify
    n32 = ct.c_size_t(32)

    def ver(m, s_, k):
        if lib.secp256k1_xonly_pubkey_parse(ctx, buf, k) != 1:
            return False
        r = vfy(ctx, s_, m, n32, buf) if new_api else vfy(ctx, s_, m, buf)
        return r == 1
    if not all(ver(m, s_, k) for m, s_, k in rows):
        raise RuntimeError('schnorr fixture rejected')
    m0, s0, k0 = rows[0]
    if ver(bytes([m0[0] ^ 1]) + m0[1:], s0, k0):
        raise RuntimeError('changed message accepted')
    return bench(ver, rows), new_api


def time_coincurve(n_keys=16):
    from coincurve import PrivateKey, PublicKeyXOnly
    rows = []
    for i in range(n_keys):
        sk = hashlib.sha256(b'R6.23 anchor C sk' + bytes([i])).digest()
        msg = hashlib.sha256(b'R6.23 anchor C msg' + bytes([i])).digest()
        sig = PrivateKey(sk).sign_schnorr(msg, bytes(32))
        rows.append((msg, sig, PublicKeyXOnly.from_secret(sk).format()))

    def ver(m, s_, k):
        return PublicKeyXOnly(k).verify(s_, m)
    if not all(ver(m, s_, k) for m, s_, k in rows):
        raise RuntimeError('coincurve fixture rejected')
    return bench(ver, rows)


def time_openssl_ecdsa(n=2000):
    from cryptography.hazmat.primitives import hashes
    from cryptography.hazmat.primitives.asymmetric import ec
    key = ec.derive_private_key(123456789, ec.SECP256K1())
    pub = key.public_key()
    msg = b'R6.23 proxy'
    sig = key.sign(msg, ec.ECDSA(hashes.SHA256()))
    t0 = time.perf_counter_ns()
    for _ in range(n):
        pub.verify(sig, msg, ec.ECDSA(hashes.SHA256()))
    return (time.perf_counter_ns() - t0) / n


def anchor_c():
    out = {'source': None, 'tried': []}
    for path in secp_candidates():
        try:
            t, new_api = time_ctypes_secp(path)
            out.update(source='libsecp256k1 via ctypes (parse + verify per check)', path=path,
                       new_api=new_api, schnorr_ns_per_check=round(t, 1))
            return out
        except Exception as e:
            out['tried'].append([path, repr(e)[:120]])
    try:
        out.update(source='coincurve bundled libsecp256k1', schnorr_ns_per_check=round(time_coincurve(), 1))
        return out
    except Exception as e:
        out['tried'].append(['coincurve', repr(e)[:120]])
    try:
        out['proxy_ecdsa_openssl_ns_per_check'] = round(time_openssl_ecdsa(), 1)
    except Exception as e:
        out['tried'].append(['cryptography', repr(e)[:120]])
    return out


# ---------------------------------------- main ----------------------------------------

def main():
    if len(sys.argv) > 1 and sys.argv[1] == '--anchor-c':
        if len(sys.argv) > 2 and sys.argv[2] != 'None' and hasattr(os, 'sched_setaffinity'):
            try:
                os.sched_setaffinity(0, {int(sys.argv[2])})
            except Exception:
                pass
        print(json.dumps(anchor_c()))
        return

    assert c23(Fraction(1), Fraction(0)) == FROZEN[SLH] == 6721
    core = pin()
    mechs = list(oqs.get_enabled_sig_mechanisms())
    labels = {}
    for lab, names in WANT:
        m = pick(mechs, names)
        if m:
            labels[lab] = m
    assert ML in labels and SLH in labels, labels
    assert any(f in labels for f in FALCONS), labels
    order = [lab for lab, _ in WANT if lab in labels]
    missing = [lab for lab, _ in WANT if lab not in labels]
    frozen = {k: v for k, v in FROZEN.items() if k in labels}

    corpus, meta = {}, {}
    for lab in order:
        rows = corpus[lab] = make_corpus(labels[lab])
        lens = [len(s_) for _, s_, _ in rows]
        with oqs.Signature(labels[lab]) as d:
            det = dict(d.details)
        meta[lab] = {'mechanism': labels[lab], 'pk_bytes': len(rows[0][2]),
                     'sig_cap': int(det.get('length_signature', max(lens))),
                     'sig_min': min(lens), 'sig_max': max(lens),
                     'claimed_nist_level': det.get('claimed_nist_level')}

    rng = random.Random(6231337)
    samples = {w: {lab: [] for lab in order} for w in WORKLOADS}
    with ExitStack() as stack:
        ver = {lab: stack.enter_context(oqs.Signature(labels[lab])) for lab in order}
        work = {lab: {'rotating_keys': corpus[lab], 'repeated_fixture': [corpus[lab][0]] * KEYS} for lab in order}
        gc.disable()
        try:
            for lab in order:
                for w in WORKLOADS:
                    time_job(ver[lab], work[lab][w], 1)
            for _ in range(PANELS):
                jobs = [(w, lab) for w in WORKLOADS for lab in order]
                rng.shuffle(jobs)
                for w, lab in jobs:
                    samples[w][lab].append(time_job(ver[lab], work[lab][w], REPS))
        finally:
            gc.enable()

    even, odd, allp = range(0, PANELS, 2), range(1, PANELS, 2), range(PANELS)

    def rho(lab, panels):
        return max(Fraction(samples[w][lab][p], samples[w][SLH][p]) for w in WORKLOADS for p in panels)

    def tmed(lab, w='rotating_keys'):
        return statistics.median(samples[w][lab]) / CHECKS

    rows_out, C23, pc = {}, {}, {}
    for lab in order:
        rc, ra = rho(lab, even), rho(lab, allp)
        C23[lab] = FROZEN[SLH] if lab == SLH else c23(rc)
        m = meta[lab]
        w_ref = STRIPPED_WU + WITNESS_FIXED + cs(m['sig_cap']) + m['sig_cap']
        w_first = w_ref + cs(m['pk_bytes']) + m['pk_bytes']
        pc[lab] = max(cs(m['sig_min']) + m['sig_min'], C23[lab])
        rows_out[lab] = dict(m, rho_calibration=round(float(rc), 5), rho_all_panels=round(float(ra), 5),
                             c23_wu=C23[lab], c23_no_margin_wu=(6721 if lab == SLH else c23(rc, Fraction(0))),
                             frozen_wu=FROZEN.get(lab), input_wu_ref=w_ref, input_wu_first=w_first,
                             attacker_per_check_wu=pc[lab],
                             median_ns_per_check={w: round(tmed(lab, w), 1) for w in WORKLOADS})
    assert rows_out[ML]['input_wu_ref'] == 2658 and rows_out[ML]['input_wu_first'] == 3973, rows_out[ML]

    # R6.23.2: frozen rows must clear C23 (with the 1/4 cross-architecture margin).
    admissible = {k: frozen[k] >= C23[k] for k in frozen}
    assert all(admissible.values()), (admissible, C23)
    pc_fz = {k: max(cs(meta[k]['sig_min']) + meta[k]['sig_min'], frozen[k]) for k in frozen}

    # Headroom: factor by which a frozen row's rho may grow before 1.2*T_B breaks (worst panel).
    headroom, worst_at = {}, {}
    for k in frozen:
        if k == SLH:
            continue
        n = BLOCK_WU // pc_fz[k]
        cand = [(Fraction(6 * H_SLH * samples[w][SLH][p], 5 * n * samples[w][k][p]), w, p)
                for w in WORKLOADS for p in allp]
        h, w, p = min(cand)
        headroom[k], worst_at[k] = h, (w, p)
        assert h > 1 + MU, (k, float(h))

    # Z3 on held-out odd panels.
    z_fz, z_c23, z_anchor_a = {}, {}, {}
    for p in odd:
        for w in WORKLOADS:
            ns = {lab: samples[w][lab][p] for lab in order}
            key = '%s/p%d' % (w, p)
            nfz = {k: ns[k] for k in pc_fz}
            z_fz[key] = mix_check(pc_fz, nfz, 6 * H_SLH * ns[SLH])
            z_c23[key] = mix_check(pc, ns, 6 * H_SLH * ns[SLH])
            z_anchor_a[key] = mix_check(pc_fz, nfz, 6 * H_ML * ns[ML])
    bad = {k: v for k, v in z_fz.items() if v != 'unsat'}
    assert not bad, bad

    # Boundary: at 0.99x headroom the frozen table holds; at 1.01x it breaks.
    boundary = {}
    for k, h in headroom.items():
        w, p = worst_at[k]
        base = {kk: samples[w][kk][p] * 1000 for kk in pc_fz}
        res = {}
        for f in (Fraction(99, 100), Fraction(101, 100)):
            ns2 = dict(base)
            ns2[k] = int(Fraction(samples[w][k][p] * 1000) * h * f)
            res[str(float(f))] = mix_check(pc_fz, ns2, 6 * H_SLH * base[SLH])
        assert res['0.99'] == 'unsat' and res['1.01'] == 'sat', (k, res)
        boundary[k] = res

    TB = H_SLH * tmed(SLH)
    absolute = {}
    for lab in order:
        charge = pc_fz.get(lab, pc[lab])
        n = BLOCK_WU // charge
        ns_block = n * tmed(lab)
        absolute[lab] = {'charge_rule': 'frozen' if lab in pc_fz else 'C23', 'attacker_charge_wu': charge,
                         'max_checks_per_block': n, 'block_cpu_ms': round(ns_block / 1e6, 3),
                         'ratio_to_TB': round(ns_block / TB, 4),
                         'ratio_to_1024_mldsa': round(ns_block / (H_ML * tmed(ML)), 3)}

    try:
        r = subprocess.run([sys.executable, os.path.abspath(__file__), '--anchor-c', str(core)],
                           capture_output=True, text=True, timeout=180)
        lines = [x for x in r.stdout.splitlines() if x.startswith('{')]
        anchor = json.loads(lines[-1]) if lines else {'source': None, 'returncode': r.returncode,
                                                      'stderr_tail': r.stderr[-300:]}
    except Exception as e:
        anchor = {'source': None, 'error': repr(e)[:200]}
    if anchor.get('schnorr_ns_per_check'):
        TC = BIP342_SCHNORR_CAP * anchor['schnorr_ns_per_check']
        anchor.update(T_C_ms=round(TC / 1e6, 3), budget_B_over_T_C=round(1.2 * TB / TC, 4),
                      pq_budget_within_todays_tapscript_ceiling=bool(1.2 * TB <= TC))

    model, arch = cpuinfo()
    n_unsat = lambda d: sum(1 for v in d.values() if v == 'unsat')
    n_sat = lambda d: sum(1 for v in d.values() if v == 'sat')
    try:
        liboqs_version = oqs.oqs_version()
    except Exception:
        liboqs_version = None
    out = {
        'spec': 'SIT-BIP-0002 R6.23: global SLH-DSA CPU anchor, frozen v0.7 table, 1/4 cross-architecture margin',
        'status': 'PASS',
        'liboqs': liboqs_version, 'cpu_model': model, 'arch': arch, 'pinned_core': core,
        'design': {'keys': KEYS, 'reps': REPS, 'panels': PANELS, 'calibration': list(even), 'holdout': list(odd),
                   'workloads': list(WORKLOADS), 'engine': 'liboqs-python', 'margin_mu': str(MU)},
        'budget': {'H_SLH': H_SLH, 'T_B_ms_python_rotating': round(TB / 1e6, 3), 'bound': '1.2 * T_B'},
        'rows': rows_out,
        'frozen_admissible': admissible,
        'frozen_headroom': {k: round(float(v), 3) for k, v in headroom.items()},
        'frozen_headroom_worst_panel': {k: list(v) for k, v in worst_at.items()},
        'z3_boundary': boundary,
        'z3_holdout_frozen_anchor_B': z_fz,
        'z3_holdout_c23_table_anchor_B': z_c23,
        'z3_holdout_frozen_anchor_A_mldsa': z_anchor_a,
        'z3_counts': {'frozen_B_unsat': n_unsat(z_fz), 'c23_B_unsat': n_unsat(z_c23),
                      'frozen_A_sat': n_sat(z_anchor_a), 'cases': len(z_fz)},
        'absolute_worst_block': absolute,
        'anchor_C_bip342': anchor,
        'missing': missing,
        'thread_ns_per_sample': samples,
        'scope': ('One host, one pinned core, Python liboqs binding (interpreter overhead raises rho for fast schemes, '
                  'which is conservative). Anchor C uses ctypes or coincurve overhead per check, which slightly inflates '
                  'T_C. No ARM64/RISC-V data: mu = 1/4 stands until T-R623-XARCH. Consensus bytes unchanged.'),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    hr = ', '.join('%s %.2fx' % (k, float(v)) for k, v in sorted(headroom.items()))
    sq = absolute.get('SQIsign-p324-3')
    sq_txt = ('C23 %d WU, %d checks, %.3f T_B' % (sq['attacker_charge_wu'], sq['max_checks_per_block'], sq['ratio_to_TB'])
              if sq else 'not enabled')
    an_txt = ('T_C %.1f ms, 1.2*T_B/T_C %.3f' % (anchor['T_C_ms'], anchor['budget_B_over_T_C'])
              if anchor.get('T_C_ms') else 'unavailable (' + str(anchor.get('source')) + ')')
    c = out['z3_counts']
    print('PASS: R6.23 anchor B T_B=%.2f ms (496 SLH checks, Python); frozen rows admissible with mu=1/4: %s; '
          'headroom %s; Z3 frozen holdout unsat %d/%d; C23 table unsat %d/%d; anchor A sat %d/%d; '
          'boundary 0.99x unsat / 1.01x sat for %d rows; SQIsign %s; anchor C %s'
          % (TB / 1e6, ','.join(sorted(k for k, v in admissible.items() if v)), hr, c['frozen_B_unsat'], c['cases'],
             c['c23_B_unsat'], c['cases'], c['frozen_A_sat'], c['cases'], len(boundary), sq_txt, an_txt))


if __name__ == '__main__':
    main()
