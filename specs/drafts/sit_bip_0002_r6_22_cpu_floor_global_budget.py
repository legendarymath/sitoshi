#!/usr/bin/env python3
'''SIT-BIP-0002 R6.22 candidate: CPU-denominated check floors under one global budget.

Why. R6.5 charges a key-omitting PQ check C = ceil(5*4,000,000/(6*H)), where H is the number
of honest first-use spends that fit in a block by weight. C is therefore about 5/6 of the
first-use weight: it tracks public-key bytes, not verification CPU. MAYO-2 (186 B signature,
4,912 B key) would pay about 4.4 kWU per reference while verifying in roughly ML-DSA time.
R6.21 (Turn 1330) anchored all schemes to 1,024 ML-DSA-44 checks instead; that budget is far
below the CPU the adopted table already admits from honest, byte-paying SLH-DSA spends.

Rule text (candidate):
  R6.22.1 Budget. T_B = 496 * t_SLH: the CPU of a block of honest first-use
          SLH-DSA-SHA2-128s spends (frozen R6.5 row H = 496), the heaviest honest block the
          adopted table admits.
  R6.22.2 Floor. C22[s] = ceil(4,000,000 * rho_s / (1.2 * 496)), rho_s = t_s / t_SLH, the
          largest paired ratio observed in calibration (native C loop and Python binding,
          rotating cold keys and one repeated key). For SLH-DSA rho = 1 and C22 = 6,721 WU,
          the frozen R6.5 row.
  R6.22.3 Charge. Each PQ check is charged C22[s]; an input contributes max(input weight,
          sum of C22 over its checks). The key-size-derived R6.5 C is retired.
  R6.22.4 Mixture bound. sum n_s*t_s <= 1.2*T_B follows linearly from
          sum n_s*charge_s <= 4,000,000 and charge_s >= C22[s].
  R6.22.5 No ratchet. T_B stays pinned to SLH-DSA-SHA2-128s. Registering a slower scheme
          never raises it; a new scheme only receives its own C22 row.

Test. Calibrate rho on even timing panels; check the mixture bound in Z3 on the held-out odd
panels, using the attacker-favourable per-check charge max(signature bytes, C22) that ignores
stripped-input and framing weight. Timing reuses Turn 1335's native worker unchanged.
Consensus is unchanged; frozen R6.20 stays normative until council review.
'''
import ctypes as ct
import hashlib
import importlib.util
import json
import math
import os
import platform
import random
import statistics
import tempfile
import warnings
from contextlib import ExitStack
from fractions import Fraction
from pathlib import Path

warnings.filterwarnings('ignore')
import oqs  # noqa: E402
import z3  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
HELPER = ROOT / 'implementation' / 'consensus' / 'compact_pq_paired_verify_floors.py'
BLOCK_WU = 4_000_000
H_SLH = 496
H_ML = 1024
KEYS = 16
REPEATS = 8
PANELS = 12
CHECKS = KEYS * REPEATS
STRIPPED_WU = 164
WITNESS_FIXED = 71
ML = 'ML-DSA-44'
SLH = 'SLH-DSA-SHA2-128s'
FAL = 'Falcon-padded-512'
V07_C = {ML: 3256, FAL: 1446, SLH: 6721}
R621_FLOOR = {ML: 3256, 'MAYO-2': 3886, FAL: 6585, 'Falcon-512': 6604, 'MAYO-1': 7713, SLH: 76680}
WANT = [
    (ML, ['ML-DSA-44']),
    ('Falcon-512', ['Falcon-512']),
    (FAL, ['Falcon-padded-512']),
    ('MAYO-1', ['MAYO-1', 'MAYO_1']),
    ('MAYO-2', ['MAYO-2', 'MAYO_2']),
    (SLH, ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple']),
]
WORKLOADS = ('rotating_keys', 'repeated_fixture')
ENGINES = ('native', 'python')
SWEEP_N = (1, 2, 8, 32)


def pick(mechs, names):
    low = {m.lower(): m for m in mechs}
    for n in names:
        if n.lower() in low:
            return low[n.lower()]
    return None


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def c22(rho):
    return math.ceil(Fraction(BLOCK_WU) * rho / (Fraction(6, 5) * H_SLH))


def load_helper():
    spec = importlib.util.spec_from_file_location('t1335_paired_verify', HELPER)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def mix_check(charges, ns, rhs):
    # Violation: some mixture fits 4,000,000 WU yet 5*sum(n*t) > rhs (rhs = 6*H*t_anchor).
    s = z3.Solver()
    n = {k: z3.Int('n%d' % i) for i, k in enumerate(sorted(charges))}
    for v in n.values():
        s.add(v >= 0)
    s.add(z3.Sum([n[k] * int(charges[k]) for k in n]) <= BLOCK_WU)
    s.add(5 * z3.Sum([n[k] * int(ns[k]) for k in n]) > int(rhs))
    return str(s.check())


def cpuinfo():
    model, flags = platform.machine(), {}
    try:
        for line in Path('/proc/cpuinfo').read_text().splitlines():
            if line.startswith('model name') and model == platform.machine():
                model = line.split(':', 1)[1].strip()
            if line.startswith('flags') and not flags:
                f = set(line.split(':', 1)[1].split())
                flags = {k: (k in f) for k in ('sha_ni', 'avx2', 'avx512f', 'bmi2')}
    except OSError:
        pass
    return model, flags


def main():
    assert c22(Fraction(1)) == V07_C[SLH] == 6721
    hp = load_helper()
    allowed = sorted(os.sched_getaffinity(0))
    core = allowed[len(allowed) // 2]
    os.sched_setaffinity(0, {core})
    mechs = list(oqs.get_enabled_sig_mechanisms())
    labels = {}
    for lab, names in WANT:
        m = pick(mechs, names)
        if m:
            labels[lab] = m
    for r in (ML, FAL, SLH):
        assert r in labels, 'required mechanism missing: ' + r
    order = [lab for lab, _ in WANT if lab in labels]
    missing = [lab for lab, _ in WANT if lab not in labels]
    messages = [hashlib.sha256(b'SIT-BIP-0002/R6.22|' + i.to_bytes(4, 'little')).digest() for i in range(KEYS)]
    rng = random.Random(6221336)
    perm = list(range(KEYS))
    rng.shuffle(perm)
    samples = {w: {lab: {e: [] for e in ENGINES} for lab in order} for w in WORKLOADS}
    meta = {}
    with tempfile.TemporaryDirectory() as tmp, ExitStack() as stack:
        worker, flags = hp.make_worker(Path(tmp))
        lib = hp.bound_library()
        address = ct.cast(lib.OQS_SIG_verify, ct.c_void_p).value
        binary = hp.loaded_binary(address)
        new = ct.CFUNCTYPE(ct.c_void_p, ct.c_char_p)(('OQS_SIG_new', lib))
        free = ct.CFUNCTYPE(None, ct.c_void_p)(('OQS_SIG_free', lib))
        cases = {}
        for lab in order:
            mech = labels[lab]
            verifier = stack.enter_context(oqs.Signature(mech))
            ctx = new(mech.encode('ascii'))
            if not ctx:
                raise RuntimeError('OQS_SIG_new failed for ' + mech)
            stack.callback(free, ctx)
            rows = hp.make_corpus(mech, messages)
            rot = [rows[i] for i in perm]
            changed = [(bytes([m[0] ^ 1]) + m[1:], s, k) for m, s, k in rot]
            case = {'python': verifier, 'worker': worker, 'context': ctx, 'address': address,
                    'panels': {'rotating_keys': hp.prepare(rot),
                               'repeated_fixture': hp.prepare([rot[0]] * KEYS),
                               'changed_payment': hp.prepare(changed)}}
            for e in ENGINES:
                hp.checked_count(case, 'changed_payment', e, 1, 0)
                for w in WORKLOADS:
                    hp.checked_count(case, w, e, 1, KEYS)
            sig_lens = [len(s) for _, s, _ in rows]
            with oqs.Signature(mech) as d:
                det = dict(d.details)
            meta[lab] = {'mechanism': mech, 'pk_bytes': len(rows[0][2]),
                         'sig_cap': int(det.get('length_signature', max(sig_lens))),
                         'sig_min': min(sig_lens), 'sig_max': max(sig_lens),
                         'claimed_nist_level': det.get('claimed_nist_level'),
                         'fixture_sha256': hp.corpus_id(rows)}
            cases[lab] = case
        for panel in range(PANELS):
            jobs = [(w, lab) for w in WORKLOADS for lab in order]
            rng.shuffle(jobs)
            for w, lab in jobs:
                seq = ENGINES if (panel + order.index(lab) + WORKLOADS.index(w)) % 2 == 0 else ENGINES[::-1]
                for e in seq:
                    samples[w][lab][e].append(hp.checked_count(cases[lab], w, e, REPEATS, CHECKS))

    even = list(range(0, PANELS, 2))
    odd = list(range(1, PANELS, 2))

    def rho_max(lab, panels):
        return max(Fraction(samples[w][lab][e][p], samples[w][SLH][e][p])
                   for w in WORKLOADS for e in ENGINES for p in panels)

    def tmed(lab, w='rotating_keys', e='native'):
        return statistics.median(samples[w][lab][e]) / CHECKS

    rows_out, C22, pc = {}, {}, {}
    for lab in order:
        rc = rho_max(lab, even)
        ra = rho_max(lab, range(PANELS))
        C22[lab] = c22(rc)
        m = meta[lab]
        sig_cap, pk = m['sig_cap'], m['pk_bytes']
        w_ref = STRIPPED_WU + WITNESS_FIXED + cs(sig_cap) + sig_cap
        w_first = w_ref + cs(pk) + pk
        pc[lab] = max(cs(m['sig_min']) + m['sig_min'], C22[lab])
        med = {w: {e: round(tmed(lab, w, e), 1) for e in ENGINES} for w in WORKLOADS}
        rows_out[lab] = dict(m, rho_calibration=round(float(rc), 5), rho_all_panels=round(float(ra), 5),
                             c22_wu=C22[lab], c22_all_panels_wu=c22(ra),
                             input_wu_ref=w_ref, input_wu_first=w_first,
                             charged_ref_wu=max(w_ref, C22[lab]), charged_first_wu=max(w_first, C22[lab]),
                             binding_ref='cpu_floor' if C22[lab] > w_ref else 'bytes',
                             attacker_per_check_wu=pc[lab], r621_floor_wu=R621_FLOOR.get(lab),
                             median_ns_per_check=med)
    assert C22[SLH] == 6721, C22[SLH]
    assert rows_out[ML]['input_wu_ref'] == 2658 and rows_out[ML]['input_wu_first'] == 3973, rows_out[ML]

    z_r622, z_v07, z_mlanchor = {}, {}, {}
    pc07 = {k: max(cs(meta[k]['sig_min']) + meta[k]['sig_min'], V07_C[k]) for k in V07_C}
    for p in odd:
        for w in WORKLOADS:
            for e in ENGINES:
                ns = {lab: samples[w][lab][e][p] for lab in order}
                key = '%s/%s/p%d' % (w, e, p)
                z_r622[key] = mix_check(pc, ns, 6 * H_SLH * ns[SLH])
                z_v07[key] = mix_check(pc07, {k: ns[k] for k in pc07}, 6 * H_SLH * ns[SLH])
                z_mlanchor[key] = mix_check(pc, ns, 6 * H_ML * ns[ML])
    bad = {k: v for k, v in z_r622.items() if v != 'unsat'}
    assert not bad, bad

    TB = H_SLH * tmed(SLH)
    absolute = {}
    for lab in order:
        n = BLOCK_WU // pc[lab]
        ns_block = n * tmed(lab)
        ratio = ns_block / TB
        assert ratio <= 1.2, (lab, ratio)
        absolute[lab] = {'max_checks_per_block': n, 'block_cpu_ms': round(ns_block / 1e6, 3),
                         'ratio_to_TB': round(ratio, 4),
                         'ratio_to_1024_mldsa': round(ns_block / (H_ML * tmed(ML)), 3)}

    ml07_ref, ml07_first = 3256, 3973
    sweep = {}
    for lab in order:
        r = rows_out[lab]
        sweep[lab] = {}
        for n in SWEEP_N:
            tot = r['charged_first_wu'] + (n - 1) * r['charged_ref_wu']
            ml07 = ml07_first + (n - 1) * ml07_ref
            sweep[lab][str(n)] = {'r622_wu': tot, 'mldsa_v07_wu': ml07, 'factor_vs_mldsa_v07': round(ml07 / tot, 3)}
    v07_vs_r622 = {k: {'v07_ref_wu': max(rows_out[k]['input_wu_ref'], V07_C[k]),
                       'v07_first_wu': max(rows_out[k]['input_wu_first'], V07_C[k]),
                       'r622_ref_wu': rows_out[k]['charged_ref_wu'],
                       'r622_first_wu': rows_out[k]['charged_first_wu']} for k in V07_C}
    ranking = sorted(order, key=lambda lab: (rows_out[lab]['charged_ref_wu'], lab))
    model, flags_cpu = cpuinfo()
    try:
        liboqs_version = oqs.oqs_version()
    except Exception:
        liboqs_version = None
    n_unsat = lambda d: sum(1 for v in d.values() if v == 'unsat')
    n_sat = lambda d: sum(1 for v in d.values() if v == 'sat')
    out = {
        'spec': 'SIT-BIP-0002 R6.22 candidate: CPU-denominated floors under a global SLH-DSA honest-block budget (non-normative)',
        'status': 'PASS',
        'liboqs': liboqs_version,
        'loaded_library': binary,
        'worker_flags': flags,
        'cpu_model': model,
        'cpu_flags': flags_cpu,
        'pinned_core': core,
        'design': {'keys': KEYS, 'repeats': REPEATS, 'panels': PANELS, 'calibration_panels': even,
                   'holdout_panels': odd, 'workloads': list(WORKLOADS), 'engines': list(ENGINES)},
        'budget': {'H_SLH': H_SLH, 'T_B_ms_native_rotating': round(TB / 1e6, 3), 'bound': '1.2 * T_B',
                   'c22_slh_reproduces_frozen': C22[SLH] == V07_C[SLH]},
        'rows': rows_out,
        'ranking_ref': ranking,
        'absolute_worst_block': absolute,
        'shared_key_sweep': sweep,
        'registered_v07_vs_r622': v07_vs_r622,
        'z3_holdout_r622_global_budget': z_r622,
        'z3_holdout_v07_table_global_budget': z_v07,
        'z3_holdout_r622_under_r621_mldsa_anchor': z_mlanchor,
        'z3_counts': {'r622_unsat': n_unsat(z_r622), 'v07_unsat': n_unsat(z_v07),
                      'mlanchor_sat': n_sat(z_mlanchor), 'cases': len(z_r622)},
        'missing': missing,
        'thread_ns_per_sample': samples,
        'scope': ('One x86-64 host, one pinned core, stock liboqs through Turn 1335 native worker and the Python binding. '
                  'rho depends on SHA-2 acceleration (SLH-DSA) and vector units; freezing C22 needs the cross-arch '
                  'maximum (T-R621-XARCH). MAYO security is not reviewed here. Consensus unchanged; R6.20 normative.'),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    parts = ['%s ref %d WU (C22 %d, rho %.4f)' % (lab, rows_out[lab]['charged_ref_wu'], C22[lab],
                                                   rows_out[lab]['rho_calibration']) for lab in ranking]
    sw = ', '.join('%s %.2fx' % (lab, sweep[lab]['32']['factor_vs_mldsa_v07']) for lab in ranking)
    c = out['z3_counts']
    print('PASS: R6.22 T_B=%.2f ms (496 SLH checks, native cold keys); ' % (TB / 1e6) + '; '.join(parts)
          + '; 32-input shared-key sweep vs ML-DSA v0.7: ' + sw
          + '; Z3 holdout unsat %d/%d; v0.7 table unsat %d/%d; R6.21 ML-anchor budget sat %d/%d'
          % (c['r622_unsat'], c['cases'], c['v07_unsat'], c['cases'], c['mlanchor_sat'], c['cases']))


if __name__ == '__main__':
    main()
