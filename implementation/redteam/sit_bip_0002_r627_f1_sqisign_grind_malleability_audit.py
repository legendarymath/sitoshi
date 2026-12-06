#!/usr/bin/env python3
"""Red-Team SIT-BIP-0002 R6.27-F1: grinding and malleability audit of the new-row admission test.

Target: specs/drafts/sit_bip_0002_r6_27_sqisign_row_admission.py (Turn 1530).
R6.27.1 charges a new row C27 = ceil(4e6 * rho* * (1 + mu) / (1.2 * H)), with mu = 1/4 and
rho* = the worst *round-mean* verify-time ratio over 8 honest keys. A block builder is not
honest. It can sign many candidate transactions and keep the signatures that are slowest to
verify. This audit asks two questions about the first applicant, SQIsign-p324-3:

  F1a (grinding)    Does the per-input, held-out worst rho exceed (1 + mu) * rho*? If it does, a
                    block of ground signatures charged at C27 goes past 1.2 * H SLH verifications.
  F1b (malleability) Does any single-bit flip, or a zero, random, truncated or extended signature,
                    still verify? An accepted mutation lets a third party change wtxid and
                    witness bytes, and no row charge prevents that.

Method: one pinned core, thread CPU time, interleaved SQIsign and SLH-DSA-SHA2-128s timing
rounds in alternating order, warm-up round discarded, and every timed call must return True.
The grinding attacker picks the slowest signature per key using even repetitions only (half A).
The pick is scored on odd repetitions only (half B), so timing noise cannot manufacture an excess.
Z3 checks the closed-form margin lemma (fixed expectations) and the measured block (reported).
Self-contained: imports no teammate code. Exit 0 with status PASS when the harness completes;
the verdict fields report whatever was measured.
"""
import gc
import hashlib
import json
import math
import os
import statistics
import sys
import time
import warnings
from fractions import Fraction as Fr

warnings.filterwarnings('ignore')
import oqs  # noqa: E402
import z3  # noqa: E402

BLOCK_WU = 4_000_000
H = 494
CAP = Fr(6, 5) * H
MU = Fr(1, 4)
FAL_FIRST_USE_EFF = 1570
SCALE = 10 ** 6
SQI_ALIASES = ('SQIsign-p324-3',)
SLH_ALIASES = ('SLH-DSA-SHA2-128s', 'SLH-DSA-PURE-SHA2-128s', 'SLH-DSA-SHA2-128s-PURE',
               'SPHINCS+-SHA2-128s-simple')
DOMAIN = b'Sitoshi/redteam/SIT-BIP-0002/R6.27-F1/v1'
KEYS_MAX, SIGS_PER_KEY = 12, 8
MIN_KEYS, MIN_SIGS = 4, 4
SLH_KEYS, SLH_SIGS = 4, 2
REPS = 12
GEN_BUDGET_S = 70.0
FLIP_SIGS = 3
FLIP_BUDGET_S = 45.0


def log(msg, t0=[time.time()]):
    print('[rt-r627f1 %6.2fs] %s' % (time.time() - t0[0], msg), flush=True)


def fail(msg):
    print('FAIL: ' + msg)
    sys.exit(1)


def resolve(aliases):
    def norm(s):
        return ''.join(c for c in s.lower() if c.isalnum())
    enabled = {norm(n): n for n in oqs.get_enabled_sig_mechanisms()}
    for a in aliases:
        if norm(a) in enabled:
            return enabled[norm(a)]
    fail('missing mechanism %r' % (aliases,))


def c27(rho, mu=MU):
    return math.ceil(Fr(BLOCK_WU) * rho * (1 + mu) / CAP)


def gen(name, keys, sigs, budget):
    t0 = time.time()
    rows = []
    for k in range(keys):
        if k >= MIN_KEYS and time.time() - t0 > budget:
            break
        with oqs.Signature(name) as s:
            pk = bytes(s.generate_keypair())
            for j in range(sigs):
                msg = hashlib.sha256(DOMAIN + name.encode() + bytes([k, j]) + pk).digest()
                rows.append((k, msg, bytes(s.sign(msg)), pk))
    return rows, round(time.time() - t0, 2)


def pearson(x, y):
    mx, my = statistics.fmean(x), statistics.fmean(y)
    sxy = sum((a - mx) * (b - my) for a, b in zip(x, y))
    sxx = sum((a - mx) ** 2 for a in x)
    syy = sum((b - my) ** 2 for b in y)
    return sxy / math.sqrt(sxx * syy) if sxx > 0 and syy > 0 else 0.0


def expand(seed, n):
    out = b''
    c = 0
    while len(out) < n:
        out += hashlib.sha256(seed + c.to_bytes(4, 'big')).digest()
        c += 1
    return out[:n]


def safe_verify(v, m, s, p):
    try:
        return bool(v.verify(m, s, p)), False
    except Exception:  # noqa: BLE001
        return False, True


def margin_lemmas():
    # L1: rho_w <= (1+mu) rho and n * C <= 4e6 with C >= 4e6 rho (1+mu)/CAP  =>  n rho_w <= CAP.
    rho, rw, n, c = z3.Reals('rho rho_w n c')
    capq = z3.Q(CAP.numerator, CAP.denominator)
    mu = z3.Q(MU.numerator, MU.denominator)
    s = z3.Solver()
    s.add(rho > 0, rw > 0, n >= 0, rw <= (1 + mu) * rho,
          c * capq >= BLOCK_WU * rho * (1 + mu), n * c <= BLOCK_WU, n * rw > capq)
    l1 = str(s.check())
    # L2: excess beyond (1+mu) can break the cap at the exact integer ceiling (rho = 1, rho_w = 13/10).
    s2 = z3.Solver()
    ni = z3.Int('ni')
    cc = c27(Fr(1))
    s2.add(ni >= 0, ni * cc <= BLOCK_WU, 10 * 5 * ni * 13 > 10 * 6 * H * 10)
    l2 = str(s2.check())
    return {'margin_lemma_within_mu_over_cap': l1, 'margin_counter_rho_w_1p3_over_cap': l2}


def block_over_cap(c_row, rho_w):
    s = z3.Solver()
    n = z3.Int('n')
    rw = math.ceil(rho_w * SCALE)
    s.add(n >= 0, n * c_row <= BLOCK_WU, 5 * n * rw > 6 * H * SCALE)
    return str(s.check())


def main():
    t_start = time.time()
    if CAP != Fr(2964, 5) or c27(Fr(1), Fr(0)) != 6748:
        fail('H/CAP/anchor drift')
    lem = margin_lemmas()
    lem_expected = {'margin_lemma_within_mu_over_cap': 'unsat', 'margin_counter_rho_w_1p3_over_cap': 'sat'}
    if lem != lem_expected:
        fail('margin lemma mismatch %r' % (lem,))
    log('margin lemmas: %r' % (lem,))

    sqi, slh = resolve(SQI_ALIASES), resolve(SLH_ALIASES)
    cpus = sorted(os.sched_getaffinity(0))
    cpu = cpus[len(cpus) // 2]
    os.sched_setaffinity(0, {cpu})
    log('pinned cpu %d; generating %s fixtures (budget %.0fs)' % (cpu, sqi, GEN_BUDGET_S))
    sq_rows, sq_gen_s = gen(sqi, KEYS_MAX, SIGS_PER_KEY, GEN_BUDGET_S)
    keys = sorted({r[0] for r in sq_rows})
    if len(keys) < MIN_KEYS or SIGS_PER_KEY < MIN_SIGS:
        fail('panel too small: %d keys' % len(keys))
    log('%d SQIsign keys x %d sigs in %.2fs; generating %s fixtures' % (len(keys), SIGS_PER_KEY, sq_gen_s, slh))
    sl_rows, sl_gen_s = gen(slh, SLH_KEYS, SLH_SIGS, 1e9)

    with oqs.Signature(sqi) as vq, oqs.Signature(slh) as vs:
        for rows, v, tag in ((sq_rows, vq, 'sqi'), (sl_rows, vs, 'slh')):
            for _, m, s, p in rows:
                if not v.verify(m, s, p):
                    fail('fixture rejected: ' + tag)
            _, m, s, p = rows[0]
            if v.verify(bytes([m[0] ^ 1]) + m[1:], s, p):
                fail('changed message accepted: ' + tag)

        log('interleaved timing: %d rounds (+1 warm-up)' % REPS)
        tq = [[] for _ in sq_rows]
        ts = [[] for _ in sl_rows]
        gc.collect()
        gc.disable()
        for r in range(REPS + 1):
            pairs = [(sq_rows, vq, tq), (sl_rows, vs, ts)]
            if r % 2:
                pairs.reverse()
            for rows, v, T in pairs:
                idx = list(range(len(rows)))
                if r % 2:
                    idx.reverse()
                for i in idx:
                    _, m, s, p = rows[i]
                    a = time.thread_time_ns()
                    ok = v.verify(m, s, p)
                    b = time.thread_time_ns()
                    if not ok:
                        fail('timed verification returned False')
                    if r > 0:
                        T[i].append(b - a)
        gc.enable()

        log('malleability gate: single-bit flips on %d signatures + structural mutants' % FLIP_SIGS)
        flips_tested = flips_accepted = flips_raised = 0
        accepted_examples = []
        reject_ns = []
        t_flip = time.time()
        complete = True
        for si in range(min(FLIP_SIGS, len(sq_rows))):
            _, m, s, p = sq_rows[si * SIGS_PER_KEY % len(sq_rows)]
            for bit in range(8 * len(s)):
                if time.time() - t_flip > FLIP_BUDGET_S:
                    complete = False
                    break
                mut = bytearray(s)
                mut[bit // 8] ^= 1 << (bit % 8)
                a = time.thread_time_ns()
                ok, raised = safe_verify(vq, m, bytes(mut), p)
                b = time.thread_time_ns()
                flips_tested += 1
                flips_raised += raised
                if ok:
                    flips_accepted += 1
                    if len(accepted_examples) < 8:
                        accepted_examples.append({'sig': si, 'byte': bit // 8, 'bit': bit % 8})
                else:
                    reject_ns.append(b - a)
            if not complete:
                break
        _, m, s, p = sq_rows[0]
        structural = {
            'zero': bytes(len(s)),
            'random': expand(DOMAIN + b'random-sig', len(s)),
            'truncated': s[:-1],
            'extended': s + b'\x00',
        }
        structural_result = {}
        for name, blob in structural.items():
            a = time.thread_time_ns()
            ok, raised = safe_verify(vq, m, blob, p)
            b = time.thread_time_ns()
            structural_result[name] = {'accepted': ok, 'raised': raised, 'thread_ns': b - a}
            if not ok:
                reject_ns.append(b - a)

    n = len(sq_rows)
    tA = [min(T[0::2]) for T in tq]
    tB = [min(T[1::2]) for T in tq]
    tmin = [min(T) for T in tq]
    slh_min = [min(T) for T in ts]
    t_slh = Fr(statistics.median(slh_min))
    med_all = statistics.median(tmin)
    medB = statistics.median(tB)

    picks = []
    for k in keys:
        idx = [i for i, row in enumerate(sq_rows) if row[0] == k]
        picks.append(max(idx, key=lambda i: tA[i]))
    held_out = [tB[j] / medB for j in picks]
    worst_B = max(tB[j] for j in picks)
    glob = max(range(n), key=lambda i: tA[i])
    corr = pearson(tA, tB)
    noise = statistics.median(max(a, b) / min(a, b) for a, b in zip(tA, tB))

    rr = [Fr(sum(T[r] for T in tq) * len(ts), sum(T[r] for T in ts) * len(tq)) for r in range(REPS)]
    r_max, r_min = max(rr), min(rr)
    rho_w = Fr(worst_B) / t_slh
    rho_raw = Fr(max(tmin)) / t_slh
    row = c27(r_max)
    n_block = BLOCK_WU // row
    cpu_ground_block = n_block * rho_w
    within_mu = rho_w <= (1 + MU) * r_max
    z_block = block_over_cap(row, rho_w)
    z_block_raw = block_over_cap(row, rho_raw)
    usefulness_still_fails = row > FAL_FIRST_USE_EFF

    valid_med = statistics.median(tmin)
    reject_med = statistics.median(reject_ns) if reject_ns else 0
    reject_max = max(reject_ns) if reject_ns else 0
    malleable = flips_accepted > 0 or any(v['accepted'] for v in structural_result.values())

    if within_mu and not malleable:
        verdict = ('R6.27-F1 not exploitable on this core: ground held-out rho %.4f <= (1+mu)*rho* %.4f; '
                   'mu absorbs grinding. Erratum R6.27.1a still recommended (define rho* per input).'
                   % (float(rho_w), float((1 + MU) * r_max)))
        severity = 'non-blocking (spec hygiene); 0 consensus bytes'
    else:
        parts = []
        if not within_mu:
            parts.append('grinding exceeds mu: rho_w %.4f > %.4f; ground block %.1f SLH-eq vs cap %.1f'
                         % (float(rho_w), float((1 + MU) * r_max), float(cpu_ground_block), float(CAP)))
        if malleable:
            parts.append('third-party malleability: %d bit flips + structural %r accepted'
                         % (flips_accepted, [k for k, v in structural_result.items() if v['accepted']]))
        verdict = 'R6.27-F1 CONFIRMED: ' + '; '.join(parts)
        severity = 'blocking for any future SQIsign row (row unregistered for v0.8); 0 consensus bytes to fix'

    out = {
        'finding': 'R6.27-F1',
        'target': 'SIT-BIP-0002 R6.27.1 rho* definition (round-mean over honest keys)',
        'status': 'PASS',
        'mechanisms': {'sqi': sqi, 'slh': slh},
        'pinned_cpu': cpu,
        'panel': {'sqi_keys': len(keys), 'sigs_per_key': SIGS_PER_KEY, 'slh_inputs': len(sl_rows),
                  'reps': REPS, 'sqi_gen_s': sq_gen_s, 'slh_gen_s': sl_gen_s,
                  'sqi_sig_B': len(sq_rows[0][2]), 'sqi_pk_B': len(sq_rows[0][3])},
        'per_input_ns': {'sqi_median': med_all, 'sqi_max': max(tmin), 'sqi_min': min(tmin),
                         'slh_median': float(t_slh), 'slh_max': max(slh_min)},
        'grinding': {
            'held_out_ratio_per_key': [round(x, 4) for x in held_out],
            'held_out_ratio_max': round(max(held_out), 4),
            'global_pick_held_out_ratio': round(tB[glob] / medB, 4),
            'split_half_pearson': round(corr, 4),
            'within_input_noise_ratio_median': round(noise, 4),
        },
        'rho': {'r627_round_mean_min': round(float(r_min), 4), 'r627_round_mean_max': round(float(r_max), 4),
                'ground_held_out': round(float(rho_w), 4), 'raw_per_input_max': round(float(rho_raw), 4),
                'ground_over_rstar': round(float(rho_w / r_max), 4), 'mu_allowance': 1.25},
        'row': {'c27_wu': row, 'checks_per_block': n_block,
                'ground_block_slh_eq': round(float(cpu_ground_block), 2), 'cap_slh_eq': float(CAP),
                'within_mu': within_mu, 'usefulness_gate_still_fails': usefulness_still_fails},
        'malleability': {'bit_flips_tested': flips_tested, 'bit_flips_accepted': flips_accepted,
                         'bit_flips_raised': flips_raised, 'coverage_complete': complete,
                         'accepted_examples': accepted_examples, 'structural': structural_result},
        'invalid_reject_ns': {'median': reject_med, 'max_single_shot': reject_max,
                              'max_over_valid_median': round(reject_max / valid_med, 4) if valid_med else None},
        'z3': dict(lem, ground_block_over_cap=z_block, raw_max_block_over_cap=z_block_raw),
        'z3_expected_fixed': lem_expected,
        'z3_version': z3.get_version_string(),
        'erratum': ('R6.27.1a (0 B): rho*_k is the held-out per-input maximum over a grinding panel '
                    '(>= 8 keys x >= 8 signatures, split-half scored) or a constant-time verify argument; '
                    'admission also requires 0 accepted single-bit / structural signature mutations.'),
        'verdict': verdict,
        'severity': severity,
        'sit_bip_0501': 'veto unchanged: SR1-F29c open pending R7.19.4d',
        'runtime_s': round(time.time() - t_start, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS: ' + verdict)


if __name__ == '__main__':
    main()
