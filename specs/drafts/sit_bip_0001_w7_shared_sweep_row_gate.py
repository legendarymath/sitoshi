#!/usr/bin/env python3
'''SIT-BIP-0001 W7: which single check should authorize a shared sweep? (0 consensus bytes)

Why. Turn 2161 measured one shared SQIsign check against one Falcon check per input. SQIsign was
smaller at every tested size and faster from n = 256. Its scope note leaves consensus pricing out.
A wallet reading that result could pick SQIsign for sweeps. This gate prices the shared check the
way SIT-BIP-0002 prices every row and compares it with every admitted shared alternative,
including one shared Falcon check, which Turn 2161 also measured.

Rule W7 (wallet and table policy, 0 consensus bytes, frozen v1.2 table unchanged):
  W7.1 A shared sweep authorization is one PQ check over the sweep commitment. Its charged weight is
       max(check item bytes, row charge), as for any SIT-BIP-0002 check.
  W7.2 A new row k is priced at Falcon density: C_k = ceil(1471 * rho_k), rho_k = worst measured
       t_k / t_Falcon-padded-512 on the same core, taking the larger of this run and the archived
       native Turn 2161 ratio. Falcon then stays the densest check, so the R6.5.F block maximum is
       unchanged (Z3 below).
  W7.3 Usefulness (R6.27.2 applied to the sweep class): row k is registered for sweeps only if its
       charged weight, using the most favourable measured rho, is below the best admitted option at
       some sweep size n: shared Falcon, shared ML-DSA-44, or n per-input Falcon checks (one
       disclosure, then n-1 key references).
  W7.4 Wallets authorize multi-input sweeps with the cheapest registered shared row.

Checks: real liboqs keys and signatures over sweep commitments for n = 1, 16, 64, 256, 1024.
Changed-sweep, wrong-key and flipped-byte controls must reject. Timing is paired on one core with
alternating order. Z3 shows that the W7.2 charge keeps every Falcon+SQIsign block inside the
Falcon density line and that byte-only pricing does not. Python binding overhead inflates
Falcon's time more than SQIsign's, so this run's rho underestimates the native ratio, which
favours SQIsign in W7.3. Exit 0 iff every integrity check holds. The verdict reports the W7.3
outcome either way.
'''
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

T0 = time.time()
BLOCK = 4_000_000
FROZEN = {'FA': 1471, 'FE': 1641, 'ML': 3907, 'SLH': 28105}
ALG = {'FA': 'Falcon-padded-512', 'ML': 'ML-DSA-44'}
T2161_RATIO_1024 = Fr('0.1018515663')   # shared SQIsign / per-input Falcon over 1,024 checks, native C++
T2161_SQ_US = Fr('3930.078667')         # native shared SQIsign check, median us
T2161_RHO = T2161_RATIO_1024 * 1024
SIZES = (1, 16, 64, 256, 1024)
TRIALS = 3
ROUNDS = 9
K = {'FA': 300, 'ML': 300, 'SQ': 6}
checks = {}


def log(msg):
    sys.stderr.write('[w7 %6.2fs] %s\n' % (time.time() - T0, msg))
    sys.stderr.flush()


def need(name, cond):
    checks[name] = bool(cond)
    return bool(cond)


def up6(x):
    return Fr(math.ceil(Fr(x) * 10 ** 6), 10 ** 6)


def dn6(x):
    return Fr(math.floor(Fr(x) * 10 ** 6), 10 ** 6)


def pick_sqisign():
    found = []
    for name in oqs.get_enabled_sig_mechanisms():
        if 'sqisign' not in name.lower():
            continue
        with oqs.Signature(name) as s:
            d = s.details
            if int(d['claimed_nist_level']) == 1:
                found.append((int(d['length_signature']), int(d['length_public_key']), name))
    return min(found)[2] if found else None


def sweep_digest(n, trial):
    h = hashlib.sha256(b'Sitoshi/W7/shared-sweep/v1')
    h.update(n.to_bytes(4, 'little') + trial.to_bytes(4, 'little'))
    for i in range(n):
        h.update(hashlib.sha256(b'outpoint' + n.to_bytes(4, 'little') + trial.to_bytes(4, 'little') + i.to_bytes(4, 'little')).digest())
        h.update((100_000 + i).to_bytes(8, 'little'))
    h.update(bytes([0x52, 0x20]) + bytes(32))
    return h.digest()


class Key:
    def __init__(self, alg):
        self.alg = alg
        self.signer = oqs.Signature(alg)
        self.pk = self.signer.generate_keypair()
        self.verifier = oqs.Signature(alg)

    def sign(self, m):
        return self.signer.sign(m)

    def ok(self, m, sig, pk=None):
        try:
            return bool(self.verifier.verify(m, sig, self.pk if pk is None else pk))
        except Exception:
            return False


def timed(key, fx, k):
    bad = 0
    t = time.thread_time_ns()
    for i in range(k):
        m, s = fx[i % len(fx)]
        bad += not key.ok(m, s)
    return (time.thread_time_ns() - t) / k, bad


def z3_block(c_sq, rho):
    nf, ns = z3.Ints('nf ns')
    s = z3.Solver()
    s.add(nf >= 0, ns >= 0, FROZEN['FA'] * nf + c_sq * ns <= BLOCK)
    s.add(FROZEN['FA'] * (rho.denominator * nf + rho.numerator * ns) > rho.denominator * BLOCK)
    return str(s.check())


def finish(rc, verdict):
    fails = [k for k, v in checks.items() if not v]
    rc['checks'] = checks
    rc['fails'] = fails
    rc['verdict'] = 'W7_FAIL' if fails else verdict
    rc['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(rc, indent=1, default=str))
    print(('PASS' if not fails else 'FAIL') + ': W7 | ' + rc['verdict'] + ' | ' + json.dumps(rc.get('headline', {}), default=str) + ' | failed ' + str(fails))
    return 1 if fails else 0


def main():
    ver = getattr(oqs, 'oqs_version', lambda: 'unknown')()
    rc = {'spec': 'SIT-BIP-0001 W7: shared-sweep row gate (0 consensus bytes; frozen v1.2 table unchanged)', 'liboqs': ver}
    sq = pick_sqisign()
    if not need('S0_sqisign_level1_enabled', sq is not None):
        return finish(rc, 'W7_FAIL')
    ALG['SQ'] = sq
    rc['algorithms'] = dict(ALG)
    cpu = sorted(os.sched_getaffinity(0))[0]
    os.sched_setaffinity(0, {cpu})
    rc['cpu'] = cpu
    keys = {a: Key(ALG[a]) for a in ('FA', 'ML', 'SQ')}
    other = {a: Key(ALG[a]) for a in keys}
    fx = {a: [] for a in keys}
    neg = {a: 0 for a in keys}
    for n in SIZES:
        for t in range(TRIALS):
            m = sweep_digest(n, t)
            changed = sweep_digest(n, t + 1000)
            for a, key in keys.items():
                sig = key.sign(m)
                fx[a].append((m, sig))
                flip = bytearray(sig)
                flip[len(flip) // 2] ^= 1
                neg[a] += int(key.ok(changed, sig)) + int(key.ok(m, sig, other[a].pk)) + int(key.ok(m, bytes(flip)))
    need('F1_all_honest_shared_checks_verify', all(keys[a].ok(m, s) for a in keys for m, s in fx[a]))
    need('F2_negative_controls_all_reject', all(v == 0 for v in neg.values()))
    need('F3_distinct_sweep_digests', len({m for m, _ in fx['FA']}) == len(SIZES) * TRIALS)
    sig_len = {a: max(len(s) for _, s in fx[a]) for a in keys}
    pk_len = {a: len(keys[a].pk) for a in keys}
    items = {a: pk_len[a] + sig_len[a] for a in keys}
    need('F4_falcon_padded_897_666', sig_len['FA'] == 666 and pk_len['FA'] == 897)
    rc['item_bytes'] = {'pk': pk_len, 'sig_max': sig_len, 'pk_plus_sig': items}
    log('fixtures %d per scheme | items %s | neg %s' % (len(fx['FA']), items, neg))

    per = {a: [] for a in keys}
    bad = 0
    order = ['FA', 'ML', 'SQ']
    for r in range(ROUNDS + 1):
        for a in (order if r % 2 == 0 else order[::-1]):
            t, b = timed(keys[a], fx[a], K[a])
            bad += b
            if r:
                per[a].append(t)
    need('T1_timed_verifies_all_true', bad == 0)
    rho_sq = [per['SQ'][i] / per['FA'][i] for i in range(ROUNDS)]
    rho_ml = [per['ML'][i] / per['FA'][i] for i in range(ROUNDS)]
    need('T2_sqisign_slower_than_falcon_every_round', min(rho_sq) > 1)
    rho_hi = max(up6(max(rho_sq)), up6(T2161_RHO))
    rho_lo = min(dn6(min(rho_sq)), dn6(T2161_RHO))
    c_hi = math.ceil(FROZEN['FA'] * rho_hi)
    c_lo = math.ceil(FROZEN['FA'] * rho_lo)
    med_us = {a: statistics.median(per[a]) / 1000 for a in keys}
    rc['timing'] = {'median_us_per_verify_python': {a: round(med_us[a], 3) for a in keys},
                    'rho_sq_python_rounds': [round(x, 3) for x in rho_sq],
                    'rho_ml_python_median': round(statistics.median(rho_ml), 4),
                    'rho_sq_t2161_native': round(float(T2161_RHO), 3),
                    'rho_price_hi': str(rho_hi), 'rho_gate_lo': str(rho_lo)}
    log('rho SQ python %.2f..%.2f native %.2f | C_hi %d C_lo %d' % (min(rho_sq), max(rho_sq), float(T2161_RHO), c_hi, c_lo))

    # W7.2 block safety
    z_priced = z3_block(c_hi, rho_hi)
    z_bytes = z3_block(items['SQ'], rho_lo)
    rc['z3'] = {'priced_mixed_block_beyond_falcon_line': z_priced, 'byte_only_mixed_block_beyond_falcon_line': z_bytes}
    need('Z1_priced_sqisign_mixed_block_unsat', z_priced == 'unsat')
    need('Z2_neg_byte_only_sqisign_sat', z_bytes == 'sat')
    need('Z3_falcon_stays_densest', Fr(c_hi) >= FROZEN['FA'] * rho_hi)
    byte_only_x = Fr(BLOCK // items['SQ']) * rho_lo * FROZEN['FA'] / BLOCK
    priced_x = Fr(BLOCK // c_hi) * rho_hi * FROZEN['FA'] / BLOCK
    need('Z4_priced_block_within_falcon_line', priced_x <= 1)

    # W7.3 usefulness
    fa_ref = max(sig_len['FA'], FROZEN['FA'])
    fa_first = max(items['FA'], FROZEN['FA'])
    shared = {'shared_falcon': fa_first, 'shared_ml_dsa_44': max(items['ML'], FROZEN['ML'])}
    sq_lo = max(items['SQ'], c_lo)
    sq_hi = max(items['SQ'], c_hi)
    rows = []
    for n in SIZES:
        per_input = fa_first + (n - 1) * fa_ref
        best = min(list(shared.values()) + [per_input])
        row = {'n': n, 'per_input_falcon_WU': per_input}
        row.update({k + '_WU': v for k, v in shared.items()})
        row.update({'shared_sqisign_WU_gate': sq_lo, 'shared_sqisign_WU_priced': sq_hi,
                    'best_admitted_WU': best, 'sqisign_registers': sq_lo < best})
        rows.append(row)
    registered = any(r['sqisign_registers'] for r in rows)
    n_cross = next((n for n in range(1, 1 << 20) if sq_lo < fa_first + (n - 1) * fa_ref), None)
    target = min(shared.values())
    rho_be = Fr(target - 1, FROZEN['FA'])
    fa_native_us = T2161_SQ_US / T2161_RHO
    need('U1_shared_falcon_never_above_per_input', all(r['shared_falcon_WU'] <= r['per_input_falcon_WU'] for r in rows))
    rc['usefulness_rows'] = rows
    rc['break_even'] = {'target_WU': target, 'rho_break_even': round(float(rho_be), 6),
                        'sqisign_verify_us_needed_native': round(float(rho_be * fa_native_us), 2),
                        'falcon_verify_us_native_derived_t2161': round(float(fa_native_us), 2),
                        'speedup_needed_vs_t2161': round(float(T2161_RHO / rho_be), 1),
                        'sqisign_beats_per_input_falcon_from_n': n_cross}
    rc['block'] = {'sqisign_checks_per_block_priced': BLOCK // c_hi, 'priced_x_falcon_line': round(float(priced_x), 6),
                   'byte_only_checks_per_block': BLOCK // items['SQ'], 'byte_only_x_falcon_line': round(float(byte_only_x), 2)}
    rc['bytes_saved_vs_shared_falcon'] = items['FA'] - items['SQ']
    rc['headline'] = {'sqisign': sq, 'items_B': items, 'C_sq_priced': c_hi, 'C_sq_gate': c_lo,
                      'shared_falcon_WU': shared['shared_falcon'], 'shared_ml_WU': shared['shared_ml_dsa_44'],
                      'registers': registered, 'rho_break_even': round(float(rho_be), 6),
                      'byte_only_x': round(float(byte_only_x), 2), 'n_cross_per_input': n_cross}
    rc['scope'] = ('Check items only; CompactSize framing and the common stripped input bytes are identical across options and omitted. '
                   'Python rho underestimates native rho because binding overhead inflates the faster Falcon call; the W7.3 gate uses the lower of the two and the W7.2 price the higher. '
                   'One x86 core. 0 consensus bytes; frozen v1.2 table unchanged.')
    verdict = 'W7_SQISIGN_SHARED_ROW_REGISTERS' if registered else 'W7_SQISIGN_NOT_REGISTERED_SHARED_FALCON_DOMINATES'
    return finish(rc, verdict)


if __name__ == '__main__':
    sys.exit(main())
