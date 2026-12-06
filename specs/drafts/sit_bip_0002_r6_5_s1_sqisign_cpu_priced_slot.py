#!/usr/bin/env python3
# SIT-BIP-0002 R6.5-S1: CPU-priced SQIsign slot test for the committed-key PQ tapleaf.
# Question: once SQIsign verification is charged against the same block CPU budget that
# prices ML-DSA-44 at its frozen 3,907 WU, can one block still carry 256 SQIsign inputs
# whose cached-key signatures fit in 50,000 relay bytes (Grand Challenge A target)?
# Exit 0 = every measurement and consistency check passed. The verdict may be ADMIT or EXCLUDE.
import os, sys, json, time, math, hashlib, statistics, itertools, warnings
warnings.filterwarnings('ignore')
import oqs
import z3

BLOCK_WU = 4_000_000
ML_ALG, FALCON_ALG = 'ML-DSA-44', 'Falcon-padded-512'
ML_CHARGE, FALCON_CHARGE = 3907, 1471
T2245_NATIVE_ML_NS = 15691
N, TARGET, BYTE_BUDGET = 64, 256, 50_000

RULES = [
    'S1.1 Candidate algorithm: the smallest enabled liboqs SQIsign variant in the SIT-BIP-0002 committed-key tapleaf; key commitment unchanged.',
    'S1.2 Charge = max(alg witness WU, C) where C is the smallest integer with floor(4,000,000/C) * t_alg <= floor(4,000,000/3,907) * t_ML on the slowest supported core.',
    'S1.3 t_ML is the lower of the measured and T2245 native ML-DSA-44 time; t_alg includes call overhead (both bias toward overcharging).',
    'S1.4 Admission requires >= 256 inputs per block at the charge AND 256 cached-key signatures <= 50,000 B; otherwise excluded, 0 consensus bytes.',
    'S1.5 Frozen v1.2 charges (Falcon 1,471 / FE-1 1,641 / ML-DSA-44 3,907 / SLH-DSA 28,105 WU) are unchanged by this rule.',
]


def pin():
    try:
        cpus = sorted(os.sched_getaffinity(0))
        c = cpus[len(cpus) // 2]
        os.sched_setaffinity(0, {c})
        return c
    except Exception:
        return None


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def sqisign_candidates():
    out = []
    for m in oqs.get_enabled_sig_mechanisms():
        if 'sqisign' in m.lower():
            with oqs.Signature(m) as s:
                d = s.details
            out.append((int(d['length_signature']), int(d['length_public_key']), m))
    return sorted(out)


def fixture(alg, seed):
    items = []
    for i in range(N):
        msg = hashlib.sha256(('SIT-S1|%s|%d|%d' % (alg, seed, i)).encode()).digest()
        with oqs.Signature(alg) as s:
            pk = s.generate_keypair()
            sig = s.sign(msg)
        items.append((msg, bytes(sig), bytes(pk)))
    return items


def run(v, items):
    ok = True
    t0 = time.perf_counter_ns()
    for m, s, p in items:
        ok = bool(v.verify(m, s, p)) and ok
    return time.perf_counter_ns() - t0, ok


def price(t_alg_ns, t_ml_ref_ns):
    budget = (BLOCK_WU // ML_CHARGE) * t_ml_ref_ns
    n_max = budget // t_alg_ns
    if n_max == 0:
        return None, 0, budget
    return BLOCK_WU // (n_max + 1) + 1, n_max, budget


def main():
    t_start = time.time()
    checks, fails = [], []

    def check(name, cond):
        checks.append(name)
        if not cond:
            fails.append(name)

    core = pin()
    cands = sqisign_candidates()
    check('sqisign_enabled_in_liboqs', len(cands) > 0)
    if not cands:
        print(json.dumps({'failures': fails}))
        print('FAIL: no SQIsign mechanism enabled')
        sys.exit(1)
    sig_len, pk_len, SQI = cands[0]
    algs = [ML_ALG, FALCON_ALG, SQI]
    fx = {a: fixture(a, 2248 + k) for k, a in enumerate(algs)}
    ver = {a: oqs.Signature(a) for a in algs}

    for a in algs:
        _, ok = run(ver[a], fx[a])
        check('all_valid_verify:' + a, ok)
    sq = fx[SQI]
    check('sqisign_sig_len_le_declared', all(len(s) <= sig_len for _, s, _ in sq))
    check('sqisign_pk_len_eq_declared', all(len(p) == pk_len for _, _, p in sq))
    wrong = sum(bool(ver[SQI].verify(hashlib.sha256(m).digest(), s, p)) for m, s, p in sq)
    check('sqisign_wrong_digest_rejected', wrong == 0)
    swapped = sum(bool(ver[SQI].verify(m, s, sq[(i + 1) % N][2])) for i, (m, s, p) in enumerate(sq))
    check('sqisign_wrong_key_rejected', swapped == 0)
    flipped = 0
    for i, (m, s, p) in enumerate(sq):
        b = bytearray(s)
        b[(i * 37) % len(b)] ^= 1 << (i % 8)
        flipped += bool(ver[SQI].verify(m, bytes(b), p))

    for a in algs:
        run(ver[a], fx[a])
    per = {a: [] for a in algs}
    for order in itertools.permutations(algs):
        for a in order:
            ns, ok = run(ver[a], fx[a])
            check('timed_pass_valid:' + a, ok)
            per[a].append(ns / N)
    med = {a: statistics.median(per[a]) for a in algs}
    paired = statistics.median([per[SQI][i] / per[ML_ALG][i] for i in range(len(per[SQI]))])

    t_sqi = math.ceil(med[SQI])
    t_ml_ref = min(math.floor(med[ML_ALG]), T2245_NATIVE_ML_NS)
    c_ml_rule, _, _ = price(t_ml_ref, t_ml_ref)
    check('ml_anchor_reproduces_3907', c_ml_rule == ML_CHARGE)
    c_sqi, nmax_sqi, budget = price(t_sqi, t_ml_ref)
    c_fal_rule, _, _ = price(math.ceil(med[FALCON_ALG]), t_ml_ref)
    wit_sqi = cs(sig_len) + sig_len + cs(pk_len) + pk_len

    z3res = {}
    if c_sqi is not None:
        check('charge_minimal_cover_integer', BLOCK_WU // c_sqi <= nmax_sqi and (c_sqi == 1 or BLOCK_WU // (c_sqi - 1) > nmax_sqi))
        n = z3.Int('n')
        s1 = z3.Solver()
        s1.add(n >= 0, n * c_sqi <= BLOCK_WU, n * t_sqi > budget)
        s2 = z3.Solver()
        s2.add(n >= 0, n * (c_sqi - 1) <= BLOCK_WU, n * t_sqi > budget)
        z3res = {'charge_covers_budget': str(s1.check()), 'one_less_breaks_budget': str(s2.check()) if c_sqi > 1 else 'n/a'}
        check('z3_charge_covers', z3res['charge_covers_budget'] == 'unsat')
        check('z3_charge_minimal', c_sqi == 1 or z3res['one_less_breaks_budget'] == 'sat')
        charge = max(wit_sqi, c_sqi)
        cap = BLOCK_WU // charge
    else:
        charge, cap = None, 0

    bytes_cached = TARGET * sig_len
    bytes_cold = TARGET * (cs(sig_len) + sig_len + cs(pk_len) + pk_len)
    fits_block = cap >= TARGET
    fits_bytes = bytes_cached <= BYTE_BUDGET
    if fits_block and fits_bytes:
        verdict = 'SIT0002_S1_SQISIGN_ADMISSIBLE_256_PER_BLOCK'
    else:
        verdict = 'SIT0002_S1_SQISIGN_EXCLUDED_CPU_PRICED'

    out = {
        'spec': 'SIT-BIP-0002 R6.5-S1',
        'rules': RULES,
        'pinned_cpu': core,
        'sqisign_candidates': [{'alg': m, 'sig_B': s, 'pk_B': p} for s, p, m in cands],
        'sqisign_alg': SQI,
        'sig_B': sig_len, 'pk_B': pk_len, 'alg_witness_wu': wit_sqi,
        'median_ns_per_verify': {a: round(med[a], 1) for a in algs},
        'median_paired_sqi_over_ml': round(paired, 3),
        't_ml_ref_ns': t_ml_ref, 't_sqi_ns': t_sqi,
        'block_cpu_budget_ns': budget,
        'sqi_checks_per_block_max': nmax_sqi,
        'charge_cpu_wu': c_sqi, 'charge_wu': charge,
        'sqi_inputs_per_block': cap,
        'blocks_for_256': (math.ceil(TARGET / cap) if cap else None),
        'falcon_rule_charge_wu_informational': c_fal_rule,
        'falcon_frozen_charge_wu': FALCON_CHARGE,
        'falcon_inputs_per_block_frozen': BLOCK_WU // FALCON_CHARGE,
        'ml_inputs_per_block_frozen': BLOCK_WU // ML_CHARGE,
        'relay_256': {'cached_keys_B': bytes_cached, 'cold_inline_B': bytes_cold, 'budget_B': BYTE_BUDGET,
                      'falcon_cached_B': TARGET * 666, 'ml_cached_B': TARGET * 2420},
        'sqisign_bitflip_accepted_informational': flipped,
        'z3': dict(z3res, version=z3.get_version_string()),
        'checks_passed': len(checks) - len(fails), 'checks_total': len(checks),
        'failures': fails,
        'verdict': verdict,
        'scope': 'liboqs via Python on one pinned host core; ML anchor min(measured, T2245 native). Relay bytes exclude digests, ordering and framing. 0 consensus bytes; frozen v1.2 table unchanged. No Core acceptance test.',
        'runtime_s': round(time.time() - t_start, 2),
    }
    print(json.dumps(out, indent=1))
    print(('PASS' if not fails else 'FAIL') + ': SIT-BIP-0002 R6.5-S1 | %s | %s sig %d B pk %d B | verify %.0f ns vs ML %.0f ns (ref %d) | charge %s WU | %d/block | 256 cached %d B' % (verdict, SQI, sig_len, pk_len, med[SQI], med[ML_ALG], t_ml_ref, charge, cap, bytes_cached))
    sys.exit(1 if fails else 0)


if __name__ == '__main__':
    main()
