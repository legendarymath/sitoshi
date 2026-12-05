'''SIT-BIP-0501 R6: SR-1 batch receipts (SR-B), and the solo floor that motivates them.

Responds to the R5 frontier (Turn 1174): Booleanity alone needs >= 126,040 B under the
normative Johnson accounting, against a 29,999 B target.

Rule text (normative unless marked informative):
R6.1 Solo floor (informative). A solo SR-1 proof contains its Booleanity FRI, so R5 bounds
     it from below. VOLE-in-the-head carriers repeat the witness correction tau times with
     tau*k + g >= 224 (Grover on the Delta challenge, grinding credited g/2 quantum). For the
     measured Turn 1152 circuit, Z3 shows no tau >= 1, k <= 64, g <= 32 fits 29,999 B.
     ZKBoo was closed at Turn 1150 (5,283,150 B view floor). A solo proof stays valid at any size.
R6.2 Batch receipt SR-B. One witness record carries an aggregate proof pi_B and N 64-byte
     owner records (stmt_i || spend_i). pi_B is a STARK under R5.1 (q*L*s + g >= 224,
     s = 1/2) attesting that for every i a valid R5 SR-1 proof exists for stmt_i bound to
     spend_i. spend_i is the BIP-341 signature message of input i under
     SIGHASH_SINGLE|ANYONECANPAY (own outpoint and amount, paired output i), so an aggregator
     can assemble inputs freely but cannot redirect or reprice any owner.
R6.3 Permissionless. Anyone holding the public, zero-knowledge inner proofs may aggregate.
     There is no key, committee or registry. N = 1 is always valid, so an aggregator can
     delay an owner but never block one.
R6.4 Weight. pi_B is charged once as witness bytes; each owner record is charged per input.
     The CPU charge for pi_B is fixed from the measured native verifier (R6.5).
R6.5 Activation gate. A native aggregate prover must report A(N) bytes and verify ms. This
     script derives a necessary condition only: A(N) is at least a one-column FRI over a
     trace with >= 64 rows per SHA-256 compression and >= 24 rows per Keccak-f permutation
     executed by the inner R5 verifier (counted live). All field arithmetic is ignored.
     Per-owner bytes are then >= ceil(A_lower(N)/N) + 64.
'''
import hashlib
import importlib.util
import json
import statistics
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
FRI_SRC = ROOT / 'implementation' / 'crypto' / 'sr1_fri_boolean_trace_openings.py'
VOLE_SRC = ROOT / 'implementation' / 'crypto' / 'sr1_vole_hmac_correction_budget.py'
R5_SRC = ROOT / 'specs' / 'drafts' / 'sit_bip_0501_r5_fri_query_rule.py'
TARGET = 224
BUDGET = 29999
BLOCK_WU = 4000000
STMT = 64
NONCE = 8
G = 32
RATES = (8, 16, 32, 64)
FINAL = 32
SHA_ROWS = 64
KECCAK_ROWS = 24
T1160_SAVED_BYTES = 333
T1150_ZKBOO_BYTES = 5283150
R5_JOHNSON_BEST = 126040
NS = tuple(1 << i for i in range(11))
SAMPLES = 8
REFERENCE_SIZES = {'budget_29999': 29999, 'slh_dsa_128s_7856': 7856, 'ml_dsa_44_2420': 2420}
START = time.time()


def log(msg):
    print('[r6 %7.2fs] %s' % (time.time() - START, msg), file=sys.stderr, flush=True)


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def lg(rate):
    return rate.bit_length() - 1


def queries_johnson(rate, g=G):
    return -(-2 * (TARGET - g) // lg(rate))


def next_pow2(x):
    return 1 << (x - 1).bit_length()


def distinct_rows(seed, stride, q):
    # R5.3 sampler; also returns the number of SHA-256 draws the verifier must repeat.
    require(q <= stride, 'more queries than rows')
    chosen, i = set(), 0
    while len(chosen) < q:
        chosen.add(int.from_bytes(hashlib.sha256(seed + i.to_bytes(4, 'little')).digest()[:8], 'little') % stride)
        i += 1
    return sorted(chosen), i


def sim_bytes(n, rate, rows):
    # Byte count of the Turn 1163 shared-path serializer, computed from query indexes alone.
    length, bound, pos, total = rate * n, n, rows, 0
    while bound > FINAL:
        stride = length // 4
        idx = sorted({i % stride for i in pos})
        total += 32 + 128 * len(idx)
        active, width = set(idx), stride
        while width > 1:
            total += 32 * sum(1 for i in active if (i ^ 1) not in active)
            active = {i // 2 for i in active}
            width //= 2
        pos, length, bound = idx, length // 4, bound // 4
    return total + 32 * bound


def sampled(n, rate, q, tag):
    sizes = []
    for s in range(SAMPLES):
        seed = hashlib.sha256(tag + bytes([s])).digest()
        sizes.append(sim_bytes(n, rate, distinct_rows(seed, rate * n // 4, q)[0]) + NONCE)
    return min(sizes), statistics.median_high(sizes), max(sizes)


def fixture(mod):
    seed = hashlib.sha512(mod.DOMAIN + b'public fixture').digest()
    coords, mac = mod.hmac_trace(seed)
    n = 1 << (len(coords) - 1).bit_length()
    return list(coords) + [0] * (n - len(coords)), n, mac


def fri_worker(rate, instrument):
    mod = load(FRI_SRC, 'sr1_r6_rate%d' % rate)
    q = queries_johnson(rate)
    mod.RATE, mod.QUERIES = rate, q
    live_seed = hashlib.sha256(b'Sitoshi/SR1/R6/live' + bytes([rate])).digest()
    draws = {'n': 0}

    def positions(state, length):
        rows, used = distinct_rows(live_seed, length // 4, q)
        draws['n'] = used
        return rows

    mod.positions = positions
    values, n, mac = fixture(mod)
    t0 = time.thread_time_ns()
    inst = mod.commit(values)
    prove_ms = (time.thread_time_ns() - t0) / 1e6
    layers, rem, pos = inst
    wire, parts = mod.serialize(inst, True)
    require(sim_bytes(n, rate, pos) == len(wire), 'simulator differs on live proof')
    checks = []
    for s in range(4):
        rows = distinct_rows(hashlib.sha256(b'Sitoshi/SR1/R6/check' + bytes([rate, s])).digest(), rate * n // 4, q)[0]
        real = len(mod.serialize((layers, rem, rows), True)[0])
        checks.append({'real': real, 'sim': sim_bytes(n, rate, rows)})
        require(real == checks[-1]['sim'], 'simulator differs at rate %d' % rate)
    root = layers[0][1][-1][0]
    out = {'rate': rate, 'queries': q, 'grind_bits_assumed': G, 'padded_n': n, 'fixture_hmac': mac.hex(),
           'wire_bytes_plus_nonce': len(wire) + NONCE, 'parts_bytes': parts,
           'prove_thread_ms': round(prove_ms, 1), 'simulator_checks': checks}
    if instrument:
        counts = {'sha_blocks': 0, 'keccak_perms': 0}
        base_digest, base_challenge = mod.digest, mod.challenge

        def counted_digest(data):
            counts['sha_blocks'] += (len(data) + 9 + 63) // 64
            return base_digest(data)

        def counted_challenge(state, label):
            counts['keccak_perms'] += (len(mod.DOMAIN) + len(label) + len(state)) // 136 + 1
            return base_challenge(state, label)

        mod.digest, mod.challenge = counted_digest, counted_challenge
        t0 = time.thread_time_ns()
        mod.verify(wire, n, root, True)
        verify_ms = (time.thread_time_ns() - t0) / 1e6
        mod.digest, mod.challenge = base_digest, base_challenge
        dl = len(mod.DOMAIN)
        # R5.2 grinding check (DOMAIN|grind|g|state|nonce), query seed, and R5.3 row draws.
        extra = (dl + 46 + 9 + 63) // 64 + (dl + 45 + 9 + 63) // 64 + draws['n']
        counts['sha_blocks'] += extra
        try:
            mod.verify(wire[:-1] + bytes([wire[-1] ^ 1]), n, root, True)
            raise RuntimeError('tampered proof accepted')
        except ValueError as error:
            control = str(error)
        out['inner_verifier'] = dict(counts, r5_grind_seed_draw_blocks=extra,
                                     verify_thread_ms=round(verify_ms, 2), tamper_control=control)
    return out


def vole_worker():
    mod = load(VOLE_SRC, 'sr1_r6_vole')
    t0 = time.thread_time_ns()
    circ, outputs, cut = mod.build()
    ell = len(circ.slots)
    ands = sum(1 for kind, _, _ in circ.nodes if kind == 'A')
    require(ands == ell - 512, 'slot accounting')
    require(len(outputs) == 512, 'digest width')
    return {'correction_bits': ell, 'and_gates': ands, 'inner_slots': cut,
            'build_thread_ms': round((time.thread_time_ns() - t0) / 1e6, 1)}


def vole_floor(ell):
    rows = []
    for g in (0, 20, 32):
        for k in range(1, 17):
            tau = -(-(TARGET - g) // k)
            rows.append({'k': k, 'grind_bits': g, 'tau': tau, 'floor_bytes': -(-tau * ell // 8),
                         'verifier_leaf_expansions': tau * ((1 << k) - 1)})
    return rows


def z3_vole(ell_min):
    tau, k, g = z3.Ints('tau k g')
    out = {}
    for label, kmax in (('k_le_16', 16), ('k_le_64', 64)):
        s = z3.Solver()
        s.add(tau >= 1, k >= 1, k <= kmax, g >= 0, g <= G, tau * k + g >= TARGET, tau * ell_min <= 8 * BUDGET)
        out['vole_fits_budget_112q_' + label] = str(s.check())
    s = z3.Solver()
    s.add(tau >= 1, tau * ell_min <= 8 * BUDGET, tau >= 3)
    out['vole_three_repetitions_fit'] = str(s.check())
    return out


def aggregate(r_in):
    table = []
    for N in NS:
        n_agg = next_pow2(N * r_in)
        best = None
        for rate in RATES:
            q = queries_johnson(rate)
            lo, med, hi = sampled(n_agg, rate, q, b'Sitoshi/SR1/R6/agg' + N.to_bytes(4, 'little') + bytes([rate]))
            row = {'rate': rate, 'queries': q, 'bytes_min': lo, 'bytes_median': med, 'bytes_max': hi}
            if best is None or lo < best['bytes_min']:
                best = row
        per_owner = -(-best['bytes_min'] // N) + STMT
        table.append({'owners': N, 'trace_rows_lower': N * r_in, 'padded_rows': n_agg,
                      'lde_points': best['rate'] * n_agg, 'aggregate_lower': best,
                      'per_owner_lower_bytes': per_owner,
                      'block_share_of_aggregate': round((best['bytes_min'] + N * STMT) / BLOCK_WU, 5)})
    return table


def z3_boundary(table, cap):
    star = next((i for i, r in enumerate(table) if r['per_owner_lower_bytes'] <= cap), None)
    if star is None:
        return None, {}
    N, A = z3.Ints('N A')
    out = {}
    row = table[star]
    s = z3.Solver()
    s.add(N == row['owners'], A == row['aggregate_lower']['bytes_min'], A <= N * (cap - STMT))
    out['first_fitting_N_sat'] = str(s.check())
    if star > 0:
        prev = table[star - 1]
        s = z3.Solver()
        s.add(N == prev['owners'], A == prev['aggregate_lower']['bytes_min'], A <= N * (cap - STMT))
        out['previous_N_unsat'] = str(s.check())
    return row['owners'], out


def main():
    log('R6: inner R5 verifier hash count, serializer model check, VOLE floor, SR-B lower bound')
    with ProcessPoolExecutor(max_workers=3) as pool:
        j8 = pool.submit(fri_worker, 8, False)
        j64 = pool.submit(fri_worker, 64, True)
        jv = pool.submit(vole_worker)
        r8, r64, vole = j8.result(), j64.result(), jv.result()
    require(r8['fixture_hmac'] == r64['fixture_hmac'], 'fixture mismatch')
    inner = r64['inner_verifier']
    r_in = SHA_ROWS * inner['sha_blocks'] + KECCAK_ROWS * inner['keccak_perms']
    log('live Johnson proofs: rate 1/8 q=%d %d B; rate 1/64 q=%d %d B (+nonce)' % (
        r8['queries'], r8['wire_bytes_plus_nonce'], r64['queries'], r64['wire_bytes_plus_nonce']))
    log('inner R5 verify: %d SHA-256 blocks, %d Keccak perms, %.1f ms -> >= %d AIR rows' % (
        inner['sha_blocks'], inner['keccak_perms'], inner['verify_thread_ms'], r_in))

    ell = vole['correction_bits']
    ell_min = ell - 8 * T1160_SAVED_BYTES
    require(3 * ell_min > 8 * BUDGET, 'VOLE claim needs tau_max <= 2')
    floors = vole_floor(ell_min)
    best_vole = min(floors, key=lambda r: (r['floor_bytes'], r['verifier_leaf_expansions']))
    zv = z3_vole(ell_min)
    for key in zv:
        require(zv[key] == 'unsat', 'z3 ' + key)
    log('VOLE: ell=%d (ell_min %d); best floor %d B at k=%d g=%d tau=%d' % (
        ell, ell_min, best_vole['floor_bytes'], best_vole['k'], best_vole['grind_bits'], best_vole['tau']))

    n0 = r64['padded_n']
    solo_rows = []
    for rate in RATES:
        q = queries_johnson(rate)
        lo, med, hi = sampled(n0, rate, q, b'Sitoshi/SR1/R6/solo' + bytes([rate]))
        solo_rows.append({'rate': rate, 'queries': q, 'bytes_min': lo, 'bytes_median': med, 'bytes_max': hi})
    solo = min(solo_rows, key=lambda r: r['bytes_min'])
    u_star = next(U for U in range(1, 10000) if -(-solo['bytes_min'] // U) + STMT <= BUDGET)

    table = aggregate(r_in)
    thresholds, zb = {}, {}
    for label, cap in REFERENCE_SIZES.items():
        n_star, checks = z3_boundary(table, cap)
        thresholds[label] = n_star
        zb[label] = checks
        for key, value in checks.items():
            require(value == ('sat' if key.startswith('first') else 'unsat'), 'z3 boundary ' + label + ' ' + key)
    for row in table:
        log('N=%5d rows>=%d padded 2^%d: A>=%d B (rate 1/%d q=%d), per owner >= %d B' % (
            row['owners'], row['trace_rows_lower'], row['padded_rows'].bit_length() - 1,
            row['aggregate_lower']['bytes_min'], row['aggregate_lower']['rate'],
            row['aggregate_lower']['queries'], row['per_owner_lower_bytes']))

    result = {
        'status': 'PASS',
        'spec': 'SIT-BIP-0501 R6: SR-B batch receipts and solo floor (R6.1-R6.5)',
        'responds_to': 'R5 frontier Turn 1174; Red-Team Turn 1168 SR1-F1/F2/F4 accounting retained',
        'sources': {'turn_1163_prover': sha(FRI_SRC), 'turn_1152_vole_circuit': sha(VOLE_SRC),
                    'r5_rule': sha(R5_SRC), 'self': sha(Path(__file__))},
        'soundness_rule': 'q*log2(b)/2 + g >= 224 (Johnson, normative), g = 32',
        'live_johnson_proofs': {'rate8': r8, 'rate64': r64},
        'inner_verifier_air_rows_lower': r_in,
        'rows_per_sha256_compression': SHA_ROWS, 'rows_per_keccak_perm': KECCAK_ROWS,
        'vole': {'circuit': vole, 'ell_min_after_turn_1160': ell_min, 'best_floor': best_vole,
                 'tau_max_within_budget': 8 * BUDGET // ell_min, 'floor_table': floors, 'z3': zv},
        'zkboo_floor_turn_1150': T1150_ZKBOO_BYTES,
        'solo_booleanity_lower': {'rows': solo_rows, 'best': solo, 'r5_reported_median': R5_JOHNSON_BEST,
                                  'single_owner_inputs_to_reach_budget': u_star},
        'sr_b_lower_bound_table': table,
        'smallest_N_not_excluded': thresholds,
        'z3_boundaries': zb,
        'z3_version': z3.get_version_string(),
        'scope': 'Necessary conditions only. Aggregate bytes are a one-column FRI lower bound over hash rows of the inner R5 verifier; field arithmetic, trace width, masking and HMAC transitions are excluded, so a real SR-B proof is larger. The serializer model is checked byte-exact against live Turn 1163 proofs at rates 1/8 and 1/64. VOLE floors count only tau witness corrections. Python thread CPU on one host.',
    }
    print(json.dumps(result, indent=1, sort_keys=True))
    print('PASS: R6 inner R5 verify = %d SHA-256 blocks + %d Keccak perms (>= %d rows); VOLE floor %d B (k=%d tau=%d), z3 unsat at <= %d B; solo Booleanity >= %d B; SR-B per-owner lower bound first <= %d B at N=%s' % (
        inner['sha_blocks'], inner['keccak_perms'], r_in, best_vole['floor_bytes'], best_vole['k'],
        best_vole['tau'], BUDGET, solo['bytes_min'], BUDGET, thresholds['budget_29999']))


if __name__ == '__main__':
    main()
