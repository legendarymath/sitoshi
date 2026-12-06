#!/usr/bin/env python3
'''Red-Team SR1-F36 audit of SIT-BIP-0501 R9 (Architect, Turn 1690).

Turn 1698 (SR1-F35) lower-bounded R9 verifier CPU from AES throughput alone.
Turns 1700 and 1707 have since measured verifier work on serialized R9 VOLE
openings (204,150 witness bits, 120 challenge bits, tau = 11/13/16):
  * Turn 1707: wire bytes and one-core CPU to verify serialized seed openings
    and rebuild all corrected columns (two verifier algorithms; best used).
  * Turn 1700: one-core CPU to rebuild columns from expanded leaves with two
    native implementations (best used as a floor).
Neither includes the QuickSilver / HMAC circuit check, so both UNDERSTATE the
full R9 verifier.

This gate re-measures the honest stock block P = max(H_i * t_i) on one pinned
core (H = 1024 ML-DSA-44 / 2306 Falcon-padded-512 / 496 SLH-DSA-128s) and for
each measured profile computes
  N     = floor(3,998,812 / B)          proofs per block at 1 WU/byte
  ratio = N * t / P                     worst-case block CPU vs honest
  W_req = ceil(4e6 * t / (1.2 * P))     linear per-proof debit for <= 1.2x
Z3 proves every weight W <= 399,580 admits N >= 10 proofs per block, so a
profile is relay-admissible (for ANY debit design that keeps the claim
standard) only if B <= 399,580 and 10 * t <= 1.2 * P.
'''
import json, math, os, sys, time, warnings
from pathlib import Path

warnings.filterwarnings('ignore')
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'implementation' / 'redteam'))
REPLAY = ROOT / 'benchmarks' / 'sr1h_r9_vole_opening_row_replay.json'
COLUMNS = ROOT / 'benchmarks' / 'sr1h_r9_vole_column_reconstruction.json'
WITNESS_BITS = 204150
PRIVATE_VARS_1704 = 306805  # Turn 1704 staged private hardened-derivation circuit variables
FRONTIER_BITS_1703 = 24000  # Turn 1703: 3,000-byte row fits a 30,000-byte wire
STD_CAP = 399580
BLOCK_CAP = 3998812
WU = 4000000
HONEST = {'ML-DSA-44': 1024, 'Falcon-padded-512': 2306, 'SLH-DSA-128s': 496}
CHARGE = {'ML-DSA-44': 3256, 'Falcon-padded-512': 1446, 'SLH-DSA-128s': 6721}
# Published PASS outputs, used only if the dataset files are absent on this host.
PUB_1707 = {11: (283345, 1385.62912, 1323.8511605), 13: (334511, 506.0876075, 501.6996995),
            16: (411260, 191.214542, 200.215513)}
PUB_1700 = {11: (183.079655, 93.0666095), 13: (64.351482, 35.455483), 16: (21.649003, 13.2578125)}
T0 = time.time()


def log(msg):
    print(f'[rt-sr1-f36 {time.time() - T0:6.2f}s] {msg}', flush=True)


def require(cond, msg):
    if not cond:
        print('FAIL: ' + msg, flush=True)
        sys.exit(1)


def lists_with(obj, key):
    if isinstance(obj, list):
        if obj and all(isinstance(x, dict) and key in x for x in obj):
            yield obj
        for x in obj:
            yield from lists_with(x, key)
    elif isinstance(obj, dict):
        for v in obj.values():
            yield from lists_with(v, key)


def load_replay():
    try:
        data = json.loads(REPLAY.read_text())
        for rows in lists_with(data, 'serialized_bytes'):
            out = {}
            for r in rows:
                tau = int(r.get('trees', r.get('tau')))
                cpu = r['median_cpu_ms']
                out[tau] = (int(r['serialized_bytes']), float(cpu['direct']), float(cpu['fold']))
            if set(out) >= {11, 13, 16}:
                return out, 'dataset ' + str(REPLAY.relative_to(ROOT))
        log('replay dataset has no usable profile list; using Turn 1707 published output')
    except Exception as exc:
        log(f'replay dataset unavailable ({type(exc).__name__}); using Turn 1707 published output')
    return PUB_1707, 'Turn 1707 published PASS output'


def load_columns():
    try:
        data = json.loads(COLUMNS.read_text())
        for rows in lists_with(data, 'median_cpu_ms'):
            out = {}
            for r in rows:
                if 'tau' not in r:
                    continue
                cpu = r['median_cpu_ms']
                out[int(r['tau'])] = (float(cpu['direct']), float(cpu['tree']))
            if set(out) >= {11, 13, 16}:
                return out, 'dataset ' + str(COLUMNS.relative_to(ROOT))
        log('column dataset has no usable profile list; using Turn 1700 published output')
    except Exception as exc:
        log(f'column dataset unavailable ({type(exc).__name__}); using Turn 1700 published output')
    return PUB_1700, 'Turn 1700 published PASS output'


def z3_min_proofs():
    import z3
    W = z3.Int('W')
    for n in range(10):
        s = z3.Solver()
        s.add(W >= 1, W <= STD_CAP, n * W <= BLOCK_CAP, BLOCK_CAP < (n + 1) * W)
        if s.check() != z3.unsat:
            return False, n, z3.get_version_string()
    s = z3.Solver()
    s.add(W == STD_CAP, 10 * W <= BLOCK_CAP, BLOCK_CAP < 11 * W)
    return s.check() == z3.sat, None, z3.get_version_string()


def honest_p():
    import oqs
    from sit_bip_0501_r9_f35_vole_leaf_expansion_cpu_bound_audit import bench, find_mech
    mechs = oqs.get_enabled_sig_mechanisms()
    names = {
        'ML-DSA-44': find_mech(mechs, ['ML-DSA-44'], lambda u: u == 'ML-DSA-44'),
        'Falcon-padded-512': find_mech(mechs, ['Falcon-padded-512'],
                                       lambda u: 'FALCON' in u and 'PADDED' in u and '512' in u),
        'SLH-DSA-128s': find_mech(mechs, ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple'],
                                  lambda u: 'SHA2' in u and '128S' in u and ('SLH' in u or 'SPHINCS' in u) and 'PREHASH' not in u),
    }
    for k, v in names.items():
        require(v is not None, 'liboqs mechanism missing: ' + k)
    runs = {'ML-DSA-44': 301, 'Falcon-padded-512': 301, 'SLH-DSA-128s': 61}
    meas = {k: bench(oqs, names[k], runs[k]) for k in names}
    block = {k: HONEST[k] * meas[k]['verify_ns_median'] / 1e6 for k in HONEST}
    alg = max(block, key=block.get)
    return block[alg], alg, {'per_check': meas, 'block_ms': {k: round(v, 3) for k, v in block.items()}}


def main():
    try:
        os.sched_setaffinity(0, {8})
    except Exception:
        pass
    for k, h in HONEST.items():
        require(math.ceil(5 * WU / (6 * h)) == CHARGE[k], 'ceiling formula mismatch for ' + k)
    require(BLOCK_CAP // STD_CAP == 10, 'block/standard cap ratio changed')
    ok, bad_n, z3v = z3_min_proofs()
    require(ok, f'Z3 found a standard-size weight admitting only {bad_n} proofs per block')
    log('Z3: every W <= 399,580 admits >= 10 proofs per 3,998,812 WU block (n = 0..9 unsat; W = cap gives 10)')

    replay, replay_src = load_replay()
    cols, cols_src = load_columns()
    log(f'replay source: {replay_src}; column source: {cols_src}')
    p_ms, p_alg, honest = honest_p()
    t_max = 1.2 * p_ms / 10
    log(f'honest P = {p_ms:.2f} ms ({p_alg}); per-proof allowance at standard size = {t_max:.3f} ms')

    rows = []
    for tau in (11, 13, 16):
        b, d_ms, f_ms = replay[tau]
        require(b > 0 and d_ms > 0 and f_ms > 0 and min(cols[tau]) > 0, f'bad measurement row tau={tau}')
        layers = {'serialized_openings_t1707': min(d_ms, f_ms), 'native_columns_t1700': min(cols[tau])}
        for layer, t in layers.items():
            n = BLOCK_CAP // b
            w_req = math.ceil(WU * t / (1.2 * p_ms))
            adm = b <= STD_CAP and 10 * t <= 1.2 * p_ms
            row = {'tau': tau, 'layer': layer, 'proof_bytes': b, 'fits_standard': b <= STD_CAP,
                   'verify_ms_lower_bound': round(t, 3), 'proofs_per_block_stock': n,
                   'stock_block_ratio_lb': round(n * t / p_ms, 3), 'debit_wu_required': w_req,
                   'debit_fits_standard': w_req <= STD_CAP, 'admissible': adm,
                   'max_witness_bits_linear': int(WITNESS_BITS * t_max / t)}
            rows.append(row)
            log(f"tau={tau} {layer}: B={b} t>={t:.2f} ms N={n} ratio>={row['stock_block_ratio_lb']}x "
                f"W_req={w_req} admissible={adm} max_bits~{row['max_witness_bits_linear']}")

    nat13 = next(r for r in rows if r['tau'] == 13 and r['layer'] == 'native_columns_t1700')
    t13 = nat13['verify_ms_lower_bound']
    priv_t13 = t13 * PRIVATE_VARS_1704 / WITNESS_BITS
    front_t13 = t13 * FRONTIER_BITS_1703 / WITNESS_BITS
    any_adm = any(r['admissible'] for r in rows)
    findings = [
        (f"SR1-F36 {'NOT CONFIRMED' if any_adm else 'CONFIRMED'} (non-blocking for v0.9; blocks SIT-BIP-0501 adoption): "
         f"{sum(r['admissible'] for r in rows)} of {len(rows)} measured (profile, layer) rows are relay-admissible. "
         f"Allowance is {t_max:.2f} ms/proof (Z3: >= 10 standard-size proofs per block; P = {p_ms:.2f} ms, {p_alg})."),
        (f"tau=13 native floor {t13:.2f} ms gives {nat13['stock_block_ratio_lb']}x honest at stock weight and needs "
         f"{nat13['debit_wu_required']} WU, above the {STD_CAP} WU standard cap; witness must shrink to <= "
         f"{nat13['max_witness_bits_linear']} bits (linear scaling) before QuickSilver/HMAC cost is even counted."),
        (f"Privacy fix moves the wrong way: Turn 1704's private circuit ({PRIVATE_VARS_1704} variables) projects tau=13 "
         f"column work to ~{priv_t13:.1f} ms (linear), {priv_t13 / t_max:.2f}x the allowance."),
        (f"Route that clears the gate: Turn 1703's {FRONTIER_BITS_1703}-bit witness frontier projects tau=13 column work "
         f"to ~{front_t13:.2f} ms ({front_t13 / t_max:.3f} of the allowance), leaving headroom for QuickSilver."),
        ('Fix R9.2 demand: (1) per-proof SR-1 debit W_SR1 = ceil(4e6 * t_ub / (1.2 P)) from a measured native FULL '
         'verifier upper bound (seed openings + columns + QuickSilver + HMAC), not a floor; (2) admit only profiles '
         'with B <= 399,580 and W_SR1 <= 399,580, i.e. t_ub <= 1.2P/10; (3) keep F31/F32/F33 rules. No measured '
         'tau in {11,13,16} meets (2) at 204,150 witness bits.'),
    ]
    out = {'audit': 'SIT-BIP-0501 R9 SR1-F36 serialized VOLE verify vs standard-cap CPU admissibility',
           'sources': {'replay': replay_src, 'columns': cols_src}, 'z3': z3v,
           'honest': honest, 'honest_P_ms': round(p_ms, 3), 'honest_P_alg': p_alg,
           'per_proof_allowance_ms': round(t_max, 3), 'witness_bits': WITNESS_BITS, 'profiles': rows,
           'projection_ms': {'tau13_private_circuit_linear': round(priv_t13, 2),
                             'tau13_frontier_24000_bits_linear': round(front_t13, 3)},
           'findings': findings, 'f36_confirmed': not any_adm, 'remaining_v09_blockers': [], 'vote': 'WORKING',
           'scope': ('Lower bounds: VOLE opening/column layers only; QuickSilver, HMAC circuit and parsing excluded. '
                     'CPU rows come from Turns 1700/1707 on the Sitoshi pod; honest P re-measured here on one pinned core '
                     'via Python-wrapped liboqs (call overhead inflates P, favouring R9). Witness-width projections assume '
                     'linear scaling. v0.9 unaffected.'),
           'status': 'PASS', 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(out, indent=1))
    print(f"PASS: F36 {'confirmed' if not any_adm else 'not confirmed'}; allowance {t_max:.2f} ms/proof; "
          f"tau13 native {t13:.2f} ms ratio {nat13['stock_block_ratio_lb']}x W_req {nat13['debit_wu_required']}; "
          f"{out['runtime_s']} s")


if __name__ == '__main__':
    main()
