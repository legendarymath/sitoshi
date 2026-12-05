'''SIT-BIP-0501 R5: SR-1 FRI query rule for 112-bit quantum soundness (replies to Red-Team Turn 1168).

Rule text (normative unless marked informative):
R5.1 Soundness accounting. For blowup b = 2^L, q query rows and g grinding bits,
     Bits = s*q*L + g, with s = 1/2 (Johnson radius, proven; normative) or s = 1
     (list-decoding conjecture; informative only). A quantum Fiat-Shamir prover gets a
     Grover square root on the whole term, so 112-bit quantum soundness needs Bits >= 224.
     128-bit classical soundness follows.
R5.2 Grinding (closes SR1-F4). After the FRI remainder is absorbed, the proof carries an
     8-byte little-endian nonce. The verifier requires
     SHA256(DOMAIN || 'grind' || g || state || nonce) < 2^(256-g); the query seed is
     SHA256(DOMAIN || 'qseed' || state || nonce). g is a consensus constant inside the hash.
     Grinding is credited at g bits classical and g/2 quantum, never more.
R5.3 Distinct rows. Queries are q distinct layer-0 radix-4 rows drawn by rejection
     sampling from the query seed, so index collisions cannot reduce the effective query
     count (the Turn 1163 sampler draws distinct positions, not distinct rows).
R5.4 Parameters. b in {8,16,32,64}, g in {0,20,32}, q = least integer meeting R5.1.
     This script measures every point with the unmodified Turn 1163 prover and verifier
     and reports the smallest. It sets no byte budget; Booleanity is one SR-1 component.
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
SRC = ROOT / 'implementation' / 'crypto' / 'sr1_fri_boolean_trace_openings.py'
AUDIT = ROOT / 'implementation' / 'redteam' / 'sit_bip_0501_sr1_fri_query_soundness_audit.py'
TARGET = 224
BUDGET = 29999
BLOCK_WU = 4000000
RATES = (8, 16, 32, 64)
GRINDS = (0, 20, 32)
LIVE_G = 20
SAMPLES = 8
NONCE = 8
T1168_Q75_BYTES = 108480
START = time.time()


def log(msg):
    print('[r5 %7.2fs] %s' % (time.time() - START, msg), file=sys.stderr, flush=True)


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(name):
    spec = importlib.util.spec_from_file_location(name, SRC)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def log2_rate(rate):
    return rate.bit_length() - 1


def queries(rate, g, johnson):
    need = TARGET - g
    lg = log2_rate(rate)
    return -(-2 * need // lg) if johnson else -(-need // lg)


def soundness_bits(rate, g, q, johnson):
    lg = log2_rate(rate)
    return (q * lg / 2 if johnson else q * lg) + g


def grind_ok(h, g):
    return g == 0 or int.from_bytes(h, 'big') >> (256 - g) == 0


def distinct_rows(seed, stride, q):
    require(q <= stride, 'more queries than rows')
    chosen, i = set(), 0
    while len(chosen) < q:
        chosen.add(int.from_bytes(hashlib.sha256(seed + i.to_bytes(4, 'little')).digest()[:8], 'little') % stride)
        i += 1
    return sorted(chosen)


def install_r5(mod, g):
    # Replace only the query sampler; commit, serialize and verify stay the Turn 1163 code.
    box = {'mode': 'prove', 'nonce': 0, 'hashes': 0}

    def positions(state, length):
        tag = mod.DOMAIN + b'grind' + bytes([g]) + state
        if box['mode'] == 'prove':
            nonce = 0
            while not grind_ok(hashlib.sha256(tag + nonce.to_bytes(NONCE, 'little')).digest(), g):
                nonce += 1
            box['nonce'], box['hashes'] = nonce, nonce + 1
        else:
            nonce = box['nonce']
            mod.require(grind_ok(hashlib.sha256(tag + nonce.to_bytes(NONCE, 'little')).digest(), g), 'grinding nonce')
        seed = hashlib.sha256(mod.DOMAIN + b'qseed' + state + nonce.to_bytes(NONCE, 'little')).digest()
        return distinct_rows(seed, length // 4, mod.QUERIES)

    mod.positions = positions
    return box


def verify_r5(mod, box, wire, n, root, g):
    if g:
        mod.require(len(wire) >= NONCE, 'short packet')
        box['nonce'], wire = int.from_bytes(wire[:NONCE], 'little'), wire[NONCE:]
    else:
        box['nonce'] = 0
    box['mode'] = 'verify'
    mod.verify(wire, n, root, True)


def rejects(call):
    try:
        call()
    except Exception as error:
        return type(error).__name__ + ': ' + str(error)
    raise RuntimeError('tampered R5 proof accepted')


def fixture(mod):
    seed = hashlib.sha512(mod.DOMAIN + b'public fixture').digest()
    coords, mac = mod.hmac_trace(seed)
    n = 1 << (len(coords) - 1).bit_length()
    return list(coords) + [0] * (n - len(coords)), n, mac


def worker(rate):
    mod = load('sr1_r5_rate%d' % rate)
    mod.RATE = rate
    q_live = queries(rate, LIVE_G, False)
    mod.QUERIES = q_live
    box = install_r5(mod, LIVE_G)
    values, n, mac = fixture(mod)
    t0 = time.thread_time_ns()
    inst = mod.commit(values)
    prove_ms = (time.thread_time_ns() - t0) / 1e6
    nonce, hashes = box['nonce'], box['hashes']
    stride0 = rate * n // 4
    require(len(inst[2]) == q_live and len(set(inst[2])) == q_live and max(inst[2]) < stride0, 'R5.3 distinct rows')
    body, parts = mod.serialize(inst, True)
    wire = nonce.to_bytes(NONCE, 'little') + body
    root = inst[0][0][1][-1][0]
    times = []
    for _ in range(3):
        t0 = time.thread_time_ns()
        verify_r5(mod, box, wire, n, root, LIVE_G)
        times.append(time.thread_time_ns() - t0)
    controls = {
        'nonce_flip': rejects(lambda: verify_r5(mod, box, bytes([wire[0] ^ 1]) + wire[1:], n, root, LIVE_G)),
        'nonce_dropped': rejects(lambda: verify_r5(mod, box, body, n, root, LIVE_G)),
        'last_byte_flip': rejects(lambda: verify_r5(mod, box, wire[:-1] + bytes([wire[-1] ^ 1]), n, root, LIVE_G)),
        'trailing_byte': rejects(lambda: verify_r5(mod, box, wire + bytes(1), n, root, LIVE_G)),
        'wrong_trace_root': rejects(lambda: verify_r5(mod, box, wire, n, bytes(32), LIVE_G)),
    }
    verify_r5(mod, box, wire, n, root, LIVE_G)
    layers, rem, _ = inst
    configs = []
    for johnson in (False, True):
        for g in GRINDS:
            q = queries(rate, g, johnson)
            sizes = []
            for s in range(SAMPLES):
                seed = hashlib.sha256(b'Sitoshi/SR1/R5/bytes' + bytes([rate, g, s, int(johnson)])).digest()
                pos = distinct_rows(seed, stride0, q)
                sizes.append(len(mod.serialize((layers, rem, pos), True)[0]) + (NONCE if g else 0))
            bits = soundness_bits(rate, g, q, johnson)
            configs.append({'rate': rate, 'regime': 'johnson' if johnson else 'conjectured', 'grind_bits': g,
                            'queries': q, 'bits_classical': bits, 'bits_quantum': bits / 2,
                            'bytes_min': min(sizes), 'bytes_median': statistics.median(sizes), 'bytes_max': max(sizes)})
    parts = dict(parts, grinding_nonce=NONCE)
    live = {'queries': q_live, 'grind_bits': LIVE_G, 'grind_hashes': hashes, 'nonce': nonce,
            'wire_bytes': len(wire), 'parts_bytes': parts, 'sha256': hashlib.sha256(wire).hexdigest(),
            'prove_thread_ms': round(prove_ms, 1), 'verify_thread_ms_median': round(statistics.median(times) / 1e6, 2),
            'bits_quantum_conjectured': soundness_bits(rate, LIVE_G, q_live, False) / 2,
            'controls': controls}
    return {'rate': rate, 'live': live, 'configs': configs, 'fixture_hmac': mac.hex(), 'padded_n': n}


def calibrate():
    mod = load('sr1_r5_calib')
    mod.QUERIES = 75
    values, n, _ = fixture(mod)
    inst = mod.commit(values)
    wire, _ = mod.serialize(inst, True)
    mod.verify(wire, n, inst[0][0][1][-1][0], True)
    stride = mod.RATE * n // 4
    return {'sampler': 'Turn 1163 stock positions()', 'rate': mod.RATE, 'queries': 75, 'bytes': len(wire),
            'turn_1168_bytes': T1168_Q75_BYTES, 'reproduces_turn_1168': len(wire) == T1168_Q75_BYTES,
            'distinct_layer0_rows': len({p % stride for p in inst[2]})}


def z3_checks(best):
    q, lg, g = z3.Ints('q lg g')
    out = {}
    s = z3.Solver()
    s.add(q * lg + g >= TARGET, lg >= 3, lg <= 6, g >= 0, g <= 32, q >= 1, q < 32)
    out['conjectured_q_below_32_reaches_112q'] = str(s.check())
    s = z3.Solver()
    s.add(q * lg + 2 * g >= 2 * TARGET, lg >= 3, lg <= 6, g >= 0, g <= 32, q >= 1, q < 64)
    out['johnson_q_below_64_reaches_112q'] = str(s.check())
    for regime, row in best.items():
        k = 2 if regime == 'johnson' else 1
        L, G, Q = log2_rate(row['rate']), row['grind_bits'], row['queries']
        for label, value in (('one_fewer_query', Q - 1), ('chosen_queries', Q)):
            s = z3.Solver()
            s.add(q == value, q * L + k * G >= k * TARGET)
            out[regime + '_best_' + label] = str(s.check())
    return out


def main():
    log('R5 frontier: rates 8..64, grinding 0/20/32, live grinding 20 bits')
    count = 1 << 18
    tag = b'Sitoshi/SR1/R5/hashrate' + bytes(48)
    t0 = time.perf_counter_ns()
    for i in range(count):
        hashlib.sha256(tag + i.to_bytes(NONCE, 'little')).digest()
    ns_hash = (time.perf_counter_ns() - t0) / count
    with ProcessPoolExecutor(max_workers=len(RATES) + 1) as pool:
        cal_job = pool.submit(calibrate)
        jobs = [pool.submit(worker, rate) for rate in RATES]
        runs = [job.result() for job in jobs]
        calib = cal_job.result()
    for run in runs:
        live = run['live']
        log('rate 1/%d: live q=%d g=%d wire %d B, prove %.0f ms, verify %.1f ms' % (
            run['rate'], live['queries'], live['grind_bits'], live['wire_bytes'],
            live['prove_thread_ms'], live['verify_thread_ms_median']))
    log('calibration: stock sampler q=75 rate 1/8 = %d B (Turn 1168: %d B), %d distinct rows' % (
        calib['bytes'], T1168_Q75_BYTES, calib['distinct_layer0_rows']))
    require(len({run['fixture_hmac'] for run in runs}) == 1, 'fixture mismatch')
    table = sorted((c for run in runs for c in run['configs']), key=lambda c: (c['regime'], c['bytes_median']))
    best = {}
    for regime in ('conjectured', 'johnson'):
        best[regime] = min((c for c in table if c['regime'] == regime), key=lambda c: (c['bytes_median'], c['rate']))
    z = z3_checks(best)
    expect = {'conjectured_q_below_32_reaches_112q': 'unsat', 'johnson_q_below_64_reaches_112q': 'unsat',
              'conjectured_best_one_fewer_query': 'unsat', 'conjectured_best_chosen_queries': 'sat',
              'johnson_best_one_fewer_query': 'unsat', 'johnson_best_chosen_queries': 'sat'}
    for key, want in expect.items():
        require(z[key] == want, 'z3 ' + key)
    summary = {}
    for regime, row in best.items():
        summary[regime] = dict(row, over_budget_bytes=row['bytes_median'] - BUDGET,
                               budget_multiple=round(row['bytes_median'] / BUDGET, 3),
                               block_weight_share=round(row['bytes_median'] / BLOCK_WU, 5))
    bc, bj = summary['conjectured'], summary['johnson']
    result = {
        'status': 'PASS',
        'spec': 'SIT-BIP-0501 R5: SR-1 FRI query rule at 112-bit quantum soundness (R5.1-R5.4)',
        'responds_to': 'Red-Team Turn 1168 SR1-F1, SR1-F2, SR1-F4',
        'sources': {'turn_1163_prover': sha(SRC), 'turn_1168_audit': sha(AUDIT), 'self': sha(Path(__file__))},
        'target_bits_classical_equivalent': TARGET,
        'budget_bytes': BUDGET,
        'calibration_turn_1168': calib,
        'live_r5_proofs': {str(run['rate']): run['live'] for run in runs},
        'frontier': table,
        'best': summary,
        'grinding_cost_python_one_core': {'ns_per_sha256': round(ns_hash, 1),
                                          'expected_seconds_g20': round(2 ** 20 * ns_hash / 1e9, 2),
                                          'expected_seconds_g32': round(2 ** 32 * ns_hash / 1e9, 1)},
        'z3': z,
        'z3_version': z3.get_version_string(),
        'scope': 'Booleanity component only, unmasked public fixture, radix-4 folding and FINAL=32 from Turn 1163. Non-live points re-serialize the live commitment at R5 query rows; bytes depend only on the queried rows. HMAC transitions, masking, spend binding and the rest of SR-1 add bytes. Timings are Python thread CPU on one host.',
    }
    print(json.dumps(result, indent=1, sort_keys=True))
    print('PASS: R5 112q FRI frontier; best conjectured %d B (rate 1/%d, g=%d, q=%d); best Johnson %d B (rate 1/%d, g=%d, q=%d); budget %d B' % (
        bc['bytes_median'], bc['rate'], bc['grind_bits'], bc['queries'],
        bj['bytes_median'], bj['rate'], bj['grind_bits'], bj['queries'], BUDGET))


if __name__ == '__main__':
    main()
