"""Measure byte and verifier-CPU tradeoffs for fully cached, detached sweep approvals."""
import argparse
import hashlib
import json
import os
import platform
import random
import statistics
import struct
import sys
import time
from contextlib import ExitStack

import oqs
import z3


N = 256
WIRE_CAP = 49_999
CACHE_CAP = 6_629_628
FALCON = 'Falcon-padded-512'
UOV = 'OV-Is-pkc'
QR = 'QRUOV-1q31L3-aes'
SQI = 'SQIsign-p324-3'
SUITES = (FALCON, 'ML-DSA-44', 'MAYO-2', UOV, QR, 'QRUOV-1q31L3-shake', SQI)
TAG = b'Sitoshi/detached-sweep-cpu/v1\x00'
MODE = b'CPU1'
# All owners have preauthenticated cached keys and fixed-width signatures.
# Both the inline-key and variable-length bitmaps consequently contain zeroes.
MAPS = bytes(2 * ((N + 7) // 8))


def h(data):
    return hashlib.sha256(data).digest()


def checked(condition, message):
    if not condition:
        raise RuntimeError(message)


def u32(value):
    return struct.pack('<I', value)


def u64(value):
    return struct.pack('<Q', value)


def make_transaction(shard):
    points = [h(TAG + b'fund' + u32(shard) + u32(i)) + u32(0) for i in range(N)]
    checked(len(set(points)) == N, 'duplicate synthetic outpoints')
    inputs = b''.join(p + b'\x00' + u32(0xfffffffd) for p in points)
    payout = b'\x00\x14' + h(TAG + b'payout' + u32(shard))[:20]
    tx = u32(2) + b'\xfd\x00\x01' + inputs + b'\x01' + u64(25_590_000) + bytes([len(payout)]) + payout + u32(0)
    checked(len(tx) == 10_539, 'unsigned transaction framing changed')
    return points, tx


def measure(call):
    start = time.thread_time_ns()
    result = call()
    return time.thread_time_ns() - start, result


def key_and_sig(suite, message):
    with oqs.Signature(suite) as signer:
        key = bytes(signer.generate_keypair())
        sig = bytes(signer.sign(message))
    return key, sig


def calibrate(verifiers, sizes, shard):
    pool = {}
    for suite in SUITES:
        fixtures = []
        for i in range(16):
            message = h(TAG + b'calibration' + u32(shard) + u32(i))
            pk, sig = key_and_sig(suite, message)
            checked((len(pk), len(sig)) == sizes[suite], 'fixed-width calibration mismatch: ' + suite)
            checked(verifiers[suite].verify(message, sig, pk), 'bad calibration fixture')
            fixtures.append((message, sig, pk))
        pool[suite] = fixtures
    elapsed = {suite: [] for suite in SUITES}
    rng = random.Random(shard)
    for _ in range(9):
        order = list(SUITES)
        rng.shuffle(order)
        for suite in order:
            verify = verifiers[suite].verify
            batch = pool[suite]
            dt, ok = measure(lambda: all(verify(msg, sig, pk) for msg, sig, pk in batch))
            checked(ok, 'timed calibration verification failed')
            elapsed[suite].append(dt)
    # Integer ns per call. The optimality certificate concerns these coefficients.
    unit = {s: (int(statistics.median(values)) + 8) // 16 for s, values in elapsed.items()}
    return unit, elapsed


def solve(mode, sizes, unit, overhead):
    xs = {s: z3.Int('owners_' + str(i)) for i, s in enumerate(SUITES)}
    wire = overhead + z3.Sum([xs[s] * sizes[s][1] for s in SUITES])
    cache = z3.Sum([xs[s] * sizes[s][0] for s in SUITES])
    cpu = z3.Sum([xs[s] * unit[s] for s in SUITES])
    rules = [z3.Sum(list(xs.values())) == N, cache <= CACHE_CAP] + [x >= 0 for x in xs.values()]
    if mode == 'minimum_cpu_under_wire_cap':
        rules.append(wire <= WIRE_CAP)
        target = cpu
    else:
        checked(mode == 'minimum_wire_under_cpu_cap', 'unknown optimization')
        rules.append(5 * cpu <= 6 * N * unit[FALCON])
        target = wire
    opt = z3.Optimize()
    opt.set(timeout=60000)
    opt.add(*rules)
    opt.minimize(target)
    checked(opt.check() == z3.sat, 'optimizer did not return an allocation: ' + mode)
    model = opt.model()
    value = model.eval(target).as_long()
    cert = z3.SolverFor('QF_LIA')
    cert.set(timeout=60000)
    cert.add(*rules, target < value)
    checked(cert.check() == z3.unsat, 'strict improvement was not excluded: ' + mode)
    plan = {s: model.eval(xs[s]).as_long() for s in SUITES if model.eval(xs[s]).as_long()}
    return plan, {'objective_value': value, 'strict_improvement': 'unsat'}


def funded_record(point, suite, pk):
    name = suite.encode('ascii')
    return point + u64(100_000) + bytes([len(name)]) + name + h(TAG + b'key' + pk)


def digest(tx, roster_digest):
    return h(TAG + b'approve' + u32(len(tx)) + tx + roster_digest)


def build(plan, points, tx, sizes, verifiers, seed):
    owners = [s for s, count in plan.items() for _ in range(count)]
    checked(len(owners) == N, 'wrong owner count')
    random.Random(seed).shuffle(owners)
    with ExitStack() as secrets:
        signers = [secrets.enter_context(oqs.Signature(s)) for s in owners]
        keys = [bytes(s.generate_keypair()) for s in signers]
        checked(len(set(keys)) == N, 'public keys repeated')
        records = [funded_record(p, s, k) for p, s, k in zip(points, owners, keys)]
        roster = h(TAG + b'roster' + b''.join(records))
        msg = digest(tx, roster)
        sigs = [bytes(s.sign(msg)) for s in signers]
    for suite, pk, sig in zip(owners, keys, sigs):
        checked((len(pk), len(sig)) == sizes[suite], 'held-out width mismatch: ' + suite)
    packet = MODE + tx + MAPS + b''.join(sigs)
    expected_length = len(packet)
    body = len(MODE) + len(tx)
    dispatch = [(verifiers[s].verify, pk, sizes[s][1]) for s, pk in zip(owners, keys)]

    def verify(data, expected_roster=roster):
        if len(data) != expected_length or data[:4] != MODE or data[body:body + len(MAPS)] != MAPS:
            return False
        # Transaction syntax and funding eligibility belong to the enclosing wallet.
        # Signatures authenticate the actual transaction bytes received here.
        message = digest(data[4:body], expected_roster)
        offset = body + len(MAPS)
        for stock_verify, pk, width in dispatch:
            end = offset + width
            if not stock_verify(message, data[offset:end], pk):
                return False
            offset = end
        return offset == len(data)

    checked(verify(packet), 'valid held-out packet failed')
    changed_tx = bytearray(packet)
    changed_tx[body - 5] ^= 1
    changed_maps = bytearray(packet)
    changed_maps[body] = 1
    changed_sig = bytearray(packet)
    changed_sig[-1] ^= 1
    other_roster = h(TAG + b'roster' + b''.join(records[::-1]))
    controls = {'payout': not verify(bytes(changed_tx)), 'map': not verify(bytes(changed_maps)), 'signature': not verify(bytes(changed_sig)), 'reordered_enrollment': not verify(packet, other_roster), 'trailing_byte': not verify(packet + b'\x00')}
    checked(all(controls.values()), 'negative control accepted')
    return packet, verify, {'packet_sha256': h(packet).hex(), 'roster_sha256': roster.hex(), 'controls_rejected': controls, 'prior_raw_key_bytes': sum(map(len, keys)), 'packet_bytes': len(packet)}


def cpu_model():
    try:
        with open('/proc/cpuinfo', encoding='utf8') as src:
            for line in src:
                if line.startswith(('model name', 'Hardware', 'uarch')) and ':' in line:
                    return line.split(':', 1)[1].strip()
    except OSError:
        pass
    return platform.processor() or platform.machine()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--shard', type=int, default=0, choices=range(100))
    shard = ap.parse_args().shard
    permitted = sorted(os.sched_getaffinity(0))
    core = permitted[shard % len(permitted)]
    os.sched_setaffinity(0, {core})
    checked(os.sched_getaffinity(0) == {core}, 'single-core pin failed')
    points, tx = make_transaction(shard)
    overhead = len(MODE) + len(tx) + len(MAPS)
    baseline = {UOV: 14, QR: 241, SQI: 1}
    with ExitStack() as stack:
        verifiers = {s: stack.enter_context(oqs.Signature(s)) for s in SUITES}
        sizes = {s: (int(v.details['length_public_key']), int(v.details['length_signature'])) for s, v in verifiers.items()}
        checked(overhead + sum(n * sizes[s][1] for s, n in baseline.items()) == 49_988, 'Turn 1132 packet accounting drift')
        checked(sum(n * sizes[s][0] for s, n in baseline.items()) == CACHE_CAP, 'Turn 1132 storage accounting drift')
        unit, samples = calibrate(verifiers, sizes, shard)
        plans = {'padded_falcon_reference': {FALCON: N}, 'turn_1132_allocation': baseline}
        certificates = {}
        for name in ('minimum_cpu_under_wire_cap', 'minimum_wire_under_cpu_cap'):
            plans[name], certificates[name] = solve(name, sizes, unit, overhead)
        fixtures, results = {}, {}
        for name, plan in plans.items():
            print('Building held-out packet for ' + name, file=sys.stderr, flush=True)
            packet, verify, result = build(plan, points, tx, sizes, verifiers, shard + 1132)
            modeled = sum(n * unit[s] for s, n in plan.items())
            checked(len(packet) == overhead + sum(n * sizes[s][1] for s, n in plan.items()), 'serialized size disagrees with solver')
            checked(result['prior_raw_key_bytes'] <= CACHE_CAP, 'storage cap exceeded')
            result.update(allocation=plan, calibrated_work_ns=modeled, thread_cpu_ns=[], within_wire_cap=len(packet) <= WIRE_CAP)
            fixtures[name] = packet, verify
            results[name] = result
        rng = random.Random(1132 + shard)
        for _ in range(9):
            order = list(plans)
            rng.shuffle(order)
            for name in order:
                packet, verify = fixtures[name]
                elapsed, valid = measure(lambda: verify(packet))
                checked(valid, 'timed packet rejected')
                results[name]['thread_cpu_ns'].append(elapsed)
        ref = results['padded_falcon_reference']['thread_cpu_ns']
        for result in results.values():
            times = result['thread_cpu_ns']
            ratios = [v / r for v, r in zip(times, ref)]
            result['median_packet_verify_ms'] = statistics.median(times) / 1e6
            result['median_paired_ratio_to_falcon'] = statistics.median(ratios)
            result['paired_runs_within_1_2x'] = sum(5 * v <= 6 * r for v, r in zip(times, ref))
        best_cpu = results['minimum_cpu_under_wire_cap']['calibrated_work_ns']
        best_wire = results['minimum_wire_under_cpu_cap']['packet_bytes']
        joint = 5 * best_cpu <= 6 * N * unit[FALCON]
        checked(joint == (best_wire <= WIRE_CAP), 'dual feasibility checks disagree')
        report = {'status': 'PASS', 'shard_index': shard, 'cpu': cpu_model(), 'arch': platform.machine(), 'core': core, 'liboqs': str(oqs.oqs_version()), 'python': platform.python_version(), 'z3': z3.get_version_string(), 'source_sha256': '', 'unsigned_transaction_bytes': len(tx), 'sizes_pk_sig': sizes, 'calibration_16_verify_thread_ns': samples, 'calibrated_ns_per_check': unit, 'certificates': certificates, 'both_caps_feasible_in_calibrated_model': joint, 'held_out_packets': results, 'scope': 'Seven named suites, fixed-width signatures, synthetic funding and preauthenticated immutable key caches. Each allocation gets 256 fresh keys. Signing, enrollment, initial key authentication, Bitcoin spending witnesses and network IO are excluded. The optimum applies to additive host calibration. Held-out packet times are observations. Neither is a worst-case block bound, a security reduction or a device measurement.'}
        with open(__file__, 'rb') as src:
            report['source_sha256'] = h(src.read()).hex()
        print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
