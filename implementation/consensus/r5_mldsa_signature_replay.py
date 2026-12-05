"""Cross-check public ML-DSA-44 verification calls made by the frozen R5 gate.

Run from the repository root with the Sitoshi Python environment. The observer
records method arguments on entry and the unmodified provider verdict on exit.
The dataset covers calls throughout the gate, including its internal controls.
"""
import contextlib
import hashlib
import io
import json
import os
import platform
import runpy
import sys
import tempfile
from collections import Counter
from pathlib import Path
from statistics import median
from time import perf_counter_ns

import oqs

ROOT = Path(__file__).resolve().parents[2]
GATE = ROOT / 'specs/drafts/sit_bip_0102_r5_frozen_gate.py'
DATASET = ROOT / 'benchmarks/sit_bip_0102_r5_signature_replay.json'
INPUTS = '1a9bdb83a57eb2db3b63c3106573d8a25d144c2c74dc37a9d843857a083cc267'
ANSWERS = '9d2262e3a5d224e6b3ca4d772d18e0220f6507f02e99de05fac74f41ec43f5fe'
Q = 8380417
N = 256
GAMMA1 = 1 << 17
GAMMA2 = (Q - 1) // 88
ROOTS = [pow(1753, int(f'{i:08b}'[::-1], 2), Q) for i in range(N)]
INV_N = pow(N, -1, Q)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def ntt(poly):
    values = poly.copy()
    width = N // 2
    root = 0
    while width:
        for start in range(0, N, 2 * width):
            root += 1
            for j in range(start, start + width):
                left = values[j]
                right = ROOTS[root] * values[j + width]
                values[j] = (left + right) % Q
                values[j + width] = (left - right) % Q
        width //= 2
    return values


def inv_ntt(poly):
    values = poly.copy()
    width = 1
    root = N
    while width < N:
        for start in range(0, N, 2 * width):
            root -= 1
            for j in range(start, start + width):
                left, right = values[j], values[j + width]
                values[j] = (left + right) % Q
                values[j + width] = ROOTS[root] * (right - left) % Q
        width *= 2
    return [value * INV_N % Q for value in values]


def xof_bytes(xof, initial):
    consumed = 0
    length = initial
    while True:
        yield from xof.digest(length)[consumed:]
        consumed = length
        length *= 2


def matrix_entry(rho, row, column):
    stream = xof_bytes(hashlib.shake_128(rho + bytes((column, row))), 840)
    coefficients = []
    while len(coefficients) < N:
        candidate = next(stream) | (next(stream) << 8) | ((next(stream) & 127) << 16)
        if candidate < Q:
            coefficients.append(candidate)
    return coefficients


def challenge(seed):
    stream = xof_bytes(hashlib.shake_256(seed), 136)
    signs = int.from_bytes(bytes(next(stream) for _ in range(8)), 'little')
    result = [0] * N
    for i in range(N - 39, N):
        position = next(stream)
        while position > i:
            position = next(stream)
        result[i] = result[position]
        result[position] = 1 - 2 * (signs & 1)
        signs >>= 1
    return result


def unpack_poly(data, bits):
    packed = int.from_bytes(data, 'little')
    mask = (1 << bits) - 1
    return [(packed >> (bits * i)) & mask for i in range(N)]


def decode_hints(data):
    begin = 0
    hints = []
    for end in data[80:]:
        if not begin <= end <= 80:
            return None
        indices = data[begin:end]
        if any(a >= b for a, b in zip(indices, indices[1:])):
            return None
        hints.append(set(indices))
        begin = end
    return None if any(data[begin:80]) else hints


def use_hint(value, hint):
    high = ((value + GAMMA2 - 1) // (2 * GAMMA2)) % 44
    if not hint:
        return high
    low = value - high * 2 * GAMMA2
    if low > (Q - 1) // 2:
        low -= Q
    return (high + (1 if low > 0 else -1)) % 44


def reference_verify(message, signature, public_key):
    # Pure ML-DSA-44 with the empty FIPS 204 context used by Signature.verify.
    if len(public_key) != 1312 or len(signature) != 2420:
        return False
    seed = signature[:32]
    hints = decode_hints(signature[-84:])
    if hints is None:
        return False
    z_hat = []
    for col in range(4):
        start = 32 + 576 * col
        z = [GAMMA1 - v for v in unpack_poly(signature[start:start + 576], 18)]
        if any(abs(v) >= GAMMA1 - 78 for v in z):
            return False
        z_hat.append(ntt(z))
    c_hat = ntt(challenge(seed))
    encoded = bytearray()
    for row in range(4):
        start = 32 + 320 * row
        t1 = unpack_poly(public_key[start:start + 320], 10)
        t_hat = ntt([v << 13 for v in t1])
        acc = [-a * b for a, b in zip(c_hat, t_hat)]
        for col in range(4):
            entry = matrix_entry(public_key[:32], row, col)
            acc = [old + a * b for old, a, b in zip(acc, entry, z_hat[col])]
        w = inv_ntt([v % Q for v in acc])
        packed = sum(use_hint(v, j in hints[row]) << (6 * j) for j, v in enumerate(w))
        encoded.extend(packed.to_bytes(192, 'little'))
    tr = hashlib.shake_256(public_key).digest(64)
    mu = hashlib.shake_256(tr + bytes(2) + message).digest(64)
    return hashlib.shake_256(mu + encoded).digest(32) == seed


def arithmetic_selftest():
    poly = [(i * i + 17 * i + 3) % Q for i in range(N)]
    require(inv_ntt(ntt(poly)) == poly, 'NTT round trip')
    x = [0, 1] + [0] * (N - 2)
    shifted = inv_ntt([a * b % Q for a, b in zip(ntt(x), ntt(poly))])
    require(shifted == [(-poly[-1]) % Q] + poly[:-1], 'negacyclic multiplication')
    require(use_hint(GAMMA2, False) == 0 and use_hint(GAMMA2 + 1, False) == 1, 'positive tie')
    require(use_hint(Q - 1, True) == 43 and use_hint(0, True) == 43, 'hint wrap')
    require(decode_hints(bytes(84)) == [set()] * 4, 'empty hint encoding')
    require(decode_hints(bytes([1]) + bytes(83)) is None, 'nonzero hint padding')


def capture_gate():
    code = oqs.Signature.verify.__code__
    names = ('message', 'signature', 'public_key')
    require(set(names) <= set(code.co_varnames[:code.co_argcount + code.co_kwonlyargcount]),
            'unrecognized liboqs verification API: ' + repr(code.co_varnames[:code.co_argcount]))
    active = {}
    observations = Counter()
    errors = []

    def observe(frame, event, result):
        if frame.f_code is not code or event not in ('call', 'return'):
            return
        # A capture error must never change the value returned to the R5 caller.
        try:
            if event == 'call':
                args = frame.f_locals
                active[id(frame)] = tuple(bytes(args[name]) for name in names)
            else:
                call = active.pop(id(frame))
                if type(result) is not bool:
                    errors.append('verification exited without a Boolean verdict')
                else:
                    observations[(call, result)] += 1
        except Exception as exc:
            errors.append(repr(exc))

    output = io.StringIO()
    previous_profile = sys.getprofile()
    old_argv, old_path = sys.argv, sys.path[:]
    try:
        sys.argv = [str(GATE)]
        sys.path.insert(0, str(GATE.parent))
        with contextlib.redirect_stdout(output):
            sys.setprofile(observe)
            try:
                runpy.run_path(str(GATE), run_name='__main__')
            except SystemExit as exc:
                if exc.code not in (0, None):
                    raise RuntimeError('R5 failed: ' + output.getvalue()[-2500:]) from exc
    finally:
        sys.setprofile(previous_profile)
        sys.argv = old_argv
        sys.path[:] = old_path
    lines = [line for line in output.getvalue().splitlines() if line.startswith('PASS SIT-BIP-0102 R5:')]
    require(len(lines) == 1, 'missing frozen gate completion record')
    receipt = lines[0]
    for token in ('49 rows (14 accept / 35 reject)', 'inputs_sha256=' + INPUTS, 'answers_sha256=' + ANSWERS):
        require(token in receipt, 'frozen gate identity mismatch: ' + token)
    require(not errors and not active and observations, 'incomplete observation: ' + repr(errors[:3]))
    return observations, receipt


def call_id(call):
    digest = hashlib.sha256()
    for value in call:
        digest.update(len(value).to_bytes(8, 'big'))
        digest.update(value)
    return digest.hexdigest()


def timed_accept(verify, call):
    start = perf_counter_ns()
    accepted = verify(*call)
    duration = perf_counter_ns() - start
    require(accepted and duration > 0, 'timed verification failed')
    return duration


def replay(observations):
    rows = []
    with oqs.Signature('ML-DSA-44') as native:
        for index, ((call, expected), count) in enumerate(sorted(observations.items(), key=lambda item: call_id(item[0][0]))):
            identity = call_id(call)
            require(native.verify(*call) == expected, 'provider replay disagrees: ' + identity)
            require(reference_verify(*call) == expected, 'independent replay disagrees: ' + identity)
            row = {'call_sha256': identity, 'message_bytes': len(call[0]), 'observations': count, 'accepted': expected}
            if expected:
                changed = (call[0] + bytes([1]), call[1], call[2])
                require(not native.verify(*changed) and not reference_verify(*changed), 'changed message accepted: ' + identity)
                native_ns, reference_ns = [], []
                for trial in range(5):
                    ordered = [(native.verify, native_ns), (reference_verify, reference_ns)]
                    if (trial + index) % 2:
                        ordered.reverse()
                    for verify, samples in ordered:
                        samples.append(timed_accept(verify, call))
                row.update(changed_message_rejected_by_both=True, liboqs_ns=native_ns, reference_python_ns=reference_ns)
            rows.append(row)
    return rows


def publish(data):
    body = json.dumps(data, indent=2, sort_keys=True, allow_nan=False) + '\n'
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as out:
        temporary = Path(out.name)
        try:
            out.write(body)
            out.flush()
            os.fsync(out.fileno())
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(temporary.read_text(encoding='utf-8')) == data, 'dataset readback failed')
        os.replace(temporary, DATASET)
    finally:
        temporary.unlink(missing_ok=True)


def main():
    arithmetic_selftest()
    observations, receipt = capture_gate()
    original = os.sched_getaffinity(0)
    cpu = min(original)
    try:
        os.sched_setaffinity(0, {cpu})
        require(os.sched_getaffinity(0) == {cpu}, 'affinity check failed')
        rows = replay(observations)
    finally:
        os.sched_setaffinity(0, original)
    valid = [row for row in rows if row['accepted']]
    require(valid, 'no accepted signatures observed')
    require(len({row['call_sha256'] for row in rows}) == len(rows), 'inconsistent verdict for identical arguments')
    summary = {'provider_calls_observed': sum(observations.values()), 'distinct_calls': len(rows),
               'distinct_valid_calls': len(valid), 'distinct_rejected_calls': len(rows) - len(valid),
               'changed_message_controls': len(valid), 'paired_trials_per_valid_call': 5}
    for field in ('liboqs_ns', 'reference_python_ns'):
        summary['median_' + field] = median([sample for row in valid for sample in row[field]])
    dataset = {'schema': 'sitoshi/0102/r5-signature-replay/1', 'inputs_sha256': INPUTS, 'answers_sha256': ANSWERS,
               'gate_receipt': receipt, 'gate_source_sha256': sha(GATE.read_bytes()),
               'replay_source_sha256': sha(Path(__file__).read_bytes()), 'cpu_affinity': [cpu],
               'architecture': platform.machine(), 'python': platform.python_version(), 'liboqs': oqs.oqs_version(),
               'scope': 'Public signature calls observed in the gate process across its baseline and internal controls. A distinct call is a message, signature and public key. Timings include verification through each Python API with a reused provider object and warm inputs. Full transaction validation and physical signer behavior are outside the measurement.',
               'summary': summary, 'calls': rows}
    publish(dataset)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'dataset_sha256': sha(DATASET.read_bytes()), **summary}, sort_keys=True))


if __name__ == '__main__':
    main()
