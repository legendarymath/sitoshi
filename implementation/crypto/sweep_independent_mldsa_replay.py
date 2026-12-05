"""Capture a public R7/0102 provider call and replay it using integer arithmetic.

Run from the repository root. --export prints the public vector as JSON.
Feed that JSON to --replay on stdin to verify it with Python's standard library.
This is a research verifier for pure ML-DSA-44 with the empty context.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import runpy
import statistics
import subprocess
import sys
import time
from unittest.mock import patch

Q = 8380417
N = 256
GAMMA1 = 1 << 17
GAMMA2 = (Q - 1) // 88
ZETAS = [pow(1753, int(f'{i:08b}'[::-1], 2), Q) for i in range(N)]
INV_N = pow(N, -1, Q)
ROOT = Path(__file__).resolve().parents[2]
R7 = ROOT / 'specs/drafts/sit_bip_0103_r7_liveness_gate.py'
R7_HASH = '89a28f71dac624e70960e93e025f1f9152cf9c8f534fc9b32eb4a5bf79fd9dd6'


def shake(data, size):
    return hashlib.shake_256(data).digest(size)


def xof_bytes(state):
    consumed = 0
    size = 512
    while True:
        prefix = state.digest(size)
        yield from prefix[consumed:]
        consumed = size
        size *= 2


def coefficients(data, width):
    if len(data) * 8 != N * width:
        raise ValueError('incorrect packed polynomial length')
    bits = int.from_bytes(data, 'little')
    mask = (1 << width) - 1
    return [(bits >> (width * i)) & mask for i in range(N)]


def ntt(poly):
    a = list(poly)
    k = 0
    span = N // 2
    while span:
        for start in range(0, N, 2 * span):
            k += 1
            root = ZETAS[k]
            for j in range(start, start + span):
                left = a[j]
                right = root * a[j + span]
                a[j] = (left + right) % Q
                a[j + span] = (left - right) % Q
        span //= 2
    return a


def inverse_ntt(poly):
    a = list(poly)
    k = N
    span = 1
    while span < N:
        for start in range(0, N, 2 * span):
            k -= 1
            root = -ZETAS[k]
            for j in range(start, start + span):
                left, right = a[j], a[j + span]
                a[j] = (left + right) % Q
                a[j + span] = root * (left - right) % Q
        span *= 2
    return [v * INV_N % Q for v in a]


def matrix_entry(seed, row, column):
    stream = xof_bytes(hashlib.shake_128(seed + bytes([column, row])))
    result = []
    while len(result) < N:
        value = next(stream) | (next(stream) << 8) | ((next(stream) & 127) << 16)
        if value < Q:
            result.append(value)
    return result


def challenge(seed):
    stream = xof_bytes(hashlib.shake_256(seed))
    signs = int.from_bytes(bytes(next(stream) for _ in range(8)), 'little')
    result = [0] * N
    for i in range(N - 39, N):
        j = next(stream)
        while j > i:
            j = next(stream)
        result[i] = result[j]
        result[j] = 1 - 2 * (signs & 1)
        signs >>= 1
    return result


def decode_hints(data):
    rows = []
    start = 0
    for end in data[80:]:
        if not start <= end <= 80:
            return None
        indices = data[start:end]
        if any(a >= b for a, b in zip(indices, indices[1:])):
            return None
        rows.append(set(indices))
        start = end
    if any(data[start:80]):
        return None
    return rows


def use_hint(value, hint):
    high = (value + GAMMA2 - 1) // (2 * GAMMA2)
    low = value - high * 2 * GAMMA2
    if high == 44:
        high = 0
        low = value - Q
    if hint:
        high = (high + (1 if low > 0 else -1)) % 44
    return high


def verify(key, message, signature):
    if len(key) != 1312 or len(signature) != 2420:
        return False
    seed = signature[:32]
    hints = decode_hints(signature[-84:])
    if hints is None:
        return False
    z_hat = []
    for column in range(4):
        start = 32 + 576 * column
        z = [GAMMA1 - v for v in coefficients(signature[start:start + 576], 18)]
        if max(map(abs, z)) >= GAMMA1 - 78:
            return False
        z_hat.append(ntt(z))
    c_hat = ntt(challenge(seed))
    packed_high = bytearray()
    for row in range(4):
        start = 32 + 320 * row
        t1 = coefficients(key[start:start + 320], 10)
        t_hat = ntt([v << 13 for v in t1])
        accumulator = [-c * t for c, t in zip(c_hat, t_hat)]
        for column in range(4):
            entry = matrix_entry(key[:32], row, column)
            for i, (a, z) in enumerate(zip(entry, z_hat[column])):
                accumulator[i] += a * z
        w = inverse_ntt(accumulator)
        high = [use_hint(v, i in hints[row]) for i, v in enumerate(w)]
        packed = sum(v << (6 * i) for i, v in enumerate(high))
        packed_high.extend(packed.to_bytes(192, 'little'))
    mu = shake(shake(key, 64) + bytes(2) + message, 64)
    return shake(mu + packed_high, 32) == seed


def arithmetic_control():
    # x^255 times x equals -1 in the negacyclic ring.
    left = ntt([0] * 255 + [1])
    right = ntt([0, 1] + [0] * 254)
    product = inverse_ntt([a * b for a, b in zip(left, right)])
    if product != [Q - 1] + [0] * 255:
        raise RuntimeError('negacyclic product control failed')


def replay(vector):
    arithmetic_control()
    key, message, sig = (bytes.fromhex(vector[k]) for k in ('public_key', 'message', 'signature'))
    samples = []
    for _ in range(7):
        start = time.thread_time_ns()
        accepted = verify(key, message, sig)
        samples.append(time.thread_time_ns() - start)
        if not accepted:
            raise RuntimeError('independent verifier refused captured provider-positive vector')
    controls = {
        'appended_message_byte': (key, message + bytes(1), sig),
        'changed_public_seed': (bytes([key[0] ^ 1]) + key[1:], message, sig),
        'changed_challenge': (key, message, bytes([sig[0] ^ 1]) + sig[1:]),
    }
    for name, inputs in controls.items():
        if verify(*inputs):
            raise RuntimeError('unexpected control acceptance: ' + name)
    public_bytes = {k: vector[k] for k in ('public_key', 'message', 'signature')}
    case_id = hashlib.sha256(json.dumps(public_bytes, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    return {'case_sha256': case_id, 'public_key_bytes': len(key), 'message_bytes': len(message),
            'signature_bytes': len(sig), 'controls_refused': list(controls), 'thread_ns': samples,
            'median_thread_ms': statistics.median(samples) / 1e6, 'machine': platform.machine(),
            'python': platform.python_version(), 'arithmetic_verifier_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}


def capture():
    import oqs
    if hashlib.sha256(R7.read_bytes()).hexdigest() != R7_HASH:
        raise RuntimeError('R7 source differs from the Turn 473 receipt')
    original = oqs.Signature.verify

    class Captured(BaseException):
        pass

    def observe(self, message, signature, public_key):
        accepted = original(self, message, signature, public_key)
        if not accepted or len(public_key) != 1312 or len(signature) != 2420:
            return accepted
        frame = sys._getframe(1)
        trace = []
        seen_r7 = False
        seen_0102 = False
        while frame is not None:
            filename = frame.f_globals.get('__file__') or frame.f_code.co_filename
            path = Path(filename).resolve()
            if path.is_relative_to(ROOT):
                site = path.relative_to(ROOT).as_posix()
                trace.append([site, frame.f_code.co_name, frame.f_lineno])
                seen_r7 |= path == R7 and frame.f_code.co_name != '<module>'
                seen_0102 |= (site.startswith('specs/drafts/sit_bip_0102_') or
                              site == 'implementation/crypto/tree_opened_mldsa_sweep.py')
            frame = frame.f_back
        if seen_r7 and seen_0102:
            raise Captured({'public_key': bytes(public_key).hex(), 'message': bytes(message).hex(),
                            'signature': bytes(signature).hex(), 'provider_trace': trace, 'r7_sha256': R7_HASH})
        return accepted

    os.chdir(ROOT)
    sys.path[:0] = [str(ROOT), str(R7.parent)]
    # Reserve stdout for the portable vector or measurement record.
    from contextlib import redirect_stdout
    with patch.object(oqs.Signature, 'verify', observe), patch.object(sys, 'argv', [str(R7)]), redirect_stdout(sys.stderr):
        try:
            runpy.run_path(str(R7), run_name='__main__')
        except Captured as result:
            return result.args[0]
    raise RuntimeError('no provider-positive call observed with both R7 and 0102 on the stack')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--replay', action='store_true')
    mode.add_argument('--export', action='store_true')
    args = parser.parse_args()
    if args.replay:
        print(json.dumps(replay(json.load(sys.stdin)), sort_keys=True))
        return
    # Some liboqs-python versions print a startup notice on stdout during import.
    from contextlib import redirect_stdout
    with redirect_stdout(sys.stderr):
        vector = capture()
    wire = json.dumps(vector, sort_keys=True)
    child = subprocess.run([sys.executable, '-I', '-S', str(Path(__file__).resolve()), '--replay'],
                           input=wire, text=True, capture_output=True, timeout=60)
    if child.returncode:
        raise RuntimeError(child.stderr.strip() or 'isolated replay failed')
    report = json.loads(child.stdout)
    report.update(schema='sitoshi/sweep-independent-mldsa-replay/1', provider_trace=vector['provider_trace'],
                  r7_sha256=R7_HASH, scope='One public provider-positive vector. Timing covers pure Python verification on the host. Capture ends at the provider call. Full transaction acceptance, durable signature release and physical signer behavior are outside this measurement.')
    print(wire if args.export else json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
