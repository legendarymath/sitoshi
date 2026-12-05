"""Measure funding-reader memory and CPU against a Bitcoin Core decoding oracle.

The input is the stripped serialization of an unmined synthetic funding parent.
The caller supplies the expected txid and distinct vouts in wallet request order.
Peak allocations include the reader, hash wrapper and returned records. The input
file, oracle and caller's request are prepared before measurement. This measures
Python allocations on the host, not RSS, firmware RAM or full S23 enrollment.
"""
import gc
import hashlib
import io
import json
import os
import platform
import shutil
import socket
import statistics
import subprocess
import tempfile
import time
import tracemalloc
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_funding_stream_memory.json'
COUNT = 4096
BUFFER = 4096
MAX_BODY = 4_000_000
MODES = [('buffer', 'all'), ('buffer', 'selected'), ('stream', 'all'), ('stream', 'selected')]
VERIFY = 'python3 implementation/regtest/sweep_funding_stream_memory.py'


def compact(n):
    if n < 253:
        return bytes([n])
    width, tag = (2, 253) if n <= 65535 else (4, 254)
    return bytes([tag]) + n.to_bytes(width, 'little')


def make_parent():
    # Nonempty input script exercises the skip before the output count. Longer
    # output scripts exercise both CompactSize encodings in the same body.
    data = bytearray(bytes.fromhex('0200000001'))
    data.extend(hashlib.sha256(b'sitoshi funding fixture input').digest())
    data.extend(bytes.fromhex('010000000151fdffffff'))
    data.extend(compact(COUNT))
    for i in range(COUNT):
        seed = hashlib.sha256(i.to_bytes(4, 'little')).digest()
        script = b'\x51\x20' + seed if i % 127 else b'\x6a\x4c\xfa' + (seed * 8)[:250]
        data.extend((10_000 + i).to_bytes(8, 'little'))
        data.extend(compact(len(script)))
        data.extend(script)
    data.extend(bytes(4))
    return bytes(data)


def core_oracle(directory, body):
    daemon, cli = shutil.which('bitcoind'), shutil.which('bitcoin-cli')
    if not daemon or not cli:
        raise RuntimeError('Bitcoin Core bitcoind and bitcoin-cli must be on PATH')
    with socket.socket() as probe:
        probe.bind(('127.0.0.1', 0))
        port = probe.getsockname()[1]
    shared = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
    process = subprocess.Popen([daemon, *shared, '-daemon=0', '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0', '-printtoconsole=0'])
    try:
        def rpc(method, stdin=None):
            args = [cli, *shared, '-rpcwait', '-rpcwaittimeout=30']
            if stdin is not None:
                args.append('-stdin')
            output = subprocess.run([*args, method], input=stdin, text=True, capture_output=True, timeout=45)
            if output.returncode:
                raise RuntimeError(f'{method} failed: {output.stderr.strip()}')
            return json.loads(output.stdout, parse_float=Decimal)

        version = rpc('getnetworkinfo')['subversion']
        decoded = rpc('decoderawtransaction', body.hex() + '\nfalse\n')
        assert decoded['size'] == len(body) and decoded['txid'] == decoded['hash']
        records = tuple((int(v['value'] * 100_000_000), bytes.fromhex(v['scriptPubKey']['hex'])) for v in decoded['vout'])
        assert len(records) == COUNT and all(v['n'] == i for i, v in enumerate(decoded['vout']))
        return version, decoded['txid'], records
    finally:
        if process.poll() is None:
            process.terminate()
            try:
                process.wait(timeout=15)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait()


def exact(reader, size):
    if size > MAX_BODY:
        raise ValueError('field exceeds body limit')
    data = reader.read(size)
    if len(data) != size:
        raise ValueError('truncated funding transaction')
    return data


def count(reader):
    tag = exact(reader, 1)[0]
    if tag < 253:
        return tag
    width = {253: 2, 254: 4, 255: 8}[tag]
    value = int.from_bytes(exact(reader, width), 'little')
    if value < {2: 253, 4: 65536, 8: 2**32}[width]:
        raise ValueError('noncanonical CompactSize')
    return value


def skip(reader, size):
    if size > MAX_BODY:
        raise ValueError('field exceeds body limit')
    while size:
        take = min(size, BUFFER)
        exact(reader, take)
        size -= take


class HashingSource(io.RawIOBase):
    def __init__(self, source, digest):
        super().__init__()
        self.source = source
        self.digest = digest
        self.total = 0

    def readable(self):
        return True

    def readinto(self, target):
        n = self.source.readinto(target)
        self.total += n
        if self.total > MAX_BODY:
            raise ValueError('funding body exceeds limit')
        self.digest.update(memoryview(target)[:n])
        return n


def outputs(reader, request, wanted, retention):
    exact(reader, 4)
    inputs = count(reader)
    if inputs == 0:
        raise ValueError('expected stripped serialization with inputs')
    for _ in range(inputs):
        exact(reader, 36)
        skip(reader, count(reader))
        exact(reader, 4)
    n = count(reader)
    if max(request) >= n or min(request) < 0:
        raise ValueError('unknown output')
    full, selected = [], {}
    for i in range(n):
        amount = int.from_bytes(exact(reader, 8), 'little')
        length = count(reader)
        if retention == 'all':
            full.append((amount, exact(reader, length)))
        elif i in wanted:
            selected[i] = (amount, exact(reader, length))
        else:
            skip(reader, length)
    exact(reader, 4)
    if reader.read(1):
        raise ValueError('trailing bytes')
    index = full if retention == 'all' else selected
    return tuple(index[i] for i in request)


def recover(path, txid, request, mode):
    transport, retention = mode
    wanted = frozenset(request)
    if not request or len(wanted) != len(request):
        raise ValueError('expected distinct output requests')
    digest = hashlib.sha256()
    with path.open('rb', buffering=0) as source:
        if transport == 'buffer':
            length = os.fstat(source.fileno()).st_size
            if length > MAX_BODY:
                raise ValueError('funding body exceeds limit')
            body = exact(source, length)
            if source.read(1):
                raise ValueError('funding file grew during read')
            digest.update(body)
            with io.BytesIO(body) as reader:
                result = outputs(reader, request, wanted, retention)
        else:
            tap = HashingSource(source, digest)
            with io.BufferedReader(tap, buffer_size=BUFFER) as reader:
                result = outputs(reader, request, wanted, retention)
            length = tap.total
    if hashlib.sha256(digest.digest()).digest()[::-1].hex() != txid:
        raise ValueError('funding txid mismatch')
    return length, result


def rejection_checks(directory, good, body, txid):
    truncated = directory / 'truncated.bin'
    truncated.write_bytes(body[:-1])
    extra = directory / 'extra.bin'
    extra.write_bytes(body + b'\x00')
    cases = [(good, '00' * 32, (0,), 'funding txid mismatch'),
             (good, txid, (COUNT,), 'unknown output'),
             (good, txid, (0, 0), 'expected distinct output requests'),
             (truncated, txid, (0,), 'truncated funding transaction'),
             (extra, txid, (0,), 'trailing bytes')]
    for mode in MODES:
        for path, expected_id, request, reason in cases:
            try:
                recover(path, expected_id, request, mode)
            except ValueError as error:
                assert str(error) == reason, (mode, reason, str(error))
            else:
                raise AssertionError((mode, reason))
    return len(cases) * len(MODES)


def measure(path, txid, oracle, size):
    # Odd stride permutes a power-of-two output count and keeps request order
    # different from serialization order in the multi-output cases.
    request = tuple((COUNT - 1 + 2053 * i) % COUNT for i in range(size))
    expected = (path.stat().st_size, tuple(oracle[i] for i in request))
    samples = {mode: [] for mode in MODES}
    peaks = {mode: [] for mode in MODES}
    for mode in MODES:
        assert recover(path, txid, request, mode) == expected
    for r in range(8):
        for mode in MODES[r % 4:] + MODES[:r % 4]:
            start = time.process_time_ns()
            value = recover(path, txid, request, mode)
            elapsed = time.process_time_ns() - start
            assert value == expected
            samples[mode].append(elapsed)
            del value
    for mode in MODES:
        for _ in range(3):
            gc.collect()
            tracemalloc.start()
            try:
                value = recover(path, txid, request, mode)
                peak = tracemalloc.get_traced_memory()[1]
            finally:
                tracemalloc.stop()
            assert value == expected
            peaks[mode].append(peak)
            del value
    return [{'requested_outputs': size, 'transport': m[0], 'retention': m[1],
             'bytes_read_per_trial': expected[0], 'cpu_ns': samples[m],
             'median_cpu_ns': statistics.median(samples[m]), 'python_peak_bytes': peaks[m],
             'median_python_peak_bytes': statistics.median(peaks[m])} for m in MODES]


def main():
    if not __debug__:
        raise RuntimeError('verification requires Python assertions')
    if tracemalloc.is_tracing():
        raise RuntimeError('start without an external allocation tracer')
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        body = make_parent()
        path = directory / 'funding.bin'
        path.write_bytes(body)
        core_dir = directory / 'core'
        core_dir.mkdir()
        core, txid, oracle = core_oracle(core_dir, body)
        checks = rejection_checks(directory, path, body, txid)
        rows = [row for size in (1, 64, 1024) for row in measure(path, txid, oracle, size)]
        dataset = {'schema': 'sitoshi/funding-stream-memory/1', 'result': 'PASS', 'verify_cmd': VERIFY,
                   'core': core, 'python': platform.python_version(), 'machine': platform.machine(),
                   'txid': txid, 'stripped_bytes': len(body), 'parent_outputs': len(oracle),
                   'stream_buffer_bytes': BUFFER, 'rejection_checks': checks, 'rows': rows,
                   'scope': 'Warm local file, synthetic unmined stripped funding transaction. CPU and traced Python allocations for one authenticated output lookup. No hardware or full enrollment measurement.'}
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, delete=False, encoding='utf-8') as out:
        json.dump(dataset, out, indent=2)
        out.write('\n')
        pending = Path(out.name)
    try:
        assert json.loads(pending.read_text(encoding='utf-8')) == dataset
        pending.replace(DATASET)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps({'result': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'core': core,
                      'txid': txid, 'stripped_bytes': dataset['stripped_bytes'], 'rejection_checks': checks,
                      'summary': [{k: v for k, v in row.items() if k not in ('cpu_ns', 'python_peak_bytes')} for row in rows]}))


if __name__ == '__main__':
    main()
