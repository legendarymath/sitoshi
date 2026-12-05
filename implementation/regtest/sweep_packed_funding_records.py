"""Compare two in-memory representations for authenticated P2TR funding lookup.

Inputs are a stripped funding transaction, an independently supplied expected
transaction ID, and a file of uint32 little-endian vouts in wallet order. The
packed result stores the wire amount and the 32-byte witness program per slot.
The synthetic funding transaction is decoded by Core on a private regtest node.
"""
import base64
import gc
import hashlib
import json
import os
import platform
import random
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import time
import tracemalloc
import urllib.error
import urllib.request
from array import array
from decimal import Decimal
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parents[2]
DEST = ROOT / 'benchmarks' / 'sweep_packed_funding_records.json'
VERIFY = 'python3 implementation/regtest/sweep_packed_funding_records.py'
U32 = struct.Struct('<I')
U64 = struct.Struct('<Q')
MODES = ('dictionary', 'packed')


class Invalid(ValueError):
    pass


def exact(stream, size):
    data = stream.read(size)
    if len(data) != size:
        raise Invalid('truncated input')
    return data


class TxReader:
    def __init__(self, stream):
        self.stream = stream
        self.hash = hashlib.sha256()

    def take(self, size):
        data = exact(self.stream, size)
        self.hash.update(data)
        return data

    def skip(self, size):
        while size:
            chunk = min(size, 1024)
            self.take(chunk)
            size -= chunk

    def compact(self):
        tag = self.take(1)[0]
        if tag < 253:
            return tag
        width = {253: 2, 254: 4, 255: 8}[tag]
        value = int.from_bytes(self.take(width), 'little')
        if value < {2: 253, 4: 65536, 8: 1 << 32}[width]:
            raise Invalid('nonminimal CompactSize')
        return value


def lookup(tx_path, order_path, expected_txid, mode):
    if mode not in MODES:
        raise ValueError(mode)
    with tx_path.open('rb', buffering=2048) as body, order_path.open('rb', buffering=1024) as order:
        length = os.fstat(body.fileno()).st_size
        count, tail = divmod(os.fstat(order.fileno()).st_size, 4)
        if tail or not 1 <= count <= 65535 or length > 4_000_000:
            raise Invalid('lookup input bounds')
        tx = TxReader(body)
        tx.take(4)
        inputs = tx.compact()
        if not 1 <= inputs <= length // 41:
            raise Invalid('expected stripped inputs')
        for _ in range(inputs):
            tx.take(36)
            tx.skip(tx.compact())
            tx.take(4)
        outputs = tx.compact()
        if outputs < count or outputs > (length - body.tell() - 4) // 9:
            raise Invalid('output count')
        packed = mode == 'packed'
        slots = array('H', [0]) * outputs if packed else {}
        records = bytearray(40 * count) if packed else [None] * count
        for rank in range(1, count + 1):
            vout = U32.unpack(exact(order, 4))[0]
            if vout >= outputs:
                raise Invalid('vout beyond funding outputs')
            if (slots[vout] if packed else slots.get(vout, 0)):
                raise Invalid('duplicate requested vout')
            slots[vout] = rank
        for vout in range(outputs):
            amount = tx.take(8)
            size = tx.compact()
            rank = slots[vout] if packed else slots.get(vout, 0)
            if not rank:
                tx.skip(size)
                continue
            if size != 34 or tx.take(2) != b'\x51\x20':
                raise Invalid('selected output is not P2TR')
            record = amount + tx.take(32)
            if packed:
                start = (rank - 1) * 40
                records[start:start + 40] = record
            else:
                records[rank - 1] = record
        tx.take(4)
        if body.read(1):
            raise Invalid('trailing funding bytes')
        if hashlib.sha256(tx.hash.digest()).digest()[::-1].hex() != expected_txid:
            raise Invalid('funding txid mismatch')
        return records


def fixture():
    parts = [U32.pack(2), b'\x01', hashlib.sha256(b'Sitoshi packed funding fixture').digest(), U32.pack(7), b'\x00', bytes.fromhex('fdffffff'), b'\xfd\x00\x10']
    for i in range(4096):
        program = hashlib.sha256(U32.pack(i)).digest()
        script = b'\x00\x14' + program[:20] if i % 8 == 0 else b'\x51\x20' + program
        parts.extend((U64.pack(1000 + i), bytes([len(script)]), script))
    return b''.join(parts) + U32.pack(0)


def core_decode(directory, raw):
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind') or 'bitcoind'
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    node = subprocess.Popen([binary, '-regtest', '-datadir=' + str(directory), '-server=1', '-listen=0', '-connect=0', '-discover=0', '-rpcbind=127.0.0.1', '-rpcport=' + str(port), '-printtoconsole=0'], stdout=subprocess.DEVNULL)
    cookie = directory / 'regtest' / '.cookie'
    def rpc(method, params):
        auth = base64.b64encode(cookie.read_bytes().strip()).decode()
        payload = json.dumps({'id': 1, 'method': method, 'params': params}).encode()
        request = urllib.request.Request(f'http://127.0.0.1:{port}/', data=payload, headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        with urllib.request.urlopen(request, timeout=15) as response:
            message = json.load(response, parse_float=Decimal)
        if message.get('error'):
            raise RuntimeError(message['error'])
        return message['result']
    try:
        deadline = time.monotonic() + 45
        while True:
            if node.poll() is not None:
                raise RuntimeError('private regtest node exited with ' + str(node.returncode))
            try:
                info = rpc('getnetworkinfo', [])
                break
            except (OSError, urllib.error.URLError):
                if time.monotonic() >= deadline:
                    raise
                time.sleep(0.1)
        assert rpc('getblockchaininfo', [])['chain'] == 'regtest'
        decoded = rpc('decoderawtransaction', [raw.hex(), False])
        return info['subversion'], decoded
    finally:
        if node.poll() is None:
            node.terminate()
        try:
            node.wait(timeout=20)
        except subprocess.TimeoutExpired:
            node.kill()
            node.wait()


def write_order(path, indices):
    path.write_bytes(b''.join(U32.pack(index) for index in indices))


def check_records(result, expected, mode):
    if mode == 'packed':
        assert len(result) == 40 * len(expected)
        assert all(result[40*i:40*i+40] == value for i, value in enumerate(expected))
    else:
        assert result == expected


def rejection_checks(directory, raw, txid):
    tx, order = directory / 'bad.tx', directory / 'bad.order'
    cases = [
        ('duplicate', raw, [1, 1], txid, 'duplicate requested vout'),
        ('out of range', raw, [4096], txid, 'vout beyond funding outputs'),
        ('wrong script type', raw, [0], txid, 'selected output is not P2TR'),
        ('changed locktime', raw[:-1] + b'\x01', [1], txid, 'funding txid mismatch'),
        ('truncated locktime', raw[:-1], [1], txid, 'truncated input'),
        ('trailing byte', raw + b'\x00', [1], txid, 'trailing funding bytes'),
        ('wrong trusted id', raw, [1], '00' * 32, 'funding txid mismatch'),
        ('empty request', raw, [], txid, 'lookup input bounds'),
    ]
    passed = []
    for name, body, indices, expected_id, reason in cases:
        tx.write_bytes(body)
        write_order(order, indices)
        for mode in MODES:
            try:
                lookup(tx, order, expected_id, mode)
            except Invalid as error:
                assert str(error) == reason, (name, mode, error)
                passed.append([name, mode, reason])
            else:
                raise AssertionError((name, mode, 'unexpected success'))
    return passed


def measure(tx, order, txid, expected):
    trials = {mode: {'cpu_ns': [], 'peak_python_bytes': []} for mode in MODES}
    for mode in MODES:
        check_records(lookup(tx, order, txid, mode), expected, mode)
    for metric, rounds in [('cpu_ns', 8), ('peak_python_bytes', 4)]:
        for iteration in range(rounds):
            for mode in MODES[::1 if iteration % 2 == 0 else -1]:
                if metric == 'cpu_ns':
                    start = time.thread_time_ns()
                    records = lookup(tx, order, txid, mode)
                    value = time.thread_time_ns() - start
                else:
                    gc.collect()
                    tracemalloc.start()
                    try:
                        records = lookup(tx, order, txid, mode)
                        value = tracemalloc.get_traced_memory()[1]
                    finally:
                        tracemalloc.stop()
                check_records(records, expected, mode)
                del records
                trials[mode][metric].append(value)
    for row in trials.values():
        row['median_cpu_ns'] = median(row['cpu_ns'])
        row['median_peak_python_bytes'] = median(row['peak_python_bytes'])
        row['all_observed_peaks_within_64_kib'] = max(row['peak_python_bytes']) <= 65536
    return trials


def main():
    if not __debug__ or array('H').itemsize != 2:
        raise RuntimeError('verification requires assertions and a two-byte unsigned short')
    with tempfile.TemporaryDirectory(prefix='sitoshi-packed-funding-') as tmp:
        directory = Path(tmp)
        raw = fixture()
        core, decoded = core_decode(directory, raw)
        txid = decoded['txid']
        outputs = decoded['vout']
        assert len(outputs) == 4096 and decoded['size'] == len(raw)
        assert all(output['n'] == i for i, output in enumerate(outputs))
        oracle = {}
        for output in outputs:
            script = bytes.fromhex(output['scriptPubKey']['hex'])
            if script[:2] == b'\x51\x20' and len(script) == 34:
                sats = output['value'] * 100_000_000
                assert sats == int(sats)
                oracle[output['n']] = U64.pack(int(sats)) + script[2:]
        tx, order = directory / 'funding.tx', directory / 'requested.vouts'
        tx.write_bytes(raw)
        refusals = rejection_checks(directory, raw, txid)
        rows = []
        for count in (1, 64, 1024):
            indices = random.Random(61000 + count).sample(list(oracle), count)
            assert count == 1 or indices != sorted(indices)
            write_order(order, indices)
            expected = [oracle[i] for i in indices]
            rows.append({'requested': count, 'request_sha256': hashlib.sha256(order.read_bytes()).hexdigest(), 'ordered_records_sha256': hashlib.sha256(b''.join(expected)).hexdigest(), 'trials': measure(tx, order, txid, expected)})
        report = {'schema': 'sitoshi/packed-funding-lookup/1', 'result': 'PASS', 'core': core, 'python': sys.version, 'machine': platform.machine(), 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'txid': txid, 'stripped_bytes': len(raw), 'outputs': len(outputs), 'rows': rows, 'refusals': refusals, 'verify_cmd': VERIFY, 'scope': 'Synthetic Core-decoded stripped funding transaction. Both lookups open the same files and return amount and P2TR program in request order. Peak covers Python-traced allocations from lookup entry through return, including file buffers, request index and result. Excludes the caller, oracle, interpreter baseline, native stack and OS cache. Timing uses the calling thread with warm files.'}
    DEST.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DEST.parent, prefix=DEST.stem + '-', suffix='.tmp', encoding='utf-8', delete=False) as handle:
        staged = Path(handle.name)
    try:
        staged.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
        assert json.loads(staged.read_text(encoding='utf-8')) == report
        os.replace(staged, DEST)
    finally:
        staged.unlink(missing_ok=True)
    summary = [{'requested': row['requested'], 'mode': mode, 'median_cpu_ns': stats['median_cpu_ns'], 'median_peak_python_bytes': stats['median_peak_python_bytes'], 'max_peak_python_bytes': max(stats['peak_python_bytes']), 'all_observed_peaks_within_64_kib': stats['all_observed_peaks_within_64_kib']} for row in rows for mode, stats in row['trials'].items()]
    print(json.dumps({'result': 'PASS', 'dataset': str(DEST.relative_to(ROOT)), 'core': core, 'refusals_checked': len(refusals), 'summary': summary}))


if __name__ == '__main__':
    main()
