"""Measure transaction-scoped funding reads on confirmed Bitcoin Core payments."""

import hashlib
import io
import json
import os
import platform
import random
import shutil
import socket
import statistics
import subprocess
import sys
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_enrollment_funding_reuse.json'
ROUNDS = 8


def require(condition, message):
    if not condition:
        raise ValueError(message)


def take(stream, size):
    data = stream.read(size)
    require(len(data) == size, 'truncated transaction')
    return data


def compact(stream):
    tag = take(stream, 1)[0]
    if tag < 253:
        return tag
    width, minimum = {253: (2, 253), 254: (4, 65536), 255: (8, 1 << 32)}[tag]
    value = int.from_bytes(take(stream, width), 'little')
    require(value >= minimum, 'noncanonical CompactSize')
    return value


def vectors(stream):
    inputs = compact(stream)
    require(inputs > 0, 'expected a funded transaction')
    for _ in range(inputs):
        take(stream, 36)
        take(stream, compact(stream))
        take(stream, 4)
    outputs = []
    for _ in range(compact(stream)):
        amount = int.from_bytes(take(stream, 8), 'little')
        outputs.append((amount, take(stream, compact(stream))))
    return inputs, outputs


def stripped_body(raw):
    stream = io.BytesIO(raw)
    version = take(stream, 4)
    require(take(stream, 2) == b'\x00\x01', 'expected wallet SegWit funding')
    inputs, _ = vectors(stream)
    end = stream.tell()
    for _ in range(inputs):
        for _ in range(compact(stream)):
            take(stream, compact(stream))
    locktime = take(stream, 4)
    require(not stream.read(1), 'trailing witness serialization')
    return version + raw[6:end] + locktime


def read_parent(body, expected_txid):
    digest = hashlib.sha256(hashlib.sha256(body).digest()).digest()
    require(digest[::-1].hex() == expected_txid, 'funding txid mismatch')
    stream = io.BytesIO(body)
    take(stream, 4)
    _, outputs = vectors(stream)
    take(stream, 4)
    require(not stream.read(1), 'trailing stripped serialization')
    return outputs


def executable(name):
    location = shutil.which(name)
    if location:
        return location
    for prefix in ('/workspace/sitoshi/bin', '/workspace/bitcoin/bin', '/usr/local/bin'):
        candidate = Path(prefix) / name
        if candidate.is_file():
            return str(candidate)
    raise FileNotFoundError(name)


@contextmanager
def node(directory):
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    options = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
    cli = [executable('bitcoin-cli'), *options]
    daemon = subprocess.Popen([executable('bitcoind'), *options, '-listen=0', '-connect=0', '-dnsseed=0', '-fallbackfee=0.0002', '-printtoconsole=0'], stdout=subprocess.DEVNULL)

    def rpc(method, *args, wallet=False):
        extra = ['-rpcwallet=funding'] if wallet else []
        lines = [item if isinstance(item, str) else json.dumps(item, separators=(',', ':')) for item in args]
        response = subprocess.run([*cli, *extra, '-stdin', method], input=''.join(line + '\n' for line in lines), text=True, capture_output=True, timeout=90)
        if response.returncode:
            raise RuntimeError(f'{method}: {response.stderr.strip()}')
        value = response.stdout.strip()
        if value.startswith(('{', '[')):
            return json.loads(value, parse_float=Decimal)
        return value

    try:
        subprocess.run([*cli, '-rpcwait', '-rpcwaittimeout=45', 'getblockchaininfo'], check=True, stdout=subprocess.DEVNULL, timeout=50)
        require(rpc('getblockchaininfo')['chain'] == 'regtest', 'expected isolated regtest')
        yield rpc
    finally:
        if daemon.poll() is None:
            try:
                rpc('stop')
            finally:
                try:
                    daemon.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    daemon.kill()
                    daemon.wait()


def funding(rpc, mine_to, addresses):
    # Vary the amount as well as the script so a wrong vout is visible in both fields.
    payments = {address: f'{(1000 + i) * Decimal("0.00000001"):.8f}' for i, address in enumerate(addresses)}
    txid = rpc('sendmany', '', payments, wallet=True)
    block = rpc('generatetoaddress', 1, mine_to)[0]
    core = rpc('getrawtransaction', txid, True, block)
    require(core['confirmations'] >= 1 and core['blockhash'] == block, 'payment was not mined in requested block')
    raw = bytes.fromhex(core['hex'])
    body = stripped_body(raw)
    require(len(raw) + 3 * len(body) == core['weight'], 'Core weight mismatch')
    decoded = read_parent(body, txid)
    expected = [(int(out['value'] * 100000000), bytes.fromhex(out['scriptPubKey']['hex'])) for out in core['vout']]
    require(decoded == expected, 'output table differs from Core')
    by_address = {out['scriptPubKey'].get('address'): out['n'] for out in core['vout']}
    indices = [by_address[address] for address in addresses]
    require(len(set(indices)) == len(payments), 'expected distinct funding outputs')
    for address, index in zip(addresses, indices):
        require(expected[index][0] == int(Decimal(payments[address]) * 100000000), 'wallet payment amount changed')
    receipt = {'txid': txid, 'blockhash': block, 'stripped_hex': body.hex(), 'core_weight': core['weight'], 'payment_vouts': indices}
    return txid, body, indices, expected, receipt


def resolve(requests, bodies, reuse):
    checked = {}
    resolved = []
    body_bytes = 0
    reads = 0
    for txid, index in requests:
        outputs = checked.get(txid) if reuse else None
        if outputs is None:
            body = bodies[txid]
            outputs = read_parent(body, txid)
            reads += 1
            body_bytes += len(body)
            if reuse:
                checked[txid] = outputs
        require(0 <= index < len(outputs), 'funding vout out of range')
        resolved.append(outputs[index])
    return resolved, reads, body_bytes


def check_rejections(fixtures, bodies):
    first, second = fixtures[:2]
    wrong = dict(bodies)
    wrong[first[0]] = second[1]
    for reuse in (False, True):
        for requests, table, reason in [([(first[0], 0)], wrong, 'funding txid mismatch'), ([(first[0], first[2][0]), (first[0], len(first[3]))], bodies, 'funding vout out of range')]:
            try:
                resolve(requests, table, reuse)
            except ValueError as error:
                require(str(error) == reason, f'unexpected refusal: {error}')
            else:
                raise AssertionError(reason)


def measure(name, requests, bodies, oracle):
    requests = list(requests)
    random.Random(601).shuffle(requests)
    expected = [oracle[txid][index] for txid, index in requests]
    distinct = {txid for txid, _ in requests}
    rows = []
    differences = []
    for trial in range(ROUNDS):
        times = {}
        for position, reuse in enumerate((False, True) if trial % 2 == 0 else (True, False)):
            cpu_start = time.process_time_ns()
            wall_start = time.perf_counter_ns()
            actual, reads, body_bytes = resolve(requests, bodies, reuse)
            wall = time.perf_counter_ns() - wall_start
            cpu = time.process_time_ns() - cpu_start
            require(actual == expected, 'requested outputs differ from Core or changed order')
            keys = distinct if reuse else [txid for txid, _ in requests]
            require(reads == len(keys) and body_bytes == sum(len(bodies[key]) for key in keys), 'incorrect body read accounting')
            times[reuse] = cpu
            rows.append({'trial': trial, 'position': position, 'mode': 'once_per_parent' if reuse else 'once_per_output', 'body_reads': reads, 'stripped_bytes_passed_to_sha256d': body_bytes, 'stripped_bytes_parsed': body_bytes, 'cpu_ns': cpu, 'wall_ns': wall})
            del actual
        differences.append(times[False] - times[True])
    return {'name': name, 'outputs': len(requests), 'distinct_parents': len(distinct), 'median_paired_cpu_ns_saved': statistics.median(differences), 'trials': rows}


def write_dataset(report):
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, delete=False, encoding='utf-8') as output:
        tmp = Path(output.name)
    try:
        tmp.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
        require(json.loads(tmp.read_text(encoding='utf-8')) == report, 'dataset round trip failed')
        os.replace(tmp, DATASET)
    finally:
        tmp.unlink(missing_ok=True)


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-funding-reuse-') as directory, node(directory) as rpc:
        version = rpc('getnetworkinfo')['subversion']
        rpc('createwallet', 'funding')
        mine_to = rpc('getnewaddress', '', 'bech32m', wallet=True)
        rpc('generatetoaddress', 125, mine_to)
        descriptors = rpc('listdescriptors', wallet=True)['descriptors']
        external = next(d['desc'] for d in descriptors if d['active'] and not d['internal'] and d['desc'].startswith('tr('))
        addresses = rpc('deriveaddresses', external, [10, 2057])
        require(len(set(addresses)) == 2048, 'address derivation failed')
        groups = [addresses[:1024]] + [addresses[i:i + 64] for i in range(1024, 2048, 64)]
        fixtures = [funding(rpc, mine_to, group) for group in groups]
    # Shut down Core before timing the Python reader. Every call starts with an empty cache.
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    bodies = {f[0]: f[1] for f in fixtures}
    oracle = {f[0]: f[3] for f in fixtures}
    check_rejections(fixtures, bodies)
    groups = [[(f[0], vout) for vout in f[2]] for f in fixtures]
    cases = [('one_parent_1024_outputs', groups[0]), ('sixteen_parents_1024_outputs', [r for group in groups[1:] for r in group]), ('sixteen_parents_used_once', [group[0] for group in groups[1:]])]
    results = [measure(name, requests, bodies, oracle) for name, requests in cases]
    report = {'schema': 'sitoshi/enrollment-funding-reuse/1', 'core': version, 'python': sys.version, 'platform': platform.platform(), 'cpu_affinity': [cpu], 'shuffle_seed': 601, 'scope': 'Python txid and output lookup from immutable stripped funding bodies in memory. Excludes RPC, disk IO, pin construction, signatures and other S23 enrollment work.', 'parents': [f[4] for f in fixtures], 'workloads': results}
    write_dataset(report)
    summary = [{'workload': case['name'], 'median_paired_cpu_ns_saved': case['median_paired_cpu_ns_saved'], 'body_bytes_by_mode': {row['mode']: row['stripped_bytes_parsed'] for row in case['trials'][:2]}} for case in results]
    print(json.dumps({'result': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'core': version, 'summary': summary}))


if __name__ == '__main__':
    main()
