"""Measure successful activation of sibling regtest blocks on isolated Core nodes.

With no arguments, generate two ordinary coinbase-only siblings and exercise the
collector. For a council panel, supply --manifest PATH. The manifest names a
trusted local Core executable by core_sha256, the ruleset, the parent block by
parent_hash, and candidate and honest objects containing path and sha256 for
raw binary blocks. report_id and report_source_sha256 identify the report the
operator is investigating. Optional snapshot names a stopped regtest network
directory containing blocks/ and chainstate/. Paths are relative to the manifest.
Fixture designation and the executable's implementation of the frozen rule
require independent review. This program does not import community submissions.
"""
import argparse
import base64
import ctypes
import hashlib
import http.client
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time
from contextlib import contextmanager


def require(condition, message):
    if not condition:
        raise ValueError(message)


def file_hash(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def double_hash(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def block_id(data):
    require(len(data) > 80, 'truncated block')
    return double_hash(data[:80])[::-1].hex()


def address(byte):
    payload = b'\x6f' + bytes([byte]) * 20
    number = int.from_bytes(payload + double_hash(payload)[:4], 'big')
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    result = ''
    while number:
        number, digit = divmod(number, 58)
        result = alphabet[digit] + result
    return result


class RpcError(Exception):
    def __init__(self, error):
        super().__init__(str(error))
        self.code = error['code']


class Node:
    def __init__(self, port, directory):
        self.port = port
        self.directory = directory
        self.auth = None

    def call(self, method, params=()):
        if self.auth is None:
            cookie = (self.directory / 'regtest' / '.cookie').read_bytes().strip()
            self.auth = 'Basic ' + base64.b64encode(cookie).decode('ascii')
        body = json.dumps({'id': 1, 'method': method, 'params': params}).encode()
        connection = http.client.HTTPConnection('127.0.0.1', self.port, timeout=120)
        try:
            connection.request('POST', '/', body, {'Authorization': self.auth, 'Content-Type': 'application/json'})
            response = json.loads(connection.getresponse().read())
        finally:
            connection.close()
        if response.get('error') is not None:
            raise RpcError(response['error'])
        return response['result']


@contextmanager
def isolated_node(binary, snapshot=None):
    with tempfile.TemporaryDirectory(prefix='sitoshi-block-pair-') as temp:
        directory = Path(temp)
        if snapshot is not None:
            network = directory / 'regtest'
            network.mkdir()
            for name in ('blocks', 'chainstate'):
                shutil.copytree(snapshot / name, network / name)
        with socket.socket() as reservation:
            reservation.bind(('127.0.0.1', 0))
            port = reservation.getsockname()[1]
        command = [str(binary), '-regtest', '-server=1', '-networkactive=0', '-listen=0', '-discover=0', '-dnsseed=0', '-disablewallet=1', '-assumevalid=0', '-par=1', '-printtoconsole=0', '-rpcbind=127.0.0.1', f'-rpcport={port}', f'-datadir={directory}']
        with (directory / 'startup.log').open('w+b') as log:
            process = subprocess.Popen(command, stdout=log, stderr=log)
            node = Node(port, directory)
            try:
                deadline = time.monotonic() + 120
                while True:
                    if process.poll() is not None:
                        log.seek(0)
                        raise RuntimeError('bitcoind startup failed: ' + log.read()[-2000:].decode(errors='replace'))
                    try:
                        info = node.call('getblockchaininfo')
                        break
                    except RpcError as error:
                        if error.code != -28:
                            raise
                    except (FileNotFoundError, ConnectionError):
                        pass
                    if time.monotonic() >= deadline:
                        raise TimeoutError('Core RPC startup')
                    time.sleep(0.05)
                require(info['chain'] == 'regtest', 'unexpected network')
                require(node.call('getnetworkinfo')['networkactive'] is False, 'network enabled')
                yield node, process.pid
            finally:
                if process.poll() is None:
                    process.terminate()
                    try:
                        process.wait(timeout=60)
                    except subprocess.TimeoutExpired:
                        process.kill()
                        process.wait()


def daemon_clock(pid):
    library = ctypes.CDLL(None)
    get_clock = library.clock_getcpuclockid
    get_clock.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_int)]
    get_clock.restype = ctypes.c_int
    clock = ctypes.c_int()
    error = get_clock(pid, ctypes.byref(clock))
    if error:
        raise OSError(error, os.strerror(error))
    return clock.value


def measure(binary, snapshot, parent, data):
    identity = block_id(data)
    require(data[4:36][::-1].hex() == parent, 'fixture header has wrong parent')
    wire_hex = data.hex()
    with isolated_node(binary, snapshot) as (node, pid):
        require(node.call('getbestblockhash') == parent, 'starting tip mismatch')
        try:
            node.call('getblockheader', [identity])
        except RpcError as error:
            if error.code != -5:
                raise
        else:
            raise ValueError('fixture header was already indexed')
        clock = daemon_clock(pid)
        wall_start = time.monotonic_ns()
        cpu_start = time.clock_gettime_ns(clock)
        result = node.call('submitblock', [wire_hex])
        cpu_ns = time.clock_gettime_ns(clock) - cpu_start
        elapsed_ns = time.monotonic_ns() - wall_start
        require(result is None, f'Core submitblock result: {result!r}')
        require(node.call('getbestblockhash') == identity, 'submitted sibling did not become active tip')
        require(cpu_ns > 0 and elapsed_ns > 0, 'clock returned an unusable duration')
        return {'active_tip': identity, 'daemon_cpu_ns': cpu_ns, 'rpc_elapsed_ns': elapsed_ns}


def smoke_inputs(binary):
    blocks = {}
    for byte, label in enumerate(('candidate', 'honest'), start=1):
        with isolated_node(binary) as (node, _):
            parent = node.call('getbestblockhash')
            identity, = node.call('generatetoaddress', [1, address(byte)])
            data = bytes.fromhex(node.call('getblock', [identity, 0]))
            require(block_id(data) == identity, 'generated block identity mismatch')
            blocks[label] = data
    return parent, blocks


def load_panel(path, binary_hash):
    manifest = json.loads(path.read_text(encoding='utf-8'))
    require(manifest['core_sha256'] == binary_hash, 'Core build digest mismatch')
    for field in ('ruleset', 'report_id'):
        require(isinstance(manifest[field], str) and manifest[field].strip(), f'missing {field}')
    for field in ('report_source_sha256', 'parent_hash'):
        value = manifest[field]
        require(isinstance(value, str) and len(value) == 64 and all(c in '0123456789abcdef' for c in value), f'invalid {field}')
    blocks = {}
    for label in ('candidate', 'honest'):
        entry = manifest[label]
        data = (path.parent / entry['path']).read_bytes()
        require(hashlib.sha256(data).hexdigest() == entry['sha256'], label + ' fixture digest mismatch')
        blocks[label] = data
    snapshot = (path.parent / manifest['snapshot']).resolve() if manifest.get('snapshot') else None
    metadata = {key: manifest[key] for key in ('ruleset', 'report_id', 'report_source_sha256')}
    metadata['manifest_sha256'] = file_hash(path)
    return manifest['parent_hash'], blocks, snapshot, metadata


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--manifest', type=Path)
    parser.add_argument('--bitcoind', default='bitcoind')
    parser.add_argument('--order-pairs', type=int, default=1, help='each repetition runs both AB and BA')
    args = parser.parse_args()
    require(args.order_pairs > 0, 'positive repetition count required')
    location = shutil.which(args.bitcoind)
    require(location is not None, 'bitcoind missing')
    binary = Path(location).resolve()
    binary_hash = file_hash(binary)
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    if args.manifest:
        parent, blocks, snapshot, metadata = load_panel(args.manifest.resolve(), binary_hash)
        mode = 'operator_designated_fixture_pair'
    else:
        parent, blocks = smoke_inputs(binary)
        snapshot, metadata, mode = None, {}, 'ordinary_regtest_collector_selftest'
    require(block_id(blocks['candidate']) != block_id(blocks['honest']), 'identical siblings')
    require(all(data[4:36][::-1].hex() == parent for data in blocks.values()), 'sibling parent mismatch')
    pairs = []
    for repetition in range(args.order_pairs):
        for order in (('candidate', 'honest'), ('honest', 'candidate')):
            samples = {label: measure(binary, snapshot, parent, blocks[label]) for label in order}
            row = {'repetition': repetition + 1, 'order': order, 'samples': samples}
            if args.manifest:
                row['strictly_over_six_fifths'] = {metric: 5 * samples['candidate'][metric] > 6 * samples['honest'][metric] for metric in ('daemon_cpu_ns', 'rpc_elapsed_ns')}
            pairs.append(row)
    require(file_hash(binary) == binary_hash, 'Core executable changed during collection')
    print(json.dumps({'status': 'paired_activations_verified', 'mode': mode, 'core_sha256': binary_hash, 'machine': os.uname().machine, 'kernel': os.uname().release, 'pinned_cpu': cpu, 'parent_hash': parent, 'fixtures': {label: {'sha256': hashlib.sha256(data).hexdigest(), 'block_hash': block_id(data), 'serialized_bytes': len(data)} for label, data in blocks.items()}, 'panel': metadata, 'pairs': pairs, 'scope': 'Fresh daemon per sample. OS page cache is shared. Process CPU includes Core RPC handling and activation. RPC elapsed time also includes local client serialization and transport. Neither clock isolates script verification or measures IBD. Fixture provenance, baseline designation and frozen-rule enforcement require independent evidence. The smoke panel exercises the collector only.'}, separators=(',', ':')))


if __name__ == '__main__':
    main()
