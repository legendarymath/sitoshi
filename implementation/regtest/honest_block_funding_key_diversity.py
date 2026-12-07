"""Measure fresh Core acceptance of equal-weight honest P2WPKH sibling blocks.

Run from the repository root. All private keys are public regtest fixtures.
Use --replay to validate the stored blocks on fresh nodes without replacing timings.
"""
import argparse
import base64
import ctypes
import hashlib
import http.client
import json
import os
from pathlib import Path
import platform
import re
import shutil
import socket
import statistics
import struct
import subprocess
import tempfile
import time
import zlib
from contextlib import contextmanager


DATA = Path('benchmarks/honest_block_funding_key_diversity.json')
ARMS = ('shared', 'distinct')
COUNT = 647
WEIGHT = 301362
VALUE = 100000
FEE = 1000
ZERO = bytes(32)
FINAL = bytes.fromhex('ffffffff')
ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
MOCKTIME = 1750000000


def require(condition, message):
    if not condition:
        raise ValueError(message)


def u32(value):
    return struct.pack('<I', value)


def digest(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def block_id(raw):
    return digest(raw[:80])[::-1].hex()


def compact(n):
    if n < 253:
        return bytes([n])
    return b'\xfd' + struct.pack('<H', n)


def item(data):
    return compact(len(data)) + data


def output(value, script):
    return struct.pack('<Q', value) + item(script)


def txin(txid, index, script=b''):
    return txid + u32(index) + item(script) + FINAL


def transaction(inp, outputs, lock=0, witness=None):
    body = b'\x01' + inp + compact(len(outputs)) + b''.join(outputs)
    if witness is None:
        return u32(2) + body + u32(lock)
    return u32(2) + b'\x00\x01' + body + witness + u32(lock)


def merkle(leaves):
    level = list(leaves)
    while len(level) > 1:
        if len(level) % 2:
            level.append(level[-1])
        level = [digest(level[i] + level[i + 1]) for i in range(0, len(level), 2)]
    return level[0]


def public_fixture_wif(index):
    secret = hashlib.sha256(b'Sitoshi regtest funding key diversity v1/' + u32(index)).digest()
    payload = b'\xef' + secret + b'\x01'
    n = int.from_bytes(payload + digest(payload)[:4], 'big')
    chars = []
    while n:
        n, r = divmod(n, 58)
        chars.append(ALPHABET[r])
    return ''.join(reversed(chars))


def unused_port():
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        return sock.getsockname()[1]


class Core:
    def __init__(self, process, directory, port):
        self.process = process
        self.cookie = directory / 'regtest' / '.cookie'
        self.port = port
        self.connection = None

    def call(self, method, *params):
        if self.connection is None:
            self.connection = http.client.HTTPConnection('127.0.0.1', self.port, timeout=120)
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params})
        try:
            self.connection.request('POST', '/', body, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            reply = json.loads(self.connection.getresponse().read())
        except (OSError, http.client.HTTPException):
            self.connection.close()
            self.connection = None
            raise
        if reply.get('error') is not None:
            raise RuntimeError(f'{method} returned {reply["error"]}')
        return reply['result']


@contextmanager
def node(directory, binary):
    directory.mkdir(exist_ok=True)
    port = unused_port()
    command = [binary, '-regtest', '-server', '-daemon=0', '-disablewallet', '-listen=0', '-networkactive=0', '-dnsseed=0', '-persistmempool=0', '-assumevalid=0', '-par=1', '-debuglogfile=debug.log', f'-mocktime={MOCKTIME}', f'-datadir={directory}', f'-rpcport={port}']
    process = subprocess.Popen(command, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    client = Core(process, directory, port)
    try:
        deadline = time.monotonic() + 60
        while True:
            if process.poll() is not None:
                raise RuntimeError(process.stderr.read().decode(errors='replace'))
            try:
                info = client.call('getblockchaininfo')
                break
            except (OSError, RuntimeError, http.client.HTTPException):
                if time.monotonic() >= deadline:
                    raise
                time.sleep(0.05)
        require(info['chain'] == 'regtest', 'fixture requires regtest')
        yield client
    finally:
        if process.poll() is None:
            try:
                client.call('stop')
            except (OSError, RuntimeError, http.client.HTTPException):
                process.terminate()
        try:
            process.wait(timeout=30)
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait()
            raise
        finally:
            if client.connection:
                client.connection.close()
            process.stderr.close()


def keys(client):
    result = []
    for i in range(COUNT + 1):
        wif = public_fixture_wif(i)
        desc = client.call('getdescriptorinfo', f'wpkh({wif})')['descriptor']
        match = re.fullmatch(r'wpkh\(([0-9a-f]{66})\)#[a-z0-9]{8}', desc)
        require(match is not None, 'expected a compressed public-key descriptor')
        pub = bytes.fromhex(match[1])
        keyhash = hashlib.new('ripemd160', hashlib.sha256(pub).digest()).digest()
        result.append((wif, pub, b'\x00\x14' + keyhash))
    require(len({entry[2] for entry in result}) == COUNT + 1, 'duplicate fixture key')
    return result


def signed_payment(client, fund, index, key, outputs, sig_size):
    wif, pub, script = key
    prev = {'txid': fund, 'vout': index, 'scriptPubKey': script.hex(), 'amount': '0.00100000'}
    inp = txin(bytes.fromhex(fund)[::-1], index)
    # Final sequence makes nLockTime inactive. Vary it to select the DER length.
    for lock in range(4096):
        bare = transaction(inp, outputs, lock)
        signed = client.call('signrawtransactionwithkey', bare.hex(), [wif], [prev], 'ALL')
        require(signed['complete'], 'Core failed to sign funded payment')
        raw = bytes.fromhex(signed['hex'])
        prefix = bare[:4] + b'\x00\x01' + bare[4:-4]
        require(raw.startswith(prefix) and raw[-4:] == bare[-4:], 'unexpected signed transaction body')
        stack = raw[len(prefix):-4]
        size = stack[1]
        require(stack[:1] == b'\x02' and stack[2:3] == b'\x30' and stack[1 + size] == 1 and stack[2 + size:] == item(pub), 'unexpected P2WPKH witness')
        if size == sig_size:
            return bare, raw
    raise RuntimeError('DER length search exhausted')


def sibling(parent, timestamp, bits, miner_script, rows):
    commitment = digest(merkle([ZERO] + [digest(raw) for _, raw in rows]) + ZERO)
    cb_input = txin(ZERO, 0xffffffff, b'\x01\x67')  # BIP34 height 103
    outs = [output(50 * 100000000 + COUNT * FEE, miner_script), output(0, bytes.fromhex('6a24aa21a9ed') + commitment)]
    bare_cb = transaction(cb_input, outs)
    full_cb = transaction(cb_input, outs, witness=b'\x01\x20' + ZERO)
    txroot = merkle([digest(bare_cb)] + [digest(bare) for bare, _ in rows])
    prefix = u32(0x20000000) + bytes.fromhex(parent)[::-1] + txroot + u32(timestamp) + u32(bits)
    require(bits == 0x207fffff, 'unexpected regtest difficulty')
    target = (bits & 0x7fffff) << (8 * ((bits >> 24) - 3))
    for nonce in range(1 << 32):
        header = prefix + u32(nonce)
        if int.from_bytes(digest(header), 'little') <= target:
            break
    else:
        raise RuntimeError('regtest mining failed')
    start = header + compact(COUNT + 1)
    raw = start + full_cb + b''.join(tx for _, tx in rows)
    stripped_size = len(start) + len(bare_cb) + sum(len(bare) for bare, _ in rows)
    require(3 * stripped_size + len(raw) == WEIGHT, 'independent block weight mismatch')
    return raw


def build_fixture(client):
    desc = client.call('getdescriptorinfo', 'raw(51)')['descriptor']
    hashes = client.call('generatetodescriptor', 101, desc)
    coin = client.call('getblock', hashes[0], 2)['tx'][0]
    require(coin['vout'][0]['scriptPubKey']['hex'] == '51' and coin['vout'][0]['value'] == 50, 'unexpected mature coinbase')
    book = keys(client)
    funding_outputs = []
    for i in range(COUNT):
        funding_outputs.extend([output(VALUE, book[0][2]), output(VALUE, book[i + 1][2])])
    funding_outputs.append(output(50 * 100000000 - 2 * COUNT * VALUE - FEE, book[0][2]))
    funding = transaction(txin(bytes.fromhex(coin['txid'])[::-1], 0), funding_outputs)
    fund_id = digest(funding)[::-1].hex()
    parent = client.call('generateblock', desc, [funding.hex()])['hash']
    header = client.call('getblockheader', parent)
    require(header['height'] == 102 and client.call('getblock', parent, 1)['tx'][1:] == [fund_id], 'bad common funding block')
    blocks = {}
    for arm in ARMS:
        rows = []
        for i in range(COUNT):
            two = i >= 504
            script = book[1][2]
            payouts = [output(VALUE - FEE, script)]
            if two:
                payouts = [output((VALUE - FEE) // 2, script), output((VALUE - FEE) // 2, book[2][2])]
            offset = int(arm == 'distinct')
            key = book[i + 1] if offset else book[0]
            rows.append(signed_payment(client, fund_id, 2 * i + offset, key, payouts, 70 if i == 0 else 71))
        blocks[arm] = sibling(parent, header['time'] + 1, int(header['bits'], 16), book[1][2], rows)
    ancestors = [bytes.fromhex(client.call('getblock', h, 0)) for h in hashes + [parent]]
    return ancestors, blocks


def process_clock(pid):
    clock_id = ctypes.c_int()
    lookup = ctypes.CDLL(None).clock_getcpuclockid
    lookup.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_int)]
    lookup.restype = ctypes.c_int
    require(lookup(pid, ctypes.byref(clock_id)) == 0, 'Core process CPU clock unavailable')
    return clock_id.value


def trial(directory, binary, raw, parent, arm, pair):
    with node(directory, binary) as client:
        require(client.call('getbestblockhash') == parent and not client.call('getrawmempool'), 'unexpected initial node state')
        affinity = sorted(os.sched_getaffinity(client.process.pid))
        require(len(affinity) == 1, 'Core must inherit single-CPU affinity')
        expected = block_id(raw)
        payload = raw.hex()
        clock_id = process_clock(client.process.pid)
        start = time.perf_counter_ns()
        cpu = time.clock_gettime_ns(clock_id)
        answer = client.call('submitblock', payload)
        cpu_ns = time.clock_gettime_ns(clock_id) - cpu
        elapsed_ns = time.perf_counter_ns() - start
        require(answer is None and client.call('getbestblockhash') == expected, 'sibling did not become tip')
        decoded = client.call('getblock', expected, 1)
        require(decoded['height'] == 103 and decoded['weight'] == WEIGHT and len(decoded['tx']) == COUNT + 1 and decoded['size'] == len(raw), 'Core block shape mismatch')
        require(bytes.fromhex(client.call('getblock', expected, 0)) == raw, 'block byte replay mismatch')
        require(cpu_ns > 0 and elapsed_ns > 0, 'invalid timing interval')
        return {'arm': arm, 'pair': pair, 'block': expected, 'weight_WU': decoded['weight'], 'serialized_B': len(raw), 'core_process_cpu_ns': cpu_ns, 'rpc_elapsed_ns': elapsed_ns, 'logical_cpu': affinity[0]}


def encode(raw):
    return base64.b64encode(zlib.compress(raw)).decode()


def decode(record):
    return zlib.decompress(base64.b64decode(record, validate=True))


def run(replay):
    binary = shutil.which('bitcoind')
    require(binary is not None, 'bitcoind missing from PATH')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory(prefix='sitoshi-funding-keys-') as tmp:
        root = Path(tmp)
        if replay:
            archived = json.loads(DATA.read_text())
            require(archived['schema'] == 1, 'unrecognized dataset')
            ancestors = [decode(x) for x in archived['common_chain_zlib_base64']]
            blocks = {arm: decode(archived['sibling_zlib_base64'][arm]) for arm in ARMS}
            for arm in ARMS:
                require(block_id(blocks[arm]) == archived['block_hash'][arm], 'archived sibling identity mismatch')
        else:
            with node(root / 'builder', binary) as builder:
                ancestors, blocks = build_fixture(builder)
        require(len(ancestors) == 102 and blocks['shared'] != blocks['distinct'], 'invalid fixture pair')
        parent = block_id(ancestors[-1])
        base = root / 'parent'
        with node(base, binary) as client:
            version = client.call('getnetworkinfo')['subversion']
            for raw in ancestors:
                require(client.call('submitblock', raw.hex()) is None, 'common-chain replay failed')
            require(client.call('getbestblockhash') == parent, 'common parent mismatch')
        samples = []
        ratios = []
        for pair in range(1 if replay else 4):
            times = {}
            for arm in (ARMS if pair % 2 == 0 else ARMS[::-1]):
                with tempfile.TemporaryDirectory(dir=root) as dest:
                    fresh = Path(dest) / 'node'
                    shutil.copytree(base, fresh)
                    row = trial(fresh, binary, blocks[arm], parent, arm, pair + 1)
                    samples.append(row)
                    times[arm] = row['core_process_cpu_ns']
            ratios.append(times['distinct'] / times['shared'])
        if replay:
            print(json.dumps({'status': 'archive_replayed', 'core': version, 'parent': parent, 'accepted': [row['block'] for row in samples]}))
            return
        medians = {arm: statistics.median(row['core_process_cpu_ns'] for row in samples if row['arm'] == arm) for arm in ARMS}
        model = next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), platform.machine())
        result = {'schema': 1, 'core': version, 'binary_sha256': hashlib.sha256(Path(binary).read_bytes()).hexdigest(), 'kernel': platform.release(), 'cpu_model': model, 'logical_cpu': cpu, 'script_check_par': 1, 'parent': parent, 'funding_key_counts': {'shared': 1, 'distinct': COUNT}, 'payment_output_counts': {'1': 504, '2': 143}, 'sig_bytes_including_sighash': {'70': 1, '71': 646}, 'block_hash': {arm: block_id(raw) for arm, raw in blocks.items()}, 'samples': samples, 'median_core_process_cpu_ns': medians, 'paired_distinct_over_shared': ratios, 'median_paired_ratio': statistics.median(ratios), 'common_chain_zlib_base64': [encode(raw) for raw in ancestors], 'sibling_zlib_base64': {arm: encode(raw) for arm, raw in blocks.items()}, 'scope': 'Fresh Core processes on cloned chainstate with empty mempools. OS page cache may be warm. CPU covers the submitblock RPC interval. Outpoints, signatures, witness keys, occasional inactive locktimes and block commitments differ. The ratio compares two honest funding patterns. No community candidate was measured.'}
        DATA.parent.mkdir(exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False) as handle:
            json.dump(result, handle, indent=2)
            handle.write('\n')
            temp_name = handle.name
        os.replace(temp_name, DATA)
        print(json.dumps({'status': 'paired_controls_verified', 'dataset': str(DATA), 'weight_WU': WEIGHT, 'median_core_process_cpu_ns': medians, 'paired_distinct_over_shared': ratios}))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    run(parser.parse_args().replay)
