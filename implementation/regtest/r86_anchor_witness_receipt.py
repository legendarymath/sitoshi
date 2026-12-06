"""Measure BIP141 witness inclusion receipts for the frozen R8.6 restore rule.

Experimental receipt encoding, little endian: transaction count (u32), anchor
position (u32), coinbase length (u32), full coinbase, coinbase txid siblings,
anchor wtxid siblings, seven 80-byte headers. Each path has ceil(log2(count))
hashes. The signer supplies its expected wtxid and a known predecessor hash.
The fixture uses Bitcoin Core's validated active chain. This test does not
establish chain freshness, fork choice, lineage uniqueness or PQ authorization.
"""
import base64
import hashlib
import json
import os
import platform
import shutil
import socket
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'r86_anchor_witness_receipt.json'
PANELS = (1, 4, 8, 16)
HEADERS = 7
REPEATS = 24
ROUNDS = 7
COMMIT = bytes.fromhex('6a24aa21a9ed')
REGTEST_BITS = 0x207fffff
REGTEST_TARGET = 0x7fffff << (8 * (0x20 - 3))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def internal(display_hash):
    value = bytes.fromhex(display_hash)[::-1]
    require(len(value) == 32, 'hash length')
    return value


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, size):
        end = self.pos + size
        require(0 <= size and end <= len(self.data), 'truncated field')
        value = self.data[self.pos:end]
        self.pos = end
        return value

    def compact(self):
        first = self.take(1)[0]
        if first < 253:
            return first
        size, floor = {253: (2, 253), 254: (4, 65536), 255: (8, 2**32)}[first]
        value = int.from_bytes(self.take(size), 'little')
        require(value >= floor, 'noncanonical CompactSize')
        return value

    def done(self):
        require(self.pos == len(self.data), 'trailing data')


def coinbase_fields(raw):
    r = Reader(raw)
    version = r.take(4)
    require(r.take(2) == b'\x00\x01', 'coinbase witness framing')
    body = r.pos
    require(r.compact() == 1, 'coinbase input count')
    require(r.take(36) == bytes(32) + b'\xff' * 4, 'coinbase prevout')
    r.take(r.compact())
    r.take(4)
    outputs = r.compact()
    require(outputs <= len(raw) // 9, 'coinbase output count')
    commitment = None
    for _ in range(outputs):
        r.take(8)
        script = r.take(r.compact())
        if len(script) >= 38 and script.startswith(COMMIT):
            commitment = script[6:38]
    end_body = r.pos
    require(commitment is not None, 'missing witness commitment')
    require(r.compact() == 1 and r.compact() == 32, 'coinbase reserved value')
    reserved = r.take(32)
    locktime = r.take(4)
    r.done()
    return digest(version + raw[body:end_body] + locktime), commitment, reserved


def merkle_levels(leaves):
    levels = [list(leaves)]
    while len(levels[-1]) > 1:
        level = levels[-1]
        even = level + level[-1:] if len(level) % 2 else level
        levels.append([digest(even[i] + even[i + 1]) for i in range(0, len(even), 2)])
    return levels


def path_bytes(levels, index):
    path = []
    for level in levels[:-1]:
        other = index ^ 1
        path.append(level[other] if other < len(level) else level[index])
        index //= 2
    return b''.join(path)


def read_root(reader, current, index, width):
    while width > 1:
        sibling = reader.take(32)
        if (index ^ 1) >= width:
            require(current == sibling, 'odd leaf duplication')
        else:
            require(current != sibling, 'ambiguous duplicate pair')
        pair = sibling + current if index & 1 else current + sibling
        current = digest(pair)
        index //= 2
        width = (width + 1) // 2
    return current


def verify(receipt, expected_wtxid, predecessor):
    require(len(expected_wtxid) == len(predecessor) == 32, 'signer inputs')
    r = Reader(receipt)
    count, index, cb_size = struct.unpack('<III', r.take(12))
    require(0 < index < count <= 4_000_000, 'anchor position')
    cb_txid, commitment, reserved = coinbase_fields(r.take(cb_size))
    tx_root = read_root(r, cb_txid, 0, count)
    witness_root = read_root(r, expected_wtxid, index, count)
    require(digest(witness_root + reserved) == commitment, 'witness commitment mismatch')
    previous = predecessor
    for i in range(HEADERS):
        header = r.take(80)
        require(header[4:36] == previous, 'disconnected headers')
        if i == 0:
            require(header[36:68] == tx_root, 'coinbase inclusion mismatch')
        require(int.from_bytes(header[72:76], 'little') == REGTEST_BITS, 'regtest bits')
        previous = digest(header)
        require(int.from_bytes(previous, 'little') <= REGTEST_TARGET, 'regtest PoW')
    r.done()
    return index, previous


class Node:
    def __init__(self, directory):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            self.port = sock.getsockname()[1]
        binary = shutil.which('bitcoind')
        require(binary is not None, 'bitcoind missing from PATH')
        self.cookie = directory / 'regtest' / '.cookie'
        self.proc = subprocess.Popen([binary, '-regtest', '-datadir=' + str(directory),
            '-rpcport=' + str(self.port), '-listen=0', '-networkactive=0', '-dnsseed=0',
            '-fallbackfee=0.0001', '-printtoconsole=0'], stdout=subprocess.DEVNULL)

    def rpc(self, method, *params, wallet=False):
        endpoint = '/wallet/bench' if wallet else '/'
        body = json.dumps({'id': 'r86', 'method': method, 'params': params}).encode()
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        request = Request(f'http://127.0.0.1:{self.port}{endpoint}', data=body,
                          headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(request, timeout=60) as response:
                obj = json.load(response)
        except HTTPError as exc:
            raise RuntimeError(f'{method} HTTP {exc.code}: {exc.read().decode()}') from exc
        if obj.get('error'):
            raise RuntimeError(f'{method}: {obj["error"]}')
        return obj['result']

    def ready(self):
        deadline = time.monotonic() + 45
        while self.proc.poll() is None and time.monotonic() < deadline:
            try:
                require(self.rpc('getblockchaininfo')['chain'] == 'regtest', 'unexpected chain')
                return
            except (FileNotFoundError, URLError, RuntimeError):
                time.sleep(0.15)
        raise RuntimeError('private regtest node did not become ready')

    def close(self):
        if self.proc.poll() is None:
            self.proc.terminate()
            try:
                self.proc.wait(timeout=30)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait()


def rejected(receipt, wanted, prev):
    try:
        verify(receipt, wanted, prev)
    except ValueError:
        return True
    return False


def flip(data, offset):
    changed = bytearray(data)
    changed[offset] ^= 1
    return bytes(changed)


def check_row(panel, row):
    receipt = bytes.fromhex(row['receipt_hex'])
    expected = internal(row['wtxid'])
    prev = internal(panel['predecessor'])
    require(row['txid'] != row['wtxid'], 'fixture lacks witness')
    require(verify(receipt, expected, prev) == (row['position'], internal(panel['tip'])), 'receipt replay')
    cb_size = int.from_bytes(receipt[8:12], 'little')
    cb_end = 12 + cb_size
    # The last 36 bytes of this parsed coinbase are reserved value and locktime.
    second_header_prev = len(receipt) - HEADERS * 80 + 80 + 4
    require(rejected(receipt, internal(row['txid']), prev), 'txid accepted as wtxid')
    require(rejected(receipt, flip(expected, 0), prev), 'changed wtxid accepted')
    require(rejected(flip(receipt, cb_end - 36), expected, prev), 'changed reserved value accepted')
    require(rejected(flip(receipt, second_header_prev), expected, prev), 'broken header link accepted')
    require(rejected(receipt[:-1], expected, prev), 'truncation accepted')
    require(rejected(receipt + b'\x00', expected, prev), 'trailing byte accepted')
    require(len(receipt) == row['receipt_bytes'], 'receipt length')
    require(len(receipt) == sum(panel['receipt_component_bytes'].values()), 'component accounting')


def measure(node, mine_address, payments):
    txids = set()
    for _ in range(payments):
        address = node.rpc('getnewaddress', '', 'bech32', wallet=True)
        txids.add(node.rpc('sendtoaddress', address, 0.01, wallet=True))
    chain = node.rpc('generatetoaddress', HEADERS, mine_address)
    block = node.rpc('getblock', chain[0], 2)
    txs = block['tx']
    require(len(txs) == payments + 1 and {tx['txid'] for tx in txs[1:]} == txids, 'mined fixture mismatch')
    cb = bytes.fromhex(node.rpc('getrawtransaction', txs[0]['txid'], False, chain[0]))
    headers = b''.join(bytes.fromhex(node.rpc('getblockheader', h, False)) for h in chain)
    prev = internal(block['previousblockhash'])
    tx_tree = merkle_levels([internal(tx['txid']) for tx in txs])
    witness_tree = merkle_levels([bytes(32)] + [internal(tx['hash']) for tx in txs[1:]])
    require(tx_tree[-1][0] == internal(block['merkleroot']), 'Core txid root mismatch')
    cb_path = path_bytes(tx_tree, 0)
    block_raw = bytes.fromhex(node.rpc('getblock', chain[0], 0))
    require(block_raw[:80] == headers[:80] and len(block_raw) == block['size'], 'Core block serialization')
    panel = {'payments': payments, 'predecessor': block['previousblockhash'], 'tip': chain[-1],
             'inclusion_height': block['height'], 'inclusion_block': chain[0], 'inclusion_block_bytes': len(block_raw),
             'full_block_plus_successor_headers_bytes': len(block_raw) + len(headers[80:]),
             'receipt_component_bytes': {'framing': 12, 'coinbase': len(cb), 'txid_path': len(cb_path),
                                         'witness_path': len(cb_path), 'headers': len(headers)}, 'receipts': []}
    for index, tx in enumerate(txs[1:], 1):
        receipt = (struct.pack('<III', len(txs), index, len(cb)) + cb + cb_path
                   + path_bytes(witness_tree, index) + headers)
        expected = internal(tx['hash'])
        row = {'position': index, 'txid': tx['txid'], 'wtxid': tx['hash'],
               'receipt_hex': receipt.hex(), 'receipt_bytes': len(receipt)}
        check_row(panel, row)
        samples = []
        for _ in range(ROUNDS):
            start = time.thread_time_ns()
            for _ in range(REPEATS):
                verify(receipt, expected, prev)
            samples.append(time.thread_time_ns() - start)
        row['round_thread_ns'] = samples
        row['median_verify_us'] = statistics.median(samples) / REPEATS / 1000
        panel['receipts'].append(row)
    return panel


def replay(report):
    require([p['payments'] for p in report['panels']] == list(PANELS), 'missing panel')
    for panel in report['panels']:
        rows = panel['receipts']
        require([r['position'] for r in rows] == list(range(1, panel['payments'] + 1)), 'missing position')
        require(len({r['wtxid'] for r in rows}) == len(rows), 'duplicate anchor fixture')
        require(panel['full_block_plus_successor_headers_bytes'] == panel['inclusion_block_bytes'] + 80 * (HEADERS - 1), 'full-block accounting')
        for row in rows:
            check_row(panel, row)
            times = row['round_thread_ns']
            require(len(times) == ROUNDS and min(times) > 0, 'incomplete timing series')
            require(row['median_verify_us'] == statistics.median(times) / REPEATS / 1000, 'timing summary')


def main():
    if sys.argv[1:] == ['--replay']:
        replay(json.loads(DATA.read_text()))
        print(json.dumps({'status': 'PASS', 'offline_replay': str(DATA.relative_to(ROOT))}))
        return
    require(len(sys.argv) == 1, 'usage: r86_anchor_witness_receipt.py [--replay]')
    with tempfile.TemporaryDirectory(prefix='sitoshi-r86-') as tmp:
        node = Node(Path(tmp))
        try:
            node.ready()
            cpu = min(os.sched_getaffinity(0))
            os.sched_setaffinity(0, {cpu})
            node.rpc('createwallet', 'bench')
            mining = node.rpc('getnewaddress', '', 'bech32', wallet=True)
            node.rpc('generatetoaddress', 110, mining)
            report = {'schema': 1, 'core': node.rpc('getnetworkinfo')['subversion'],
                      'cpu': cpu, 'platform': platform.platform(), 'python': platform.python_version(),
                      'rounds': ROUNDS, 'verifications_per_round': REPEATS,
                      'scope': 'Pinned Python receipt verification on regtest with known predecessor and expected wtxid. Warm memory. Excludes RPC, wallet signing and chain selection.',
                      'panels': [measure(node, mining, n) for n in PANELS]}
        finally:
            node.close()
    replay(report)
    DATA.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, prefix=DATA.stem, suffix='.tmp', delete=False) as f:
        path = Path(f.name)
        try:
            json.dump(report, f, indent=2, allow_nan=False)
            f.write('\n')
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            path.unlink(missing_ok=True)
            raise
    try:
        replay(json.loads(path.read_text()))
        path.replace(DATA)
    finally:
        path.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATA.relative_to(ROOT)), 'core': report['core'],
          'panels': [{'payments': p['payments'], 'receipt_bytes': p['receipts'][0]['receipt_bytes'],
                      'full_block_plus_successor_headers_bytes': p['full_block_plus_successor_headers_bytes'],
                      'median_of_per_position_verify_us': statistics.median(r['median_verify_us'] for r in p['receipts'])}
                     for p in report['panels']]}))


if __name__ == '__main__':
    main()
