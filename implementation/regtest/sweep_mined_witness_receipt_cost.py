"""Measure single-deposit evidence for a wallet that already holds the signed transaction.

Both proof formats include the block header. The wallet independently knows the
active header of a consensus-validated block. The custom receipt contains the
header, two little-endian uint32 values (leaf count and index), a CompactSize-
prefixed stripped coinbase, its 32-byte reserved value, a coinbase txid branch,
and a target wtxid branch. Tree shape determines both branch lengths. A missing
right sibling is derived locally. The leaf count is a shape hint. This receipt
is a wallet transport experiment and introduces no consensus or signer rule.
"""
import base64
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import statistics
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_mined_witness_receipt_cost.json'
VERIFY = 'python3 implementation/regtest/sweep_mined_witness_receipt_cost.py'
ZERO = bytes(32)
COMMITMENT = bytes.fromhex('6a24aa21a9ed')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def hash256(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def compact(value):
    if value < 253:
        return bytes([value])
    for tag, width in ((253, 2), (254, 4), (255, 8)):
        if value < 1 << (8 * width):
            return bytes([tag]) + value.to_bytes(width, 'little')
    raise ValueError('CompactSize overflow')


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, count):
        end = self.pos + count
        require(end <= len(self.data), 'truncated serialization')
        part = self.data[self.pos:end]
        self.pos = end
        return part

    def size(self):
        tag = self.take(1)[0]
        if tag < 253:
            return tag
        width = {253: 2, 254: 4, 255: 8}[tag]
        raw = self.take(width)
        value = int.from_bytes(raw, 'little')
        require(compact(value) == bytes([tag]) + raw, 'noncanonical CompactSize')
        return value

    def field(self):
        return self.take(self.size())

    def finish(self):
        require(self.pos == len(self.data), 'trailing data')


def coinbase_parts(raw, has_witness):
    reader = Reader(raw)
    version = reader.take(4)
    if has_witness:
        require(reader.take(2) == bytes([0, 1]), 'coinbase witness marker')
    start = reader.pos
    require(reader.size() == 1, 'coinbase input count')
    require(reader.take(36) == ZERO + bytes([255]) * 4, 'coinbase prevout')
    reader.field()
    reader.take(4)
    commitment = None
    for _ in range(reader.size()):
        reader.take(8)
        script = reader.field()
        if len(script) >= 38 and script.startswith(COMMITMENT):
            commitment = script[6:38]
    require(commitment is not None, 'missing witness commitment')
    body = raw[start:reader.pos]
    reserved = None
    if has_witness:
        require(reader.size() == 1, 'coinbase witness item count')
        reserved = reader.field()
        require(len(reserved) == 32, 'reserved value width')
    locktime = reader.take(4)
    reader.finish()
    return version + body + locktime, commitment, reserved


def branch(leaves, index):
    level = list(leaves)
    proof = bytearray()
    while len(level) > 1:
        sibling = index ^ 1
        if sibling < len(level):
            proof.extend(level[sibling])
        if len(level) % 2:
            level.append(level[-1])
        level = [hash256(level[i] + level[i + 1]) for i in range(0, len(level), 2)]
        index //= 2
    return bytes(proof)


def fold(reader, node, index, width):
    while width > 1:
        sibling = reader.take(32) if (index ^ 1) < width else node
        node = hash256(sibling + node if index & 1 else node + sibling)
        index //= 2
        width = (width + 1) // 2
    return node


def matches(receipt, signed_tx, active_hash):
    reader = Reader(receipt)
    header = reader.take(80)
    if hash256(header)[::-1].hex() != active_hash:
        return False
    count, index = struct.unpack('<II', reader.take(8))
    require(0 < index < count, 'target position')
    stripped, commitment, _ = coinbase_parts(reader.field(), False)
    reserved = reader.take(32)
    tx_root = fold(reader, hash256(stripped), 0, count)
    witness_root = fold(reader, hash256(signed_tx), index, count)
    reader.finish()
    return tx_root == header[36:68] and hash256(witness_root + reserved) == commitment


def refused(receipt, raw, block_hash):
    try:
        return not matches(receipt, raw, block_hash)
    except ValueError:
        return True


@contextmanager
def node():
    candidates = [os.environ.get('BITCOIND'), shutil.which('bitcoind'), '/usr/local/bin/bitcoind', '/opt/bitcoin/bin/bitcoind']
    for base in (Path('/opt'), Path('/workspace')):
        candidates.extend(sorted(base.glob('bitcoin*/bin/bitcoind')))
    binary = next((str(p) for p in candidates if p and os.access(p, os.X_OK) and Path(p).is_file()), None)
    require(binary, 'set BITCOIND to the Bitcoin Core daemon')
    with tempfile.TemporaryDirectory(prefix='sitoshi-witness-receipt-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = [binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-fallbackfee=0.0002', '-printtoconsole=0', f'-datadir={tmp}', f'-rpcport={port}']
        proc = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        cookie = Path(tmp) / 'regtest/.cookie'

        def rpc(method, *params):
            auth = base64.b64encode(cookie.read_bytes().strip()).decode()
            payload = json.dumps({'jsonrpc': '2.0', 'id': 1, 'method': method, 'params': params}).encode()
            req = Request(f'http://127.0.0.1:{port}/', data=payload, headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            try:
                with urlopen(req, timeout=60) as reply:
                    result = json.load(reply)
            except HTTPError as exc:
                raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
            if result.get('error'):
                raise RuntimeError(f'{method}: {result["error"]}')
            return result['result']

        try:
            deadline = time.monotonic() + 45
            while True:
                require(proc.poll() is None, 'bitcoind exited during startup')
                try:
                    rpc('getblockchaininfo')
                    break
                except (FileNotFoundError, URLError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            yield rpc
        finally:
            if proc.poll() is None:
                proc.terminate()
            try:
                proc.wait(timeout=20)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()


def fund_block(rpc, coins, address, miner):
    pairs = {}
    for i, coin in enumerate(coins):
        value = Decimal(str(coin['amount'])) - Decimal('0.00001000')
        prevout = {'txid': coin['txid'], 'vout': coin['vout']}
        template = rpc('createrawtransaction', [prevout], [{address: format(value, '.8f')}])
        signed = []
        identities = []
        for mode in ('DEFAULT', 'ALL'):
            result = rpc('signrawtransactionwithwallet', template, [], mode)
            require(result['complete'], 'wallet signature incomplete')
            wire = result['hex']
            require(rpc('testmempoolaccept', [wire])[0]['allowed'], 'fixture signature refused by Core')
            decoded = rpc('decoderawtransaction', wire)
            require(hash256(bytes.fromhex(wire))[::-1].hex() == decoded['hash'], 'Core wtxid differs')
            signed.append(bytes.fromhex(wire))
            identities.append((decoded['txid'], decoded['hash']))
        require(identities[0][0] == identities[1][0] and identities[0][1] != identities[1][1], 'expected one txid and two wtxids')
        mined, alternate = signed[i % 2], signed[1 - i % 2]
        txid = rpc('sendrawtransaction', mined.hex())
        require(txid == identities[0][0] and txid not in pairs, 'fixture txid')
        pairs[txid] = (mined, alternate)
    return rpc('generatetoaddress', 1, miner)[0], pairs


def measure(rpc, block_hash, pairs):
    block = rpc('getblock', block_hash, 2)
    txs = block['tx']
    require({t['txid'] for t in txs[1:]} == set(pairs) and len(txs) == len(pairs) + 1, 'unexpected block contents')
    header = bytes.fromhex(rpc('getblockheader', block_hash, False))
    txids = [bytes.fromhex(t['txid'])[::-1] for t in txs]
    wtxids = [ZERO] + [bytes.fromhex(t['hash'])[::-1] for t in txs[1:]]
    cb = bytes.fromhex(rpc('getrawtransaction', txs[0]['txid'], False, block_hash))
    stripped, _, reserved = coinbase_parts(cb, True)
    require(hash256(stripped) == txids[0], 'stripped coinbase txid differs from Core')
    block_bytes = len(bytes.fromhex(rpc('getblock', block_hash, 0)))
    require(block_bytes == block['size'], 'Core raw block size')
    common = compact(len(stripped)) + stripped + reserved + branch(txids, 0)
    rows, examples = [], []
    for index, tx in enumerate(txs[1:], 1):
        txid = tx['txid']
        raw, alternate = pairs[txid]
        require(hash256(raw) == wtxids[index], 'mined wtxid differs from submitted copy')
        core_proof = rpc('gettxoutproof', [txid], block_hash)
        require(rpc('verifytxoutproof', core_proof) == [txid], 'Core txid proof failed')
        receipt = header + struct.pack('<II', len(txs), index) + common + branch(wtxids, index)
        require(matches(receipt, raw, block_hash), 'receipt failed on mined copy')
        require(refused(receipt, alternate, block_hash), 'receipt matched alternate copy')
        require(refused(receipt[:-1], raw, block_hash) and refused(receipt + b'x', raw, block_hash), 'receipt framing')
        offset = 88 + len(compact(len(stripped))) + len(stripped)
        changed = bytearray(receipt)
        changed[offset] ^= 1
        require(refused(bytes(changed), raw, block_hash), 'reserved value binding')
        require(refused(receipt, raw, ZERO.hex()), 'active header binding')
        txid_size = len(bytes.fromhex(core_proof))
        rows.append({'index': index, 'txid': txid, 'signed_tx_bytes_held_by_wallet': len(raw), 'core_txid_proof_bytes': txid_size, 'witness_receipt_bytes': len(receipt), 'extra_bytes_over_core_proof': len(receipt) - txid_size})
        if index in (1, len(pairs)):
            examples.append({'index': index, 'receipt_hex': receipt.hex(), 'mined_tx_hex': raw.hex(), 'alternate_tx_hex': alternate.hex(), 'core_txid_proof_hex': core_proof})
    summary = {'deposits': len(rows), 'full_block_bytes': block_bytes}
    for key in ('core_txid_proof_bytes', 'witness_receipt_bytes', 'extra_bytes_over_core_proof'):
        values = [row[key] for row in rows]
        summary[key] = {'min': min(values), 'median': statistics.median(values), 'max': max(values)}
    return {'block_hash': block_hash, 'summary': summary, 'rows': rows, 'replay_examples': examples}


def main():
    with node() as rpc:
        core = rpc('getnetworkinfo')['subversion']
        rpc('createwallet', 'receipt')
        miner = rpc('getnewaddress', '', 'bech32m')
        address = rpc('getnewaddress', '', 'bech32m')
        rpc('generatetoaddress', 170, miner)
        coins = sorted(rpc('listunspent', 101), key=lambda c: (c['txid'], c['vout']))
        require(len(coins) >= 63, 'insufficient mature coinbases')
        blocks = []
        for group in (coins[:31], coins[31:63]):
            block_hash, pairs = fund_block(rpc, group, address, miner)
            blocks.append(measure(rpc, block_hash, pairs))
    require([b['summary']['deposits'] for b in blocks] == [31, 32], 'incomplete benchmark')
    report = {'schema': 'sitoshi/sweep-mined-witness-receipt-cost/1', 'result': 'PASS', 'core': core, 'verify_cmd': VERIFY, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'scope': 'Single-target binary sidecars including an 80-byte header. The wallet holds the candidate signed bytes and knows the active block hash. RPC hex and HTTP framing are excluded. Core proves txid membership. The witness receipt additionally binds the signed bytes. Full-block size is raw serialization.', 'blocks': blocks}
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, prefix=DATASET.stem + '.', suffix='.tmp', delete=False) as out:
        json.dump(report, out, indent=2, allow_nan=False)
        out.write('\n')
    os.replace(out.name, DATASET)
    print(json.dumps({'result': 'PASS', 'core': core, 'dataset': str(DATASET.relative_to(ROOT)), 'blocks': [b['summary'] for b in blocks]}))


if __name__ == '__main__':
    main()
