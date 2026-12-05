"""Measure binary transport for identifying several mined witness encodings.

The wallet already holds candidate signed transactions in block-position order.
Its validating node supplies the accepted block hash and transaction count.
The receipt carries the 80-byte header, a uint16-length-prefixed coinbase,
its txid branch, a uint16 selection count, uint16 positions, and the missing
witness-tree hashes in bottom-up, left-to-right order. Integers are LE. This
fixture format measures membership evidence for the selected transactions.
"""
import base64
import hashlib
import io
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_shared_mined_witness_proof.json'
ZERO = bytes(32)
COMMITMENT = bytes.fromhex('6a24aa21a9ed')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def hash256(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def read(stream, count):
    data = stream.read(count)
    require(len(data) == count, 'truncated receipt or transaction')
    return data


def small(stream):
    return int.from_bytes(read(stream, 2), 'little')


def u16(value):
    return struct.pack('<H', value)


def compact(stream):
    first = read(stream, 1)[0]
    if first < 253:
        return first
    width = {253: 2, 254: 4, 255: 8}[first]
    value = int.from_bytes(read(stream, width), 'little')
    require(value >= {2: 253, 4: 65536, 8: 1 << 32}[width], 'nonminimal CompactSize')
    return value


def coinbase_fields(raw):
    stream = io.BytesIO(raw)
    version = read(stream, 4)
    require(read(stream, 2) == b'\x00\x01', 'coinbase witness flag')
    start = stream.tell()
    require(compact(stream) == 1, 'coinbase input count')
    require(read(stream, 36) == ZERO + b'\xff' * 4, 'coinbase outpoint')
    read(stream, compact(stream))
    read(stream, 4)
    commitment = None
    for _ in range(compact(stream)):
        read(stream, 8)
        script = read(stream, compact(stream))
        if len(script) >= 38 and script.startswith(COMMITMENT):
            commitment = script[6:38]
    end = stream.tell()
    require(commitment is not None, 'missing witness commitment')
    require(compact(stream) == 1 and compact(stream) == 32, 'coinbase reserved value')
    reserved = read(stream, 32)
    locktime = read(stream, 4)
    require(not stream.read(1), 'trailing coinbase data')
    return hash256(version + raw[start:end] + locktime), reserved, commitment


def levels(leaves):
    tree = [leaves]
    while len(tree[-1]) > 1:
        row = tree[-1]
        tree.append([hash256(row[i] + row[min(i + 1, len(row) - 1)]) for i in range(0, len(row), 2)])
    return tree


def rebuild(width, known, missing):
    depth = 0
    while width > 1:
        parents = {}
        for parent in sorted({pos // 2 for pos in known}):
            left = 2 * parent
            right = left + 1
            a = known[left] if left in known else missing(depth, left)
            b = a if right == width else (known[right] if right in known else missing(depth, right))
            parents[parent] = hash256(a + b)
        known = parents
        width = (width + 1) // 2
        depth += 1
    return known[0]


def branch(tree, positions):
    siblings = bytearray()

    def supply(depth, pos):
        value = tree[depth][pos]
        siblings.extend(value)
        return value

    row = tree[0]
    root = rebuild(len(row), {pos: row[pos] for pos in positions}, supply)
    require(root == tree[-1][0], 'generated branch root')
    return bytes(siblings)


def receipt(context, witness_tree, positions):
    return context + u16(len(positions)) + b''.join(map(u16, positions)) + branch(witness_tree, positions)


def verify(blob, block_hash, tx_count, signed):
    stream = io.BytesIO(blob)
    header = read(stream, 80)
    require(hash256(header)[::-1].hex() == block_hash, 'block hash')
    coinbase_id, reserved, commitment = coinbase_fields(read(stream, small(stream)))

    def sibling(depth, pos):
        return read(stream, 32)

    require(rebuild(tx_count, {0: coinbase_id}, sibling) == header[36:68], 'coinbase inclusion')
    count = small(stream)
    require(0 < count == len(signed) < tx_count, 'selection count')
    positions = [small(stream) for _ in range(count)]
    require(positions == sorted(set(positions)) and 0 < positions[0] and positions[-1] < tx_count, 'positions')
    known = dict(zip(positions, map(hash256, signed)))
    witness_root = rebuild(tx_count, known, sibling)
    require(hash256(witness_root + reserved) == commitment, 'witness commitment')
    require(not stream.read(1), 'trailing receipt data')


def must_reject(blob, block_hash, tx_count, signed, reason):
    try:
        verify(blob, block_hash, tx_count, signed)
    except ValueError as exc:
        require(str(exc) == reason, f'expected {reason}, got {exc}')
        return
    raise ValueError(f'accepted negative control for {reason}')


@contextmanager
def node():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        binary = next((str(p) for p in (Path('/opt/bitcoin/bin/bitcoind'), Path('/usr/local/bin/bitcoind')) if p.is_file()), None)
    require(binary, 'bitcoind missing from PATH; set BITCOIND')
    with tempfile.TemporaryDirectory(prefix='sitoshi-witness-batch-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = [binary, '-regtest', '-server', '-listen=0', '-connect=0', '-discover=0', '-dnsseed=0', f'-datadir={directory}', f'-rpcport={port}']
        proc = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        cookie = Path(directory) / 'regtest/.cookie'

        def rpc(method, *params, wallet=False):
            auth = base64.b64encode(cookie.read_bytes().strip()).decode()
            path = '/wallet/bench' if wallet else '/'
            body = json.dumps({'id': 1, 'method': method, 'params': params}).encode()
            req = Request(f'http://127.0.0.1:{port}{path}', body, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            try:
                with urlopen(req, timeout=60) as response:
                    result = json.loads(response.read(), parse_float=Decimal)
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
            rpc('createwallet', 'bench')
            yield rpc
        finally:
            if proc.poll() is None:
                proc.terminate()
            try:
                proc.wait(timeout=20)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()


def make_block(rpc, coins, address):
    variants = {}
    for index, coin in enumerate(coins):
        prevout = {'txid': coin['txid'], 'vout': coin['vout']}
        amount = format(coin['amount'] - Decimal('0.0001'), '.8f')
        unsigned = rpc('createrawtransaction', [prevout], [{address: amount}])
        copies = []
        decoded = []
        for mode in ('DEFAULT', 'ALL'):
            result = rpc('signrawtransactionwithwallet', unsigned, [], mode, wallet=True)
            require(result['complete'], 'incomplete funding signature')
            copies.append(bytes.fromhex(result['hex']))
            decoded.append(rpc('decoderawtransaction', result['hex']))
        require(decoded[0]['txid'] == decoded[1]['txid'] and decoded[0]['hash'] != decoded[1]['hash'], 'same-txid witness fixture')
        mined = index % 2
        txid = rpc('sendrawtransaction', copies[mined].hex())
        require(txid == decoded[mined]['txid'], 'broadcast txid')
        variants[txid] = (copies[mined], copies[1 - mined])
    block_hash = rpc('generatetoaddress', 1, address)[0]
    return block_hash, variants


def measure(rpc, block_hash, variants):
    block = rpc('getblock', block_hash, 2)
    raw = bytes.fromhex(rpc('getblock', block_hash, 0))
    txs = block['tx']
    deposits = len(variants)
    require(len(txs) == deposits + 1 and {tx['txid'] for tx in txs[1:]} == set(variants), 'mined fixture membership')
    coinbase = bytes.fromhex(rpc('getrawtransaction', txs[0]['txid'], False, block_hash))
    tx_tree = levels([bytes.fromhex(tx['txid'])[::-1] for tx in txs])
    witness_tree = levels([ZERO] + [bytes.fromhex(tx['hash'])[::-1] for tx in txs[1:]])
    cb_id, reserved, commitment = coinbase_fields(coinbase)
    require(cb_id == tx_tree[0][0] and tx_tree[-1][0] == raw[36:68], 'Core txid tree')
    require(hash256(witness_tree[-1][0] + reserved) == commitment, 'Core witness tree')
    signed = {i: variants[tx['txid']] for i, tx in enumerate(txs) if i}
    context = raw[:80] + u16(len(coinbase)) + coinbase + branch(tx_tree, [0])
    singles = {}
    for pos, (held, alternate) in signed.items():
        proof = receipt(context, witness_tree, [pos])
        verify(proof, block_hash, len(txs), [held])
        must_reject(proof, block_hash, len(txs), [alternate], 'witness commitment')
        singles[pos] = len(proof)
    rows = []
    for count in (1, 2, 4, 8, 16, deposits):
        adjacent = list(range(1, 1 + count))
        spread = [1 + i * (deposits - 1) // (count - 1) for i in range(count)] if count > 1 else [deposits]
        layouts = [('adjacent', adjacent)]
        if spread != adjacent:
            layouts.append(('dispersed' if count > 1 else 'last', spread))
        for layout, positions in layouts:
            held = [signed[pos][0] for pos in positions]
            blob = receipt(context, witness_tree, positions)
            verify(blob, block_hash, len(txs), held)
            changed = held.copy()
            changed[-1] = signed[positions[-1]][1]
            must_reject(blob, block_hash, len(txs), changed, 'witness commitment')
            must_reject(blob + b'\x00', block_hash, len(txs), held, 'trailing receipt data')
            must_reject(blob[:-1], block_hash, len(txs), held, 'truncated receipt or transaction')
            separate = sum(singles[pos] for pos in positions)
            require((len(blob) == separate) if count == 1 else (len(blob) < separate), 'receipt size self-check')
            rows.append({'layout': layout, 'selected': count, 'block_positions': positions, 'separate_receipts_bytes': separate, 'shared_receipt_bytes': len(blob), 'shared_witness_sibling_hashes': (len(blob) - len(context) - 2 - 2 * count) // 32, 'saved_bytes': separate - len(blob), 'raw_block_bytes': len(raw)})
    return {'block_hash': block_hash, 'deposits': deposits, 'common_header_coinbase_and_branch_bytes': len(context), 'single_receipt_bytes_by_position': singles, 'rows': rows}


def main():
    with node() as rpc:
        core = rpc('getnetworkinfo')['subversion']
        address = rpc('getnewaddress', '', 'bech32m', wallet=True)
        rpc('generatetoaddress', 166, address)
        coins = rpc('listunspent', 101, wallet=True)
        require(len(coins) >= 63, 'insufficient mature independent inputs')
        blocks = []
        for subset in (coins[:31], coins[31:63]):
            block_hash, variants = make_block(rpc, subset, address)
            blocks.append(measure(rpc, block_hash, variants))
    dataset = {'result': 'PASS', 'core': core, 'schema': 'sitoshi/shared-mined-witness-proof/1', 'verify_cmd': 'python3 implementation/regtest/sweep_shared_mined_witness_proof.py', 'scope': 'Binary evidence bytes. Candidate signed transactions, accepted block hash and block transaction count are already available. RPC framing excluded. Separate and shared receipts use the same encoding.', 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'blocks': blocks}
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as tmp:
        temp_path = Path(tmp.name)
        try:
            json.dump(dataset, tmp, indent=2)
            tmp.write('\n')
        except BaseException:
            temp_path.unlink(missing_ok=True)
            raise
    try:
        os.replace(temp_path, DATASET)
    finally:
        temp_path.unlink(missing_ok=True)
    endpoints = [block['rows'][-1] for block in blocks]
    print(json.dumps({'result': 'PASS', 'core': core, 'dataset': str(DATASET.relative_to(ROOT)), 'all_deposits': [{key: row[key] for key in ('selected', 'separate_receipts_bytes', 'shared_receipt_bytes', 'raw_block_bytes')} for row in endpoints]}))


if __name__ == '__main__':
    main()
