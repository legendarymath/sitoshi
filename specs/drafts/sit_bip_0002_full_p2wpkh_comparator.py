"""SIT-BIP-0002 R6.5 proposed full-block calibration fixture, revision 1.

Use this rule to nominate an honest workload before collecting candidate times.
Heights 1..131 pay a public regtest funding key. At height 132, 32 separate
transactions each spend one mature coinbase into 512 equal P2WPKH outputs.
Payment j spends output j from each funding transaction, in funding-height
order. It sends half the available value after fees to each of two destinations,
with the odd satoshi going to the second. Pack in increasing j order. Stop at
the first actual signed payment that would exceed the BIP141 block ceiling.
Claim the subsidy and all included fees. The script makes no timing calls around
block validation. Signing and fixture generation belong outside a timing panel.

The optional bundle is a stream of uint32 little-endian lengths, each followed
by that many raw Bitcoin block bytes, heights 1 through 133 inclusive. For a
paired test, preload heights 1..132 only. Reserve block 133 for first acceptance
on a fresh validator. Pin the bundle digest before measuring any candidates.
All signing keys are public fixture constants. Only regtest is supported.
"""
import argparse
import base64
from contextlib import contextmanager
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from urllib.error import HTTPError
from urllib.request import Request, urlopen

LIMIT = 4_000_000
SUBSIDY = 5_000_000_000
ROWS = 32
COLUMNS = 512
FUNDING_HEIGHT = 132
PAYMENT_FEE = 8000
ZERO = bytes(32)
ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return sha(sha(data))


def u32(n):
    return struct.pack('<I', n)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + u32(n)


def field(data):
    return compact(len(data)) + data


def merkle(leaves):
    level = list(leaves)
    while len(level) > 1:
        if len(level) % 2:
            level.append(level[-1])
        level = [hash256(level[i] + level[i + 1]) for i in range(0, len(level), 2)]
    return level[0]


def regtest_wif(index):
    payload = b'\xef' + index.to_bytes(32, 'big') + b'\x01'
    value = int.from_bytes(payload + hash256(payload)[:4], 'big')
    digits = []
    while value:
        value, digit = divmod(value, 58)
        digits.append(ALPHABET[digit])
    return ''.join(reversed(digits))


@contextmanager
def daemon(binary):
    with tempfile.TemporaryDirectory() as directory:
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        log_path = Path(directory) / 'daemon.log'
        with log_path.open('wb') as log:
            process = subprocess.Popen([binary, '-datadir=' + directory, '-regtest', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-disablewallet', '-persistmempool=0', '-par=1', '-assumevalid=0', '-mocktime=1740000000', '-rpcbind=127.0.0.1', '-rpcport=' + str(port)], stdout=log, stderr=log)
            cookie = Path(directory) / 'regtest' / '.cookie'

            def rpc(method, *params):
                token = base64.b64encode(cookie.read_bytes().strip()).decode()
                payload = json.dumps(dict(jsonrpc='1.0', id='fixture', method=method, params=params)).encode()
                request = Request('http://127.0.0.1:' + str(port), data=payload, headers={'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'})
                try:
                    with urlopen(request, timeout=120) as response:
                        reply = json.load(response)
                except HTTPError as exc:
                    raise RuntimeError(method + ' ' + exc.read().decode(errors='replace')) from exc
                if reply['error']:
                    raise RuntimeError(str(reply['error']))
                return reply['result']

            try:
                for _ in range(300):
                    if process.poll() is not None:
                        raise RuntimeError(log_path.read_text(errors='replace')[-2000:])
                    try:
                        chain = rpc('getblockchaininfo')['chain']
                        break
                    except (OSError, RuntimeError):
                        time.sleep(0.1)
                else:
                    raise RuntimeError('regtest RPC did not start')
                require(chain == 'regtest' and rpc('getblockcount') == 0, 'fresh regtest required')
                yield rpc
            finally:
                if process.poll() is None:
                    try:
                        rpc('stop')
                    except (OSError, RuntimeError):
                        process.terminate()
                    try:
                        process.wait(timeout=20)
                    except subprocess.TimeoutExpired:
                        process.kill()
                        process.wait()


@dataclass(frozen=True)
class Tx:
    base: bytes
    raw: bytes

    @property
    def txid(self):
        return hash256(self.base)

    @property
    def wu(self):
        return 3 * len(self.base) + len(self.raw)


@dataclass(frozen=True)
class Coin:
    txid: bytes
    index: int
    amount: int
    script: bytes


def output(amount, script):
    return struct.pack('<Q', amount) + field(script)


def signed(rpc, coins, outputs, keys):
    inputs = []
    prevouts = []
    for coin in coins:
        inputs.append(coin.txid + u32(coin.index) + b'\x00' + u32(0xffffffff))
        whole, fraction = divmod(coin.amount, 100_000_000)
        prevouts.append(dict(txid=coin.txid[::-1].hex(), vout=coin.index, scriptPubKey=coin.script.hex(), amount=f'{whole}.{fraction:08d}'))
    base = u32(2) + compact(len(inputs)) + b''.join(inputs) + compact(len(outputs)) + b''.join(output(*item) for item in outputs) + u32(0)
    reply = rpc('signrawtransactionwithkey', base.hex(), keys, prevouts, 'ALL')
    require(reply['complete'], 'Core did not sign every input')
    return Tx(base, bytes.fromhex(reply['hex']))


def height_script(height):
    if height <= 16:
        return bytes([0x50 + height])
    encoded = height.to_bytes((height.bit_length() + 7) // 8, 'little')
    if encoded[-1] & 128:
        encoded += b'\x00'
    return field(encoded)


def coinbase(height, payout, fees, witness_root):
    script = height_script(height) + field(b'SIT-R65-H1')
    vin = b'\x01' + ZERO + u32(0xffffffff) + field(script) + u32(0xffffffff)
    commit = bytes.fromhex('6a24aa21a9ed') + hash256(witness_root + ZERO)
    body = vin + b'\x02' + output(SUBSIDY + fees, payout) + output(0, commit)
    return Tx(u32(2) + body + u32(0), u32(2) + b'\x00\x01' + body + b'\x01\x20' + ZERO + u32(0))


def block(height, parent, payout, transactions, fees):
    witness_root = merkle([ZERO] + [hash256(tx.raw) for tx in transactions])
    cb = coinbase(height, payout, fees, witness_root)
    all_txs = [cb, *transactions]
    header_prefix = u32(0x20000000) + parent + merkle(tx.txid for tx in all_txs) + u32(1_700_000_000 + height * 600) + u32(0x207fffff)
    target = 0x7fffff << (8 * (0x20 - 3))
    for nonce in range(2**32):
        header = header_prefix + u32(nonce)
        digest = hash256(header)
        if int.from_bytes(digest, 'little') <= target:
            count = compact(len(all_txs))
            weight = 4 * (80 + len(count)) + sum(tx.wu for tx in all_txs)
            return header + count + b''.join(tx.raw for tx in all_txs), digest, cb, weight
    raise RuntimeError('fixture header nonce range exhausted')


def build(rpc):
    keys = [regtest_wif(i) for i in range(1, ROWS + 4)]
    scripts = []
    for key in keys:
        desc = rpc('getdescriptorinfo', 'wpkh(' + key + ')')['descriptor']
        address, = rpc('deriveaddresses', desc)
        script = bytes.fromhex(rpc('validateaddress', address)['scriptPubKey'])
        require(len(script) == 22 and script[:2] == b'\x00\x14', 'expected native P2WPKH')
        scripts.append(script)
    require(len(set(scripts)) == len(keys), 'duplicate fixture script')
    parent = bytes.fromhex(rpc('getbestblockhash'))[::-1]
    blocks = []

    def accept(height, transactions, fees):
        nonlocal parent
        raw, digest, cb, weight = block(height, parent, scripts[0], transactions, fees)
        result = rpc('submitblock', raw.hex())
        require(result is None, 'submitblock rejected height ' + str(height) + ': ' + str(result))
        require(rpc('getbestblockhash') == digest[::-1].hex(), 'constructed block did not become tip')
        blocks.append(raw)
        parent = digest
        return cb, weight

    funding_coins = []
    for height in range(1, FUNDING_HEIGHT):
        cb, _ = accept(height, [], 0)
        if height <= ROWS:
            funding_coins.append(Coin(cb.txid, 0, SUBSIDY, scripts[0]))
    amount = (SUBSIDY - 32768) // COLUMNS
    funding = [signed(rpc, [coin], [(amount, scripts[r + 1])] * COLUMNS, [keys[0]]) for r, coin in enumerate(funding_coins)]
    accept(FUNDING_HEIGHT, funding, ROWS * (SUBSIDY - COLUMNS * amount))
    funding_ids = [tx.txid for tx in funding]
    parent_id = parent[::-1].hex()
    height = FUNDING_HEIGHT + 1
    fixed_wu = 4 * 80 + coinbase(height, scripts[0], 0, ZERO).wu
    available = ROWS * amount - PAYMENT_FEE
    destinations = [(available // 2, scripts[-2]), (available - available // 2, scripts[-1])]
    payments = []
    payment_wu = 0
    for j in range(COLUMNS):
        coins = [Coin(txid, j, amount, scripts[r + 1]) for r, txid in enumerate(funding_ids)]
        tx = signed(rpc, coins, destinations, keys[1:ROWS + 1])
        next_wu = fixed_wu + 4 * len(compact(len(payments) + 2)) + payment_wu + tx.wu
        if next_wu > LIMIT:
            first_excluded = tx
            break
        payments.append(tx)
        payment_wu += tx.wu
    else:
        raise ValueError('funding exhausted before the first non-fitting payment')
    require(bool(payments), 'empty payment panel')
    _, weight = accept(height, payments, len(payments) * PAYMENT_FEE)
    info = rpc('getblock', parent[::-1].hex(), 1)
    require(info['weight'] == weight <= LIMIT < next_wu, 'weight boundary mismatch')
    require(info['tx'][1:] == [tx.txid[::-1].hex() for tx in payments], 'accepted payment order mismatch')
    require(next_wu - weight == first_excluded.wu + 4 * (len(compact(len(payments) + 2)) - len(compact(len(payments) + 1))), 'excluded payment accounting mismatch')
    receipt = dict(parent=parent_id, block_id=info['hash'], full_block_sha256=sha(blocks[-1]).hex(), block_bytes=len(blocks[-1]), block_WU=weight, unused_WU=LIMIT-weight, payment_count=len(payments), signed_payment_inputs=len(payments)*ROWS, distinct_payment_input_keys=ROWS, first_excluded_txid=first_excluded.txid[::-1].hex(), first_excluded_wtxid=hash256(first_excluded.raw)[::-1].hex(), first_excluded_payment_WU=first_excluded.wu, WU_with_next_payment=next_wu, core_version=rpc('getnetworkinfo')['version'])
    return blocks, receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bundle', type=Path, help='create a new length-prefixed raw block stream')
    parser.add_argument('--expect-bundle-sha256', help='require the previously designated byte stream')
    args = parser.parse_args()
    binary = shutil.which(os.environ.get('BITCOIND', 'bitcoind'))
    require(binary is not None, 'bitcoind executable required')
    with daemon(binary) as first:
        blocks, receipt = build(first)
    with daemon(binary) as second:
        rebuilt, second_receipt = build(second)
    require(len(blocks) == FUNDING_HEIGHT + 1 and blocks == rebuilt and receipt == second_receipt, 'independent builds differ')
    frames = [u32(len(raw)) + raw for raw in blocks]
    stream = b''.join(frames)
    digest = sha(stream).hex()
    if args.expect_bundle_sha256 is not None:
        require(digest == args.expect_bundle_sha256, 'designated bundle digest mismatch')
    if args.bundle is not None:
        with args.bundle.open('xb') as out:
            out.write(stream)
    receipt.update(status='independent_builds_matched', profile='R65-full-P2WPKH-1', bundle_sha256=digest, parent_chain_stream_sha256=sha(b''.join(frames[:-1])).hex(), binary_sha256=sha(Path(binary).read_bytes()).hex(), scope='Stock regtest signed-payment fixture with recurring source and destination keys. Council designation, candidate acceptance and paired timings are separate gates.')
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
