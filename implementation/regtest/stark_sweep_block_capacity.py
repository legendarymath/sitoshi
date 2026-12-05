"""Measure BIP141 capacity for the two published STARK sizes and 0102 controls.

Each transaction has two 34-byte outputs. A private regtest v2 witness program
carries opaque items. Core accounts for all bytes. The fixture performs no PQ
verification and makes no assumption about proof size beyond two inputs.
"""
import argparse
import base64
import hashlib
import json
import shutil
import socket
import struct
import subprocess
import tempfile
import time
import urllib.error
import urllib.request
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path

LIMIT = 4_000_000
DEPOSIT = 10_000
PROGRAM = b'\x52\x20' + hashlib.sha256(b'Sitoshi capacity fixture').digest()
CASES = (
    ('stark_one', 1, ((527844,),), None),
    ('stark_two', 2, ((578212,), ()), None),
    ('tree_one', 1, ((1312, 2420, 32),), 4322),
    ('tree_two', 2, ((1312, 2420, 33), ()), 4488),
)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def compact(x):
    if x < 253:
        return bytes([x])
    if x <= 65535:
        return b'\xfd' + struct.pack('<H', x)
    return b'\xfe' + struct.pack('<I', x)


def prefixed(value):
    return compact(len(value)) + value


def output(value, script):
    return struct.pack('<Q', value) + prefixed(script)


def inputs(txid, first, count):
    parent = bytes.fromhex(txid)[::-1]
    return compact(count) + b''.join(parent + struct.pack('<I', i) + b'\x00' + b'\xff' * 4 for i in range(first, first + count))


def txid(raw):
    return hashlib.sha256(hashlib.sha256(raw).digest()).digest()[::-1].hex()


VERSION = struct.pack('<I', 2)
LOCK = bytes(4)


def sweep(parent, first, n, witness):
    amount = n * DEPOSIT - 100
    body = inputs(parent, first, n) + compact(2) + output(amount // 2, PROGRAM) + output(amount - amount // 2, PROGRAM)
    stripped = VERSION + body + LOCK
    wire = VERSION + b'\x00\x01' + body + witness + LOCK
    return wire, txid(stripped), 3 * len(stripped) + len(wire)


@contextmanager
def node(datadir):
    binary = shutil.which('bitcoind')
    if not binary:
        binary = next((str(p) for p in sorted(Path('/workspace/sitoshi').glob('bitcoin*/bin/bitcoind')) if p.is_file()), None)
    check(binary, 'bitcoind executable unavailable')
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    proc = subprocess.Popen([binary, '-regtest', '-datadir=' + str(datadir), '-rpcport=' + str(port), '-rpcbind=127.0.0.1', '-listen=0', '-connect=0', '-dnsseed=0', '-disablewallet', '-printtoconsole=0'], stdout=subprocess.DEVNULL)
    cookie = datadir / 'regtest' / '.cookie'

    def rpc(method, *params):
        token = base64.b64encode(cookie.read_bytes().strip()).decode()
        data = json.dumps({'jsonrpc': '1.0', 'id': 'capacity', 'method': method, 'params': params}).encode()
        req = urllib.request.Request(f'http://127.0.0.1:{port}/', data, {'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'})
        try:
            with urllib.request.urlopen(req, timeout=90) as response:
                answer = json.load(response, parse_float=Decimal)
        except urllib.error.HTTPError as error:
            raise RuntimeError(f'{method}: {error.read(2048).decode(errors="replace")}') from error
        if answer.get('error'):
            raise RuntimeError(f'{method}: {answer["error"]}')
        return answer['result']

    try:
        deadline = time.monotonic() + 40
        while True:
            check(proc.poll() is None, 'private bitcoind exited during startup')
            try:
                rpc('getblockcount')
                break
            except (OSError, RuntimeError):
                if time.monotonic() >= deadline:
                    raise
                time.sleep(0.15)
        yield rpc
    finally:
        if proc.poll() is None:
            proc.terminate()
        try:
            proc.wait(timeout=15)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait()


def measure(rpc):
    desc = rpc('getdescriptorinfo', 'raw(51)')['descriptor']
    blocks = rpc('generatetodescriptor', 101, desc)
    coin = rpc('getblock', blocks[0], 2)['tx'][0]
    check(coin['vout'][0]['scriptPubKey']['hex'] == '51', 'funding coinbase script differs')
    source_sat = int(coin['vout'][0]['value'] * 100_000_000)
    prepared = []
    slots = 0
    for name, n, stacks, control in CASES:
        check(len(stacks) == n, 'one witness stack required per input')
        witness = b''.join(compact(len(stack)) + b''.join(prefixed(bytes(size)) for size in stack) for stack in stacks)
        _, _, weight = sweep('00' * 32, 0, n, witness)
        if control is not None:
            check(weight == control, f'{name}: differs from Turn 366 wire weight')
        prepared.append((name, n, stacks, witness, weight, slots))
        slots += n * (1 + LIMIT // weight)
    change = source_sat - DEPOSIT * slots - 1000
    check(change > 0, 'insufficient fixture funds')
    funding = VERSION + inputs(coin['txid'], 0, 1) + compact(slots + 1) + output(DEPOSIT, PROGRAM) * slots + output(change, b'\x51') + LOCK
    funded = rpc('generateblock', desc, [funding.hex()])['hash']
    parent = txid(funding)
    check(rpc('getblock', funded, 1)['tx'][1:] == [parent], 'funding transaction not mined')
    rows = {}
    for name, n, stacks, witness, weight, first in prepared:
        sample, sample_id, _ = sweep(parent, first, n, witness)
        decoded = rpc('decoderawtransaction', sample.hex(), True)
        check((decoded['weight'], decoded['txid']) == (weight, sample_id), f'{name}: Core decode disagrees')
        actual_stacks = tuple(tuple(len(bytes.fromhex(item)) for item in vin.get('txinwitness', [])) for vin in decoded['vin'])
        check(actual_stacks == stacks, f'{name}: witness framing differs')
        calibration_hash = rpc('generateblock', desc, [sample.hex()])['hash']
        calibration = rpc('getblock', calibration_hash, 1)
        check(calibration['tx'][1:] == [sample_id], f'{name}: unexpected calibration contents')
        fixed = calibration['weight'] - weight - 4 * len(compact(2))

        def block_weight(count):
            return fixed + 4 * len(compact(1 + count)) + count * weight

        count = (LIMIT - fixed) // weight
        while block_weight(count) > LIMIT:
            count -= 1
        check(count > 0, f'{name}: no transaction fits')
        raw_txs, ids = [], []
        for i in range(count):
            raw, identifier, actual_weight = sweep(parent, first + n * (i + 1), n, witness)
            check(actual_weight == weight, f'{name}: nonuniform transaction weight')
            raw_txs.append(raw.hex())
            ids.append(identifier)
        mined_hash = rpc('generateblock', desc, raw_txs)['hash']
        mined = rpc('getblock', mined_hash, 1)
        check(mined['tx'][1:] == ids, f'{name}: mined transaction list differs')
        check(mined['weight'] == block_weight(count), f'{name}: mined block overhead differs from calibration')
        check(mined['weight'] <= LIMIT < block_weight(count + 1), f'{name}: maximality check failed')
        rows[name] = {'inputs_per_tx': n, 'witness_item_lengths_by_input': stacks, 'tx_weight_wu': weight, 'tx_total_bytes': len(sample), 'transactions_mined': count, 'inputs_mined': n * count, 'block_weight_wu': mined['weight'], 'unused_wu': LIMIT - mined['weight'], 'weight_with_one_more_tx_wu': block_weight(count + 1), 'header_and_coinbase_wu': fixed, 'calibration_hash': calibration_hash, 'packed_block_hash': mined_hash}
    return {'schema': 'sitoshi/stark-sweep-block-capacity/1', 'core': rpc('getnetworkinfo')['subversion'], 'chain': rpc('getblockchaininfo')['chain'], 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'proof_size_source': 'Turn 241 serialized HORS/FRI proof lengths at n=1,2', 'control_source': 'Turn 366 SIT-BIP-0102 one-input singleton and two-input shared parent weights', 'scope': 'Homogeneous blocks with explicit miner inclusion, two 34-byte outputs per sweep and opaque future-version witnesses. STARK carrier includes one proof item and no extra statement or per-input data. Additional protocol fields would consume capacity. No PQ verification, security equivalence or relay-policy measurement.', 'cases': rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='sitoshi-capacity-') as directory:
        with node(Path(directory)) as rpc:
            report = measure(rpc)
    check(report['chain'] == 'regtest', 'unexpected chain')
    encoded = json.dumps(report, indent=2, sort_keys=True) + '\n'
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=args.output.parent, delete=False) as handle:
        staged = Path(handle.name)
        handle.write(encoded)
    try:
        check(json.loads(staged.read_text())['cases'] == json.loads(encoded)['cases'], 'dataset round-trip failed')
        staged.replace(args.output)
    finally:
        staged.unlink(missing_ok=True)
    print(encoded, end='')


if __name__ == '__main__':
    main()
