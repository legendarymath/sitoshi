"""Measure block-shared BIP141 witness receipts against individual receipts.

The restoring wallet supplies its archived signed transactions in receipt order.
The verifier can call only decoderawtransaction and verifytxoutproof on Core.
"""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import secrets
import shutil
import socket
import subprocess
import tempfile
import time
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


VERIFY = 'python3 implementation/regtest/hybrid_shared_mined_witness_receipt.py --output benchmarks/hybrid_shared_mined_witness_receipt.json'
MAGIC = b'SWR1'
ZERO = bytes(32)
COMMIT = bytes.fromhex('6a24aa21a9ed')


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def compact(n):
    if n < 253:
        return bytes([n])
    for marker, size in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * size):
            return bytes([marker]) + n.to_bytes(size, 'little')
    raise ValueError('CompactSize overflow')


def field(data):
    return compact(len(data)) + data


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, n):
        check(0 <= n <= len(self.data) - self.pos, 'truncated receipt')
        start = self.pos
        self.pos += n
        return self.data[start:self.pos]

    def number(self):
        marker = self.take(1)[0]
        if marker < 253:
            return marker
        raw = self.take({253: 2, 254: 4, 255: 8}[marker])
        value = int.from_bytes(raw, 'little')
        check(compact(value) == bytes([marker]) + raw, 'noncanonical CompactSize')
        return value

    def field(self):
        return self.take(self.number())


class RpcFailure(Exception):
    def __init__(self, error):
        self.code = error['code']
        super().__init__(error['message'])


class Core:
    def __init__(self, port, password):
        self.url = f'http://127.0.0.1:{port}'
        self.auth = 'Basic ' + base64.b64encode(('bench:' + password).encode()).decode()

    def call(self, method, *params, wallet=False):
        data = json.dumps({'jsonrpc': '1.0', 'id': 'bench', 'method': method, 'params': params}).encode()
        req = Request(self.url + ('/wallet/bench' if wallet else '/'), data, {'Authorization': self.auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=45) as response:
                result = json.load(response)
        except HTTPError as exc:
            with exc:
                result = json.load(exc)
        if result['error'] is not None:
            raise RpcFailure(result['error'])
        return result['result']

    def restore(self, method, *params):
        check(method in ('decoderawtransaction', 'verifytxoutproof'), 'unexpected restoration RPC')
        return self.call(method, *params)


def levels_for(leaves):
    levels = [leaves]
    while len(levels[-1]) > 1:
        row = levels[-1]
        levels.append([digest(row[i] + row[min(i + 1, len(row) - 1)]) for i in range(0, len(row), 2)])
    return levels


def witness_root(count, claims, missing):
    # Both writers and readers traverse the partial tree left to right. Only
    # omitted, existing subtrees consume a hash. BIP141 fixes leaf zero.
    def visit(height, index):
        lo = index << height
        hi = (index + 1) << height
        if not any(lo <= p < hi for p in claims):
            return ZERO if height == 0 and index == 0 else missing(height, index)
        if height == 0:
            return claims[index]
        left = visit(height - 1, 2 * index)
        right_start = (2 * index + 1) << (height - 1)
        right = visit(height - 1, 2 * index + 1) if right_start < count else left
        return digest(left + right)
    return visit((count - 1).bit_length(), 0)


def make_receipt(proof, coinbase, levels, positions):
    hashes = bytearray()
    def emit(height, index):
        value = levels[height][index]
        hashes.extend(value)
        return value
    claims = {i: levels[0][i] for i in positions}
    check(witness_root(len(levels[0]), claims, emit) == levels[-1][0], 'writer root mismatch')
    return MAGIC + field(proof) + field(coinbase) + compact(len(positions)) + b''.join(map(compact, positions)) + hashes


def restore(receipt, signed_payments, rpc):
    stream = Reader(receipt)
    check(stream.take(4) == MAGIC, 'wrong version')
    proof, coinbase = stream.field(), stream.field()
    cb = rpc('decoderawtransaction', coinbase.hex(), True)
    check(len(cb['vin']) == 1 and 'coinbase' in cb['vin'][0], 'expected coinbase')
    check(rpc('verifytxoutproof', proof.hex()) == [cb['txid']], 'unproved coinbase')
    check(len(proof) >= 84, 'short Core proof')
    count = int.from_bytes(proof[80:84], 'little')
    n = stream.number()
    check(0 < n == len(signed_payments) and n < count, 'claim count mismatch')
    positions = [stream.number() for _ in signed_payments]
    check(positions == sorted(set(positions)) and 0 < positions[0] and positions[-1] < count, 'invalid block positions')
    claims = dict(zip(positions, map(digest, signed_payments)))
    root = witness_root(count, claims, lambda h, i: stream.take(32))
    check(stream.pos == len(receipt), 'trailing receipt bytes')
    reserved = [bytes.fromhex(x) for x in cb['vin'][0].get('txinwitness', [])]
    check(len(reserved) == 1 and len(reserved[0]) == 32, 'invalid coinbase reserved value')
    outputs = [bytes.fromhex(v['scriptPubKey']['hex']) for v in cb['vout']]
    commitments = [s[6:38] for s in outputs if len(s) >= 38 and s.startswith(COMMIT)]
    check(commitments and digest(root + reserved[0]) == commitments[-1], 'witness commitment mismatch')
    return [claims[p][::-1].hex() for p in positions]


def reject(receipt, payments, rpc, reason):
    try:
        restore(receipt, payments, rpc)
    except ValueError as exc:
        check(str(exc) == reason, f'unexpected rejection: {exc}')
        return
    raise ValueError('invalid evidence passed')


def archive(receipts):
    return compact(len(receipts)) + b''.join(field(r) for r in receipts)


def fixture(core):
    call = core.call
    def wallet(method, *params):
        return call(method, *params, wallet=True)
    call('createwallet', 'bench')
    miner = wallet('getnewaddress', '', 'bech32m')
    call('generatetoaddress', 110, miner)
    coins = wallet('listunspent', 101, 9999999, [miner])[:8]
    check(len(coins) == 8, 'missing independent mature coins')
    originals = {}
    alternate = None
    for coin in coins:
        check(coin['amount'] == 50, 'unexpected regtest subsidy')
        dest = wallet('getnewaddress', '', 'bech32m')
        raw = call('createrawtransaction', [{'txid': coin['txid'], 'vout': coin['vout']}], [{dest: '49.99997000'}])
        signed = wallet('signrawtransactionwithwallet', raw, [], 'DEFAULT')
        check(signed['complete'], 'DEFAULT signing incomplete')
        if alternate is None:
            second = wallet('signrawtransactionwithwallet', raw, [], 'ALL')
            check(second['complete'], 'ALL signing incomplete')
            alternate = bytes.fromhex(second['hex'])
            first_id = call('decoderawtransaction', signed['hex'])
            second_id = call('decoderawtransaction', second['hex'])
            check(first_id['txid'] == second_id['txid'] and first_id['hash'] != second_id['hash'], 'identity control failed')
            for candidate in (signed['hex'], second['hex']):
                check(call('testmempoolaccept', [candidate])[0]['allowed'], 'unsigned or ineligible control')
        txid = call('sendrawtransaction', signed['hex'])
        originals[txid] = bytes.fromhex(signed['hex'])
    block = call('generatetoaddress', 1, miner)[0]
    txids = call('getblock', block, 1)['tx']
    check(len(txids) == 9 and set(txids[1:]) == set(originals), 'unexpected payment block')
    proof = bytes.fromhex(call('gettxoutproof', [txids[0]], block))
    cb = bytes.fromhex(call('getrawtransaction', txids[0], False, block))
    block_bytes = len(bytes.fromhex(call('getblock', block, 0)))
    payments = [originals[t] for t in txids[1:]]
    levels = levels_for([ZERO] + list(map(digest, payments)))
    variant_position = txids.index(first_id['txid'])
    return block, block_bytes, proof, cb, payments, alternate, variant_position, levels


def measure(core):
    block, block_size, proof, cb, payments, alternate, position, levels = fixture(core)
    core.call('unloadwallet', 'bench')
    check(core.call('listwallets') == [], 'restoration still has a wallet')
    layouts = {'singleton': [position], 'adjacent_pair': [1, 2], 'separated_pair': [1, 8], 'all_payments': list(range(1, 9))}
    rows = {}
    for name, positions in layouts.items():
        chosen = [payments[i - 1] for i in positions]
        expected = [digest(p)[::-1].hex() for p in chosen]
        individual = [make_receipt(proof, cb, levels, [p]) for p in positions]
        shared = make_receipt(proof, cb, levels, positions)
        check(restore(shared, chosen, core.restore) == expected, 'shared restoration mismatch')
        check([restore(r, [p], core.restore)[0] for r, p in zip(individual, chosen)] == expected, 'individual restoration mismatch')
        old, new = len(archive(individual)), len(archive([shared]))
        check(old == new if len(positions) == 1 else old > new, 'unexpected archive comparison')
        rows[name] = {'block_positions': positions, 'individual_archive_bytes': old, 'shared_archive_bytes': new, 'bytes_saved': old - new, 'wallet_signed_transaction_bytes_external_to_both': sum(map(len, chosen))}
    exact = make_receipt(proof, cb, levels, [position])
    mined = [payments[position - 1]]
    reject(exact, [alternate], core.restore, 'witness commitment mismatch')
    reject(exact[:-1], mined, core.restore, 'truncated receipt')
    reject(exact + bytes(1), mined, core.restore, 'trailing receipt bytes')
    reject(exact[:-1] + bytes([exact[-1] ^ 1]), mined, core.restore, 'witness commitment mismatch')
    full = make_receipt(proof, cb, levels, layouts['all_payments'])
    swapped = [payments[1], payments[0], *payments[2:]]
    reject(full, swapped, core.restore, 'witness commitment mismatch')
    core.call('invalidateblock', block)
    try:
        restore(full, payments, core.restore)
    except RpcFailure as exc:
        check(exc.code == -5, f'unexpected disconnected proof error {exc.code}')
        disconnected = exc.code
    else:
        raise ValueError('disconnected proof accepted')
    core.call('reconsiderblock', block)
    restored = restore(full, payments, core.restore)
    check(restored == [digest(p)[::-1].hex() for p in payments], 'reconnection failed')
    return {'schema': 'sitoshi/shared-mined-witness-receipt/1', 'result': 'PASS', 'core': core.call('getnetworkinfo')['subversion'], 'block': block, 'full_block_bytes': block_size, 'coinbase_txid_proof_bytes': len(proof), 'full_coinbase_bytes': len(cb), 'layouts': rows, 'identity_control': {'position': position, 'mined_wtxid': restored[position - 1], 'alternate_wtxid': digest(alternate)[::-1].hex(), 'same_txid': True, 'both_individually_admissible': True, 'alternate_rejected': True}, 'disconnect_rpc_code': disconnected, 'reconnected_witnesses_verified': len(restored), 'scope': 'Exact witness inclusion against a trusted Core active chain. Both archives use identical outer framing and omit signed transactions already held by the wallet. Fixture uses Taproot key-path payments. PQ authorization and spent-output recovery require separate evidence. Node pruning and physical disk allocation were not measured.', 'verify_cmd': VERIFY}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    exe = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    check(exe is not None, 'bitcoind must be on PATH or set BITCOIND')
    with tempfile.TemporaryDirectory(prefix='sitoshi-witness-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        password = secrets.token_hex(20)
        core = Core(port, password)
        cmd = [exe, '-regtest', '-server', '-listen=0', '-connect=0', '-discover=0', '-txindex=0', '-printtoconsole=0', f'-datadir={datadir}', f'-rpcport={port}', '-rpcuser=bench', f'-rpcpassword={password}']
        proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL)
        try:
            deadline = time.monotonic() + 40
            while True:
                check(proc.poll() is None, 'bitcoind exited during startup')
                try:
                    core.call('getblockchaininfo')
                    break
                except (URLError, RpcFailure):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            report = measure(core)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
    encoded = json.dumps(report, indent=2, sort_keys=True) + '\n'
    if args.output:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=args.output.parent, delete=False) as out:
            out.write(encoded)
        os.replace(out.name, args.output)
    print(encoded, end='')


if __name__ == '__main__':
    main()
