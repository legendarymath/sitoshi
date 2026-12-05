#!/usr/bin/env python3
"""Measure block-grouped funding receipts for a restored sweep wallet on Core regtest."""
import argparse
import base64
import hashlib
import io
import json
import os
from pathlib import Path
import secrets
import shutil
import socket
import subprocess
import tempfile
import time
from decimal import Decimal
from urllib.error import HTTPError, URLError
from urllib.request import ProxyHandler, Request, build_opener


VERIFY = 'python3 implementation/regtest/sweep_grouped_funding_proof_archive.py --output benchmarks/sweep_grouped_funding_proof_archive.json'
MAGIC = b'SFA\x01'
SAT = 100_000_000


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


class RpcError(Exception):
    def __init__(self, error):
        self.code = error['code']
        super().__init__(error['message'])


class Node:
    def __init__(self, port, password):
        self.url = f'http://127.0.0.1:{port}'
        self.auth = 'Basic ' + base64.b64encode(f'bench:{password}'.encode()).decode()
        self.http = build_opener(ProxyHandler({}))

    def call(self, method, *params, wallet=False):
        url = self.url + ('/wallet/funding' if wallet else '/')
        data = json.dumps({'id': 1, 'method': method, 'params': params}).encode()
        request = Request(url, data, {'Authorization': self.auth, 'Content-Type': 'application/json'})
        try:
            response = self.http.open(request, timeout=60)
        except HTTPError as exc:
            response = exc
        with response:
            result = json.load(response, parse_float=Decimal)
        if result.get('error'):
            raise RpcError(result['error'])
        return result['result']


def compact(n):
    if n < 253:
        return bytes([n])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([marker]) + n.to_bytes(width, 'little')
    raise ValueError('length exceeds CompactSize')


def take(stream, size):
    if size > len(stream.getbuffer()) - stream.tell():
        raise ValueError('truncated archive')
    return stream.read(size)


def size_from(stream):
    tag = take(stream, 1)[0]
    if tag < 253:
        return tag
    raw = take(stream, {253: 2, 254: 4, 255: 8}[tag])
    value = int.from_bytes(raw, 'little')
    if compact(value) != bytes([tag]) + raw:
        raise ValueError('noncanonical length')
    return value


def field(data):
    return compact(len(data)) + data


def encode(groups):
    out = bytearray(MAGIC + compact(len(groups)))
    for proof, bodies in groups:
        out.extend(field(proof) + compact(len(bodies)))
        for body in bodies:
            out.extend(field(body))
    return bytes(out)


def decode(data):
    stream = io.BytesIO(data)
    if take(stream, len(MAGIC)) != MAGIC:
        raise ValueError('archive version')
    groups = []
    for _ in range(size_from(stream)):
        proof = take(stream, size_from(stream))
        bodies = [take(stream, size_from(stream)) for _ in range(size_from(stream))]
        groups.append((proof, bodies))
    if stream.read(1):
        raise ValueError('trailing bytes')
    return groups


def txid(body):
    return hashlib.sha256(hashlib.sha256(body).digest()).digest()[::-1].hex()


def restore(node, archive, enrolled):
    result = {}
    for proof, bodies in decode(archive):
        ids = [txid(body) for body in bodies]
        try:
            proved = node.call('verifytxoutproof', proof.hex())
        except RpcError as exc:
            if exc.code != -5 or 'Block not found in chain' not in str(exc):
                raise
            state = 'block_inactive'
        else:
            if not ids or sorted(proved) != sorted(ids):
                raise ValueError('funding bodies do not match proof')
            state = 'verified'
        for ident, body in zip(ids, bodies):
            if ident in result or ident not in enrolled:
                raise ValueError('duplicate or unenrolled funding transaction')
            vout, amount, script = enrolled[ident]
            decoded = node.call('decoderawtransaction', body.hex(), False)
            output = decoded['vout'][vout]
            require(decoded['txid'] == ident and output['n'] == vout, 'outpoint mismatch')
            require(output['value'] * SAT == amount and output['scriptPubKey']['hex'] == script, 'enrolled output mismatch')
            result[ident] = state
    if set(result) != set(enrolled):
        raise ValueError('missing enrolled funding transaction')
    return result


def deposits(node):
    call = node.call
    call('createwallet', 'funding')
    miner = call('getnewaddress', '', 'bech32', wallet=True)
    call('generatetoaddress', 120, miner)
    coins = sorted(call('listunspent', 101, wallet=True), key=lambda x: x['txid'])
    require(len(coins) >= 16, 'need sixteen distinct mature coinbases')
    blocks, bodies, enrolled = [], {}, {}
    for batch in range(2):
        signed_txs, ids = [], []
        for position in range(8):
            i = batch * 8 + position
            coin = coins[i]
            address = call('getnewaddress', '', 'bech32m', wallet=True)
            script = call('getaddressinfo', address, wallet=True)['scriptPubKey']
            amount = int(coin['amount'] * SAT) - 1000 - i
            prevout = {'txid': coin['txid'], 'vout': coin['vout']}
            unsigned = call('createrawtransaction', [prevout], {address: format(Decimal(amount) / SAT, '.8f')})
            signed = call('signrawtransactionwithwallet', unsigned, wallet=True)
            require(signed['complete'], 'funding signature incomplete')
            body = bytes.fromhex(unsigned)
            ident = txid(body)
            decoded = call('decoderawtransaction', signed['hex'])
            require(decoded['txid'] == ident and decoded['hash'] != ident, 'unsigned bytes must match the signed stripped body')
            require(decoded['vin'][0]['scriptSig']['hex'] == '' and decoded['vin'][0]['txinwitness'], 'expected native witness funding input')
            signed_txs.append(signed['hex'])
            ids.append(ident)
            bodies[ident] = body
            enrolled[ident] = (0, amount, script)
        block = call('generateblock', miner, signed_txs)['hash']
        require(call('getblock', block, 1)['tx'][1:] == ids, 'block transaction positions differ from requested layout')
        blocks.append((block, ids))
    return blocks, bodies, enrolled


def receipt(node, block, ids, bodies):
    proof = bytes.fromhex(node.call('gettxoutproof', ids, block))
    return proof, [bodies[ident] for ident in ids]


def measure(node):
    core = node.call('getnetworkinfo')['subversion']
    require(node.call('getblockchaininfo')['chain'] == 'regtest', 'regtest required')
    blocks, bodies, enrolled = deposits(node)
    node.call('unloadwallet', 'funding')
    require(node.call('listwallets') == [], 'wallet still loaded at recovery')
    layouts = {'singleton': [0], 'adjacent_pair': [0, 1], 'separated_pair': [0, 7], 'all': list(range(8))}
    rows, pending = {}, []
    for name, positions in layouts.items():
        selected = [(block, [ids[i] for i in positions]) for block, ids in blocks]
        expected = {ident: enrolled[ident] for _, ids in selected for ident in ids}
        individual = [receipt(node, block, [ident], bodies) for block, ids in selected for ident in ids]
        grouped = [receipt(node, block, ids, bodies) for block, ids in selected]
        row = {'zero_based_noncoinbase_positions_per_block': positions, 'deposits': len(expected)}
        for label, groups in [('individual', individual), ('grouped', grouped)]:
            archive = encode(groups)
            require(decode(archive) == groups, 'archive round trip')
            states = restore(node, archive, expected)
            require(all(value == 'verified' for value in states.values()), 'active receipt failed')
            proof_bytes = sum(len(proof) for proof, _ in groups)
            body_bytes = sum(len(bodies[ident]) for ident in expected)
            row[label] = {'archive_bytes': len(archive), 'proof_count': len(groups), 'proof_bytes': proof_bytes, 'funding_body_bytes': body_bytes, 'framing_bytes': len(archive) - proof_bytes - body_bytes, 'active_outpoints_verified': len(states)}
            pending.append((row[label], archive, expected, set(selected[1][1])))
        row['archive_bytes_saved_by_grouping'] = row['individual']['archive_bytes'] - row['grouped']['archive_bytes']
        if name == 'singleton':
            require(encode(grouped) == encode(individual), 'singleton baseline differs')
        rows[name] = row
    # Both proofs and both sets of bodies are genuine. Crossing them must fail.
    swapped = [(grouped[0][0], grouped[1][1]), (grouped[1][0], grouped[0][1])]
    try:
        restore(node, encode(swapped), enrolled)
    except ValueError as exc:
        require(str(exc) == 'funding bodies do not match proof', 'unexpected swapped-body rejection')
    else:
        raise AssertionError('accepted bodies from the other block')
    node.call('invalidateblock', blocks[1][0])
    require(node.call('getbestblockhash') == blocks[0][0], 'unexpected active tip after disconnect')
    for metrics, archive, expected, disconnected in pending:
        states = restore(node, archive, expected)
        require(states == {ident: ('block_inactive' if ident in disconnected else 'verified') for ident in expected}, 'incorrect per-outpoint disconnect classification')
        metrics['after_disconnect'] = {'verified': len(expected) - len(disconnected), 'block_inactive': len(disconnected)}
    return {'schema': 'sitoshi/grouped-funding-proof-archive/1', 'result': 'PASS', 'core': core, 'blocks': [{'hash': h, 'funding_txids_in_order': ids} for h, ids in blocks], 'wallets_loaded_at_restore': 0, 'txindex': False, 'layouts': rows, 'swapped_block_bodies_rejected': True, 'scope': 'Each enrolled outpoint is output zero of a distinct funding transaction. Both archives contain identical stripped funding bodies. Counts include format version, CompactSize framing and Core txid proofs. Trusted enrollment records and node storage are external. Recovery uses the active chain of one unpruned Core node and tests funding evidence only.', 'verify_cmd': VERIFY}


def run():
    candidates = [os.environ.get('BITCOIND'), shutil.which('bitcoind'), '/workspace/sitoshi/bitcoin-28.0/bin/bitcoind', '/workspace/sitoshi/bin/bitcoind', '/opt/bitcoin/bin/bitcoind', '/usr/local/bin/bitcoind']
    binary = next((p for p in candidates if p and os.path.isfile(p) and os.access(p, os.X_OK)), None)
    if binary is None:
        raise RuntimeError('Set BITCOIND to the Core regtest executable')
    with tempfile.TemporaryDirectory(prefix='sitoshi-funding-proof-') as datadir:
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        password = secrets.token_hex(24)
        node = Node(port, password)
        args = [binary, '-regtest', f'-datadir={datadir}', '-server=1', '-listen=0', '-listenonion=0', '-connect=0', '-dnsseed=0', '-discover=0', '-txindex=0', '-prune=0', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={port}', '-rpcuser=bench', f'-rpcpassword={password}', '-printtoconsole=0']
        process = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        try:
            for _ in range(300):
                if process.poll() is not None:
                    raise RuntimeError(f'bitcoind startup exited {process.returncode}')
                try:
                    node.call('getblockcount')
                    break
                except (URLError, OSError, RpcError):
                    time.sleep(0.1)
            else:
                raise RuntimeError('bitcoind RPC startup timeout')
            return measure(node)
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    report = json.dumps(run(), indent=2, sort_keys=True) + '\n'
    if args.output:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=args.output.parent, delete=False) as tmp:
            tmp.write(report)
        try:
            os.replace(tmp.name, args.output)
        finally:
            Path(tmp.name).unlink(missing_ok=True)
    print(report, end='')


if __name__ == '__main__':
    main()
