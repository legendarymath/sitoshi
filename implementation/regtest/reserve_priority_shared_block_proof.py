"""Measure the block-inclusion component of SIT-BIP-0412 priority receipts on Core regtest."""

import base64
import hashlib
import http.client
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import tempfile
import time


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'reserve_priority_shared_block_proof.json'
GROUP_SIZES = (1, 4, 16, 64)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def hash256(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 4294967295:
        return b'\xfe' + struct.pack('<I', n)
    return b'\xff' + struct.pack('<Q', n)


class RPCError(Exception):
    def __init__(self, error):
        self.code = error['code']
        super().__init__(error['message'])


class Node:
    def __init__(self, directory, port):
        self.directory = Path(directory)
        self.port = port
        self.connection = None
        self.auth = None

    def call(self, method, *params, wallet=False):
        if self.connection is None:
            self.connection = http.client.HTTPConnection('127.0.0.1', self.port, timeout=45)
        if self.auth is None:
            cookie = (self.directory / 'regtest' / '.cookie').read_bytes().strip()
            self.auth = 'Basic ' + base64.b64encode(cookie).decode('ascii')
        body = json.dumps({'id': 1, 'method': method, 'params': params})
        path = '/wallet/receipt' if wallet else '/'
        self.connection.request('POST', path, body, {'Authorization': self.auth, 'Content-Type': 'application/json'})
        response = self.connection.getresponse()
        result = json.loads(response.read())
        if result.get('error'):
            raise RPCError(result['error'])
        return result['result']

    def address(self, kind='bech32'):
        return self.call('getnewaddress', '', kind, wallet=True)

    def mine(self, address, n=1):
        return self.call('generatetoaddress', n, address)[-1]

    def reset_connection(self):
        if self.connection is not None:
            self.connection.close()
        self.connection = None
        self.auth = None


def make_commitments(node, miner):
    # Each marker has its own confirmed funding input. No transaction depends on a sibling.
    count = max(GROUP_SIZES)
    funding_addresses = [node.address('legacy') for _ in range(count)]
    funding_id = node.call('sendmany', '', {a: '0.01000000' for a in funding_addresses}, wallet=True)
    funding_block = node.mine(miner)
    funding = node.call('getrawtransaction', funding_id, True, funding_block)
    by_address = {v['scriptPubKey'].get('address'): v['n'] for v in funding['vout']}
    sink = node.address()
    records = {}
    for i, address in enumerate(funding_addresses):
        marker = hashlib.sha256(b'Sitoshi/0412/inclusion-fixture/' + struct.pack('<I', i)).hexdigest()
        inputs = [{'txid': funding_id, 'vout': by_address[address]}]
        unsigned = node.call('createrawtransaction', inputs, [{sink: '0.00998000'}, {'data': marker}])
        signed = node.call('signrawtransactionwithwallet', unsigned, wallet=True)
        require(signed['complete'], 'wallet did not sign the funding input')
        raw = bytes.fromhex(signed['hex'])
        decoded = node.call('decoderawtransaction', signed['hex'])
        txid = hash256(raw)[::-1].hex()
        require(txid == decoded['txid'] == decoded['hash'], 'expected a transaction without witness bytes')
        scripts = [v['scriptPubKey']['hex'] for v in decoded['vout']]
        require(scripts.count('6a20' + marker) == 1, 'missing or duplicate commitment marker')
        require(node.call('sendrawtransaction', signed['hex']) == txid, 'broadcast transaction ID mismatch')
        records[txid] = {'tx_hex': raw.hex(), 'marker_hex': marker}
    require(len(records) == count, 'commitment transaction IDs must be unique')
    return records


def merkle_levels(txids):
    levels = [[bytes.fromhex(txid)[::-1] for txid in txids]]
    while len(levels[-1]) > 1:
        nodes = levels[-1]
        levels.append([hash256(nodes[i] + nodes[min(i + 1, len(nodes) - 1)]) for i in range(0, len(nodes), 2)])
    return levels


def position_branch(levels, position):
    siblings = []
    for nodes in levels[:-1]:
        sibling = position ^ 1
        if sibling < len(nodes):
            siblings.append(nodes[sibling])
        position //= 2
    return b''.join(siblings)


def check_branch(txid, width, position, branch, root):
    require(0 <= position < width, 'position outside block')
    value = bytes.fromhex(txid)[::-1]
    offset = 0
    while width > 1:
        if (position ^ 1) < width:
            sibling = branch[offset:offset + 32]
            require(len(sibling) == 32, 'missing sibling')
            offset += 32
        else:
            sibling = value
        value = hash256(sibling + value if position & 1 else value + sibling)
        width = (width + 1) // 2
        position //= 2
    require(offset == len(branch) and value == root, 'branch does not reconstruct the mined header root')


def groups(ordered):
    for size in GROUP_SIZES:
        if size == 1 or size == len(ordered):
            yield 'common', ordered[:size]
            continue
        yield 'contiguous', ordered[:size]
        yield 'spread', [ordered[i * (len(ordered) - 1) // (size - 1)] for i in range(size)]


def core_proof(node, txids, block_hash):
    proof = node.call('gettxoutproof', txids, block_hash)
    matches = node.call('verifytxoutproof', proof)
    require(sorted(matches) == sorted(txids), 'Core proof returned different matched transactions')
    return bytes.fromhex(proof)


def measure_block(node, block_hash, records):
    txids = node.call('getblock', block_hash, 1)['tx']
    ordered = txids[1:]
    require(len(ordered) == len(records) and set(ordered) == set(records), 'unexpected block contents')
    header = bytes.fromhex(node.call('getblockheader', block_hash, False))
    require(len(header) == 80 and hash256(header)[::-1].hex() == block_hash, 'header hash mismatch')
    levels = merkle_levels(txids)
    require(levels[-1][0] == header[36:68], 'block transaction list and header disagree')
    positions = {txid: i for i, txid in enumerate(txids)}
    singles = {txid: core_proof(node, [txid], block_hash) for txid in ordered}
    rows = []
    for layout, selected in groups(ordered):
        proof = core_proof(node, selected, block_hash)
        require(proof[:80] == header, 'Core proof names a different header')
        require(int.from_bytes(proof[80:84], 'little') == len(txids), 'Core proof transaction count mismatch')
        # Both alternatives carry the identical count-prefixed, length-framed transaction bodies.
        bodies = bytearray(compact(len(selected)))
        paths = bytearray(header + struct.pack('<I', len(txids)))
        for txid in selected:
            raw = bytes.fromhex(records[txid]['tx_hex'])
            bodies.extend(compact(len(raw)) + raw)
            position = positions[txid]
            branch = position_branch(levels, position)
            check_branch(txid, len(txids), position, branch, header[36:68])
            paths.extend(struct.pack('<I', position) + branch)
        if len(selected) == 1:
            require(proof == singles[selected[0]], 'single-target encodings disagree')
        rows.append({'layout': layout, 'count': len(selected), 'positions': [positions[t] for t in selected],
                     'body_bundle_bytes': len(bodies), 'standalone_core_proofs_bytes_sum': sum(len(singles[t]) for t in selected),
                     'shared_header_separate_paths_bytes': len(paths), 'core_multiproof_bytes': len(proof),
                     'bodies_and_separate_paths_bytes': len(bodies) + len(paths),
                     'bodies_and_core_multiproof_bytes': len(bodies) + len(proof),
                     'bytes_saved_vs_shared_header_paths': len(paths) - len(proof), 'core_proof_hex': proof.hex()})
    return {'block_hash': block_hash, 'header_hex': header.hex(), 'txids_in_block_order': txids, 'rows': rows}


def stale_receipts(node, block):
    results = []
    for row in block['rows']:
        try:
            matches = node.call('verifytxoutproof', row['core_proof_hex'])
        except RPCError as exc:
            require(exc.code == -5 and 'chain' in str(exc).lower(), f'unexpected Core error: {exc}')
            results.append({'code': exc.code, 'message': str(exc)})
        else:
            require(matches == [], 'disconnected receipt still authenticates active-chain membership')
            results.append({'matches': matches})
    return results


def run(node):
    version = node.call('getnetworkinfo')['subversion']
    node.call('createwallet', 'receipt')
    miner = node.address()
    node.mine(miner, 101)
    records = make_commitments(node, miner)
    first = measure_block(node, node.mine(miner), records)
    node.call('invalidateblock', first['block_hash'])
    require(set(node.call('getrawmempool')) == set(records), 'disconnected commitments did not return to mempool')
    before = stale_receipts(node, first)
    replacement = measure_block(node, node.mine(node.address()), records)
    require(first['block_hash'] != replacement['block_hash'], 'replacement header must differ')
    after = stale_receipts(node, first)
    return {'status': 'PASS', 'core': version, 'network': 'regtest', 'proposal': 'sit-bip-0412-witness-backed-reserve-ladder',
            'scope': 'Block inclusion for distinct opaque markers. Both byte totals exclude owner preimages, challenge envelopes and header-chain synchronization.',
            'separate_path_encoding': 'One 80-byte header and uint32 transaction count, then uint32 position and existing 32-byte siblings per selected body. Missing right siblings are implicit.',
            'body_encoding': 'CompactSize count followed by CompactSize length and actual legacy transaction bytes per target, in mined order.',
            'commitments': records, 'original': first, 'replacement': replacement,
            'old_proof_results_after_disconnect': before, 'old_proof_results_after_reconfirmation': after}


def isolated_run():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    require(binary, 'bitcoind executable required')
    with tempfile.TemporaryDirectory(prefix='sitoshi-priority-proof-') as directory:
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        node = Node(directory, port)
        args = [binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0',
                '-printtoconsole=0', '-fallbackfee=0.00002000', f'-datadir={directory}', f'-rpcport={port}']
        with tempfile.TemporaryFile() as log:
            process = subprocess.Popen(args, stdout=log, stderr=log)
            try:
                deadline = time.monotonic() + 45
                while True:
                    if process.poll() is not None:
                        log.seek(0)
                        raise RuntimeError('bitcoind exited during startup: ' + log.read().decode(errors='replace')[-1500:])
                    try:
                        node.call('getblockcount')
                        break
                    except (OSError, http.client.HTTPException, RPCError) as exc:
                        node.reset_connection()
                        if time.monotonic() >= deadline:
                            raise RuntimeError('regtest RPC startup timed out') from exc
                        time.sleep(0.1)
                return run(node)
            finally:
                node.reset_connection()
                if process.poll() is None:
                    process.terminate()
                    try:
                        process.wait(timeout=20)
                    except subprocess.TimeoutExpired:
                        process.kill()
                        process.wait()


def main():
    report = isolated_run()
    data = (json.dumps(report, indent=2, sort_keys=True) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as out:
        temporary = Path(out.name)
        out.write(data)
    try:
        os.replace(temporary, DATASET)
    finally:
        temporary.unlink(missing_ok=True)
    rows = report['original']['rows']
    print(json.dumps({'status': report['status'], 'core': report['core'], 'dataset': str(DATASET.relative_to(ROOT)),
                      'sha256': hashlib.sha256(data).hexdigest(), 'old_receipts_rejected_after_reconfirmation': len(report['old_proof_results_after_reconfirmation']),
                      'proof_bytes': [{k: row[k] for k in ('count', 'layout', 'shared_header_separate_paths_bytes', 'core_multiproof_bytes')} for row in rows]}))


if __name__ == '__main__':
    main()
