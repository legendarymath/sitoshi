"""Authenticate one migration opening against a trusted, fully validating regtest node.

The fixture transports a genuine ML-DSA-44 approval in P2WSH. Bitcoin Core checks
ordinary Bitcoin rules. The wallet checks the enrolled key and the approval.
Enrollment, completeness of the registration index, and six-confirmation policy
are outside this inclusion test. All amounts are in satoshis.
"""
import hashlib
import io
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
from pathlib import Path

import oqs


ALG = 'ML-DSA-44'
PK_BYTES = 1312
SIG_BYTES = 2420
CHUNK = 64
MAGIC = b'SWR1'
COMMITMENT = bytes.fromhex('6a24aa21a9ed')
DEST = bytes.fromhex('0020') + hashlib.sha256(b'wallet recovery destination').digest()


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return sha(sha(data))


def le32(n):
    return struct.pack('<I', n)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 0xffffffff:
        return b'\xfe' + le32(n)
    return b'\xff' + struct.pack('<Q', n)


def blob(data):
    return compact(len(data)) + data


def take(stream, n):
    data = stream.read(n)
    require(len(data) == n, 'truncated receipt')
    return data


def read_size(stream):
    lead = take(stream, 1)[0]
    if lead < 253:
        return lead
    raw = take(stream, {253: 2, 254: 4, 255: 8}[lead])
    value = int.from_bytes(raw, 'little')
    require(compact(value) == bytes([lead]) + raw, 'noncanonical length')
    return value


def read_blob(stream):
    size = read_size(stream)
    require(size <= 4_000_000, 'oversized receipt field')
    return take(stream, size)


def branch(nodes, pos):
    levels = []
    while len(nodes) > 1:
        if len(nodes) % 2:
            nodes = nodes + [nodes[-1]]
        levels.append(nodes[pos ^ 1])
        nodes = [hash256(nodes[i] + nodes[i + 1]) for i in range(0, len(nodes), 2)]
        pos //= 2
    return b''.join(levels)


def root(leaf, pos, width, path):
    require(0 <= pos < width and len(path) == 32 * (width - 1).bit_length(), 'path shape')
    for start in range(0, len(path), 32):
        sibling = path[start:start + 32]
        if (pos ^ 1) >= width:
            require(sibling == leaf, 'invalid duplicate-last sibling')
        leaf = hash256(sibling + leaf if pos & 1 else leaf + sibling)
        pos //= 2
        width = (width + 1) // 2
    return leaf


def wire_hash(display_hash):
    return bytes.fromhex(display_hash)[::-1]


def tool(name):
    override = os.environ.get({'bitcoind': 'BITCOIND', 'bitcoin-cli': 'BITCOIN_CLI'}[name])
    path = override or shutil.which(name)
    require(path, f'{name} unavailable')
    return path


class Core:
    def __init__(self, directory):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
        self.cli = [tool('bitcoin-cli'), *args]
        self.process = subprocess.Popen([tool('bitcoind'), *args, '-server=1', '-listen=0',
                                         '-connect=0', '-dnsseed=0', '-printtoconsole=0'],
                                        stdout=subprocess.DEVNULL)

    def rpc(self, method, *args):
        words = [a if isinstance(a, str) else json.dumps(a) for a in args]
        result = subprocess.run([*self.cli, '-rpcwait', '-rpcwaittimeout=30', method, *words],
                                text=True, capture_output=True, timeout=60)
        if result.returncode:
            raise RuntimeError(f'{method} failed: {result.stderr.strip()}')
        out = result.stdout.strip()
        if out.startswith(('{', '[')):
            return json.loads(out)
        return out

    def close(self):
        if self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=15)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def descriptor(core, redeem):
    script = (b'\x00\x20' + sha(redeem)).hex()
    return core.rpc('getdescriptorinfo', f'raw({script})')['descriptor']


def one_input_tx(prevout, value, dest, witness):
    txin = prevout + b'\x00' + le32(0xffffffff)
    output = struct.pack('<Q', value) + blob(dest)
    return (le32(2) + b'\x00\x01\x01' + txin + b'\x01' + output + compact(len(witness))
            + b''.join(blob(item) for item in witness) + le32(0))


def chunks(payload):
    return [payload[i:i + CHUNK] for i in range(0, len(payload), CHUNK)]


def approval_digest(genesis, prevout, value):
    return sha(b'Sitoshi/survey/opening-receipt/v1\x00' + genesis + prevout
               + struct.pack('<Q', value) + blob(DEST))


def pack_receipt(height, count, index, header, coinbase, opening, cb_path, wit_path):
    return (MAGIC + struct.pack('<III', height, count, index) + header + blob(coinbase)
            + blob(opening) + cb_path + wit_path)


def make_receipt(core, block_id, opening):
    block = core.rpc('getblock', block_id, 2)
    txs = block['tx']
    wtxids = [bytes(32)] + [wire_hash(tx['hash']) for tx in txs[1:]]
    index = wtxids.index(hash256(opening))
    cb = bytes.fromhex(txs[0]['hex'])
    header = bytes.fromhex(core.rpc('getblockheader', block_id, False))
    cb_path = branch([wire_hash(tx['txid']) for tx in txs], 0)
    wit_path = branch(wtxids, index)
    receipt = pack_receipt(block['height'], len(txs), index, header, cb, opening, cb_path, wit_path)
    sizes = {'locator_and_magic': 16, 'header': len(header), 'coinbase': len(cb),
             'opening': len(opening), 'transaction_length_prefixes': len(compact(len(cb))) + len(compact(len(opening))),
             'coinbase_path': len(cb_path), 'opening_witness_path': len(wit_path)}
    require(sum(sizes.values()) == len(receipt), 'wire accounting')
    return receipt, {**sizes, 'receipt_total': len(receipt), 'block_transactions': len(txs), 'opening_index': index}


def classify(core, receipt, signer, enrolled, expected_tx, digest, registered, deadline):
    stream = io.BytesIO(receipt)
    require(take(stream, 4) == MAGIC, 'receipt version')
    height, count, index = struct.unpack('<III', take(stream, 12))
    require(0 < index < count <= 4_000_000, 'opening index')
    header = take(stream, 80)
    cb, opening = read_blob(stream), read_blob(stream)
    path_bytes = 32 * (count - 1).bit_length()
    cb_path, wit_path = take(stream, path_bytes), take(stream, path_bytes)
    require(not stream.read(1), 'trailing receipt bytes')
    coinbase = core.rpc('decoderawtransaction', cb.hex())
    require(len(coinbase['vin']) == 1 and 'coinbase' in coinbase['vin'][0], 'coinbase input')
    require(root(wire_hash(coinbase['txid']), 0, count, cb_path) == header[36:68], 'coinbase inclusion')
    reserve = coinbase['vin'][0].get('txinwitness', [])
    require(len(reserve) == 1 and len(reserve[0]) == 64, 'coinbase reserved value')
    outputs = [bytes.fromhex(o['scriptPubKey']['hex']) for o in coinbase['vout']]
    commitments = [s[6:38] for s in outputs if len(s) >= 38 and s.startswith(COMMITMENT)]
    witness_root = root(hash256(opening), index, count, wit_path)
    require(commitments and commitments[-1] == hash256(witness_root + bytes.fromhex(reserve[0])), 'witness inclusion')
    decoded = core.rpc('decoderawtransaction', opening.hex())
    require(decoded['txid'] == expected_tx, 'reviewed transaction')
    items = [bytes.fromhex(x) for x in decoded['vin'][0]['txinwitness']]
    payload = b''.join(items[:-1])
    require(len(payload) == PK_BYTES + SIG_BYTES and items[:-1] == chunks(payload), 'approval framing')
    require(payload[:PK_BYTES] == enrolled and signer.verify(digest, payload[PK_BYTES:], enrolled), 'approval')
    block_id = hash256(header)[::-1].hex()
    if height > int(core.rpc('getblockcount')) or core.rpc('getblockhash', height) != block_id:
        return 'off-active-chain'
    require(core.rpc('getblockheader', block_id)['nTx'] == count, 'validated block width')
    if height <= registered:
        return 'before-opening-window'
    return 'confirmed-on-time' if height <= deadline else 'confirmed-late'


def must_reject(check, expected):
    try:
        check()
    except ValueError as exc:
        require(str(exc) == expected, f'unexpected rejection: {exc}')
        return
    raise AssertionError(f'accepted invalid fixture: {expected}')


def exercise(core, signer):
    genesis = wire_hash(core.rpc('getblockhash', 0))
    pk = signer.generate_keypair()
    require(len(pk) == PK_BYTES, 'ML-DSA-44 public key width')
    # Commit to the enrolled key in the funded fixture. OP_DROP carries data;
    # the separate wallet verifier supplies the application signature semantics.
    parts = (PK_BYTES + SIG_BYTES + CHUNK - 1) // CHUNK
    redeem = b'\x20' + sha(pk) + b'\x75' * (parts + 1) + b'\x51'
    deposit = core.rpc('generatetodescriptor', 1, descriptor(core, redeem))[0]
    ordinary = descriptor(core, b'\x51')
    other_block = core.rpc('generatetodescriptor', 101, ordinary)[0]

    def funding(block):
        cb = core.rpc('getblock', block, 2)['tx'][0]
        return wire_hash(cb['txid']) + le32(0), cb['vout'][0]

    prevout, funded = funding(deposit)
    other_prevout, other_funded = funding(other_block)
    from decimal import Decimal
    value = int(Decimal(str(funded['value'])) * 100_000_000) - 1000
    other_value = int(Decimal(str(other_funded['value'])) * 100_000_000) - 1000
    require(funded['scriptPubKey']['hex'] == '0020' + sha(redeem).hex(), 'deposit script')
    digest = approval_digest(genesis, prevout, value)
    sig = signer.sign(digest)
    require(len(sig) == SIG_BYTES and signer.verify(digest, sig, pk), 'liboqs signing')

    def encode(signature):
        return one_input_tx(prevout, value, DEST, chunks(pk + signature) + [redeem])

    opening = encode(sig)
    txid = core.rpc('decoderawtransaction', opening.hex())['txid']
    other = one_input_tx(other_prevout, other_value, DEST, [b'\x51'])
    registered = int(core.rpc('getblockcount'))  # Fixture assumes prior enrollment here.
    deadline = registered + 1
    first = core.rpc('generateblock', ordinary, [opening.hex()])['hash']
    receipt, first_cost = make_receipt(core, first, opening)

    def status(raw):
        return classify(core, raw, signer, pk, txid, digest, registered, deadline)

    on_time = status(receipt)
    require(on_time == 'confirmed-on-time', 'inclusive deadline')
    altered = encode(bytes([sig[0] ^ 1]) + sig[1:])
    require(core.rpc('decoderawtransaction', altered.hex())['txid'] == txid, 'txid control')
    require(receipt.count(opening) == 1, 'fixture opening offset')
    must_reject(lambda: status(receipt.replace(opening, altered, 1)), 'witness inclusion')
    must_reject(lambda: status(receipt + b'\x00'), 'trailing receipt bytes')
    core.rpc('invalidateblock', first)
    disconnected = status(receipt)
    require(disconnected == 'off-active-chain', 'disconnected receipt')
    replacement = core.rpc('generateblock', ordinary, [])['hash']
    require(core.rpc('getblockhash', deadline) == replacement and status(receipt) == disconnected, 'replacement anchor')
    late_block = core.rpc('generateblock', ordinary, [other.hex(), opening.hex()])['hash']
    late_receipt, late_cost = make_receipt(core, late_block, opening)
    late = status(late_receipt)
    require(late == 'confirmed-late' and status(receipt) == disconnected, 'late re-inclusion')
    require(late_cost['opening_index'] == 2 and late_cost['block_transactions'] == 3, 'odd-width branch coverage')
    return {'signature_algorithm': ALG, 'liboqs': oqs.oqs_version(), 'core': core.rpc('getnetworkinfo')['subversion'],
            'deadline_height': deadline, 'txid': txid, 'wtxid': hash256(opening)[::-1].hex(),
            'wallet_observations': [on_time, disconnected, late], 'deadline_receipt_bytes': first_cost,
            'late_receipt_bytes': late_cost, 'same_txid_changed_witness': 'rejected at witness inclusion',
            'scope': 'Trusted Core active-chain queries at stationary tips. Enrollment height and reviewed payment supplied. No proof of competing-opening absence.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-opening-') as directory:
        core = Core(directory)
        try:
            with oqs.Signature(ALG) as signer:
                report = exercise(core, signer)
            report['source_sha256'] = sha(Path(__file__).read_bytes()).hex()
            print(json.dumps(report, sort_keys=True), flush=True)
            print('PASS deadline inclusion, disconnection, late re-inclusion and witness authentication')
        finally:
            core.close()


if __name__ == '__main__':
    main()
