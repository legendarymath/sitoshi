"""Measure separate and joint witness receipts for same-block migration openings."""
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import tempfile
from contextlib import contextmanager
from itertools import combinations

import oqs


ALGORITHM = 'ML-DSA-44'
OUTPUT = Path('benchmarks/migration_joint_witness_receipt.json')
ZERO = bytes(32)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return sha(sha(data))


def compact(value):
    if value < 253:
        return bytes([value])
    for tag, fmt, limit in [(253, '<H', 2**16), (254, '<I', 2**32), (255, '<Q', 2**64)]:
        if value < limit:
            return bytes([tag]) + struct.pack(fmt, value)
    raise ValueError('CompactSize overflow')


def field(data):
    return compact(len(data)) + data


def take(stream, size):
    data = stream.read(size)
    require(len(data) == size, 'truncated receipt')
    return data


def read_size(stream):
    tag = take(stream, 1)[0]
    if tag < 253:
        return tag
    raw = take(stream, {253: 2, 254: 4, 255: 8}[tag])
    value = int.from_bytes(raw, 'little')
    require(compact(value) == bytes([tag]) + raw, 'noncanonical size')
    return value


def read_field(stream):
    size = read_size(stream)
    require(size <= 4_000_000, 'oversized transaction field')
    return take(stream, size)


def tree(leaves):
    levels = [list(leaves)]
    while len(levels[-1]) > 1:
        row = levels[-1]
        levels.append([hash256(row[i] + row[min(i + 1, len(row) - 1)]) for i in range(0, len(row), 2)])
    return levels


def shared_root(width, known, sibling):
    """Visit missing siblings in deterministic order. An odd last node duplicates itself."""
    require(width > 0 and known and all(0 <= i < width for i in known), 'invalid leaf positions')
    depth = 0
    while width > 1:
        parents = {}
        for parent in sorted({index // 2 for index in known}):
            left = 2 * parent
            right = left + 1
            lhs = known[left] if left in known else sibling(depth, left)
            if right == width:
                rhs = lhs
            else:
                rhs = known[right] if right in known else sibling(depth, right)
            parents[parent] = hash256(lhs + rhs)
        known = parents
        width = (width + 1) // 2
        depth += 1
    return known[0]


def branch(levels, positions):
    proof = bytearray()
    def supply(depth, index):
        node = levels[depth][index]
        proof.extend(node)
        return node
    root = shared_root(len(levels[0]), {i: levels[0][i] for i in positions}, supply)
    require(root == levels[-1][0], 'encoder root mismatch')
    return bytes(proof)


def check_tree_shapes():
    cases = 0
    for width in range(1, 9):
        leaves = [sha(bytes([i])) for i in range(width)]
        levels = tree(leaves)
        for size in range(1, width + 1):
            for positions in combinations(range(width), size):
                stream = io.BytesIO(branch(levels, positions))
                root = shared_root(width, {i: leaves[i] for i in positions}, lambda d, i: take(stream, 32))
                require(root == levels[-1][0] and not stream.read(), 'tree shape round trip')
                cases += 1
    return cases


@contextmanager
def private_core():
    daemon = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    require(daemon, 'bitcoind unavailable')
    cli = os.environ.get('BITCOIN_CLI') or shutil.which('bitcoin-cli') or str(Path(daemon).with_name('bitcoin-cli'))
    with tempfile.TemporaryDirectory(prefix='sitoshi-joint-receipt-') as directory:
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        common = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(port)]
        node = subprocess.Popen([daemon, *common, '-listen=0', '-listenonion=0', '-connect=0', '-discover=0', '-server=1', '-acceptnonstdtxn=0', '-fallbackfee=0.0002', '-printtoconsole=0'])
        def rpc(method, *args):
            params = [arg if isinstance(arg, str) else json.dumps(arg) for arg in args]
            raw = subprocess.check_output([cli, *common, method, *params], text=True, timeout=60).strip()
            try:
                return json.loads(raw)
            except json.JSONDecodeError:
                return raw
        try:
            subprocess.run([cli, *common, '-rpcwait', '-rpcwaittimeout=45', 'getblockcount'], stdout=subprocess.DEVNULL, check=True, timeout=50)
            yield rpc
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()


def script_address(rpc, script):
    return rpc('decodescript', (b'\x00\x20' + sha(script)).hex())['address']


def outpoint(txid, vout):
    return bytes.fromhex(txid)[::-1] + struct.pack('<I', vout)


def make_opening(message):
    with oqs.Signature(ALGORITHM) as signer:
        public = signer.generate_keypair()
        signature = signer.sign(message)
    payload = b'SJR1' + field(public) + field(signature)
    chunks = [payload[i:i + 80] for i in range(0, len(payload), 80)]
    script = b''.join(b'\xa8\x20' + sha(chunk) + b'\x88' for chunk in reversed(chunks)) + b'\x51'
    return public, chunks, script


def spend(prevout, destination, chunks, script):
    txin = prevout + b'\x00' + b'\xff' * 4
    txout = struct.pack('<Q', 95_000) + field(destination)
    witness = compact(len(chunks) + 1) + b''.join(field(chunk) for chunk in chunks) + field(script)
    return struct.pack('<I', 2) + b'\x00\x01\x01' + txin + b'\x01' + txout + witness + bytes(4)


def encode(header, raws, tx_tree, witness_tree, indices):
    width = len(raws)
    sections = {
        'header_and_block_count': header + compact(width),
        'coinbase_and_txid_path': field(raws[0]) + branch(tx_tree, [0]),
        'opening_count_and_records': compact(len(indices)) + b''.join(compact(i) + field(raws[i]) for i in indices),
        'witness_siblings': branch(witness_tree, [0, *indices]),
    }
    return b''.join(sections.values()), {key: len(value) for key, value in sections.items()}


def verify(rpc, receipt, trusted_header, trusted_count, expected_keys, message):
    stream = io.BytesIO(receipt)
    header = take(stream, 80)
    width = read_size(stream)
    require(header == trusted_header and width == trusted_count, 'wrong block context')
    coinbase = rpc('decoderawtransaction', read_field(stream).hex())
    require(len(coinbase['vin']) == 1 and 'coinbase' in coinbase['vin'][0], 'expected coinbase')
    coinbase_id = bytes.fromhex(coinbase['txid'])[::-1]
    read_hash = lambda depth, index: take(stream, 32)
    require(shared_root(width, {0: coinbase_id}, read_hash) == header[36:68], 'coinbase inclusion')
    nonce_stack = coinbase['vin'][0]['txinwitness']
    require(len(nonce_stack) == 1 and len(bytes.fromhex(nonce_stack[0])) == 32, 'coinbase nonce')
    scripts = [bytes.fromhex(out['scriptPubKey']['hex']) for out in coinbase['vout']]
    commitments = [s[6:38] for s in scripts if len(s) >= 38 and s.startswith(bytes.fromhex('6a24aa21a9ed'))]
    require(commitments, 'missing witness commitment')
    count = read_size(stream)
    require(count == len(expected_keys) and 0 < count < width, 'opening count')
    known = {0: ZERO}
    records = []
    previous = 0
    for _ in range(count):
        index = read_size(stream)
        require(previous < index < width, 'opening order')
        previous = index
        raw = read_field(stream)
        known[index] = hash256(raw)
        records.append(raw)
    root = shared_root(width, known, read_hash)
    require(hash256(root + bytes.fromhex(nonce_stack[0])) == commitments[-1], 'witness inclusion')
    require(not stream.read(), 'trailing receipt bytes')
    recovered = set()
    with oqs.Signature(ALGORITHM) as checker:
        for raw in records:
            decoded = rpc('decoderawtransaction', raw.hex())
            stack = decoded['vin'][0]['txinwitness']
            payload = io.BytesIO(b''.join(bytes.fromhex(item) for item in stack[:-1]))
            require(take(payload, 4) == b'SJR1', 'opening marker')
            public, signature = read_field(payload), read_field(payload)
            require(not payload.read() and public in expected_keys, 'opening key or payload')
            require(checker.verify(message, signature, public), 'payment approval')
            recovered.add(public)
    require(recovered == expected_keys, 'missing approval')


def rejects(check, reason):
    try:
        check()
    except ValueError as exc:
        require(str(exc) == reason, 'unexpected rejection: ' + str(exc))
        return reason
    raise ValueError('accepted negative control: ' + reason)


def run(rpc):
    rpc('createwallet', 'bench')
    miner = rpc('getnewaddress', '', 'bech32')
    def mine(n=1):
        return rpc('generatetoaddress', n, miner)[-1]
    def output_index(txid, block, address):
        outputs = rpc('getrawtransaction', txid, True, block)['vout']
        return next(out['n'] for out in outputs if out['scriptPubKey'].get('address') == address)
    mine(101)
    deposit = rpc('getnewaddress', '', 'bech32')
    deposit_txid = rpc('sendtoaddress', deposit, 0.001)
    deposit_index = output_index(deposit_txid, mine(), deposit)
    reviewed_output = bytes.fromhex(rpc('getaddressinfo', miner)['scriptPubKey'])
    message = sha(b'Sitoshi joint receipt fixture v1' + outpoint(deposit_txid, deposit_index) + struct.pack('<Q', 95_000) + field(reviewed_output))
    openings = [make_opening(message) for _ in range(2)]
    expected = {entry[0] for entry in openings}
    require(len(expected) == 2, 'independent keys')
    addresses = [script_address(rpc, entry[2]) for entry in openings]
    funding = rpc('sendmany', '', {addr: 0.001 for addr in addresses})
    funding_block = mine()
    keys_by_txid = {}
    for (public, chunks, script), addr in zip(openings, addresses):
        prev = outpoint(funding, output_index(funding, funding_block, addr))
        raw = spend(prev, reviewed_output, chunks, script)
        policy = rpc('testmempoolaccept', [raw.hex()])[0]
        require(policy['allowed'], 'relay policy: ' + str(policy))
        keys_by_txid[rpc('sendrawtransaction', raw.hex())] = public
    block = mine()
    info = rpc('getblock', block, 1)
    ids = info['tx']
    require(len(ids) == 3 and set(ids[1:]) == set(keys_by_txid), 'expected both openings in one block')
    require(rpc('getblockhash', info['height']) == block, 'inactive block')
    header = bytes.fromhex(rpc('getblockheader', block, False))
    raws = [bytes.fromhex(rpc('getrawtransaction', txid, False, block)) for txid in ids]
    tx_tree = tree([bytes.fromhex(txid)[::-1] for txid in ids])
    witness_tree = tree([ZERO] + [hash256(tx) for tx in raws[1:]])
    def build(indices):
        return encode(header, raws, tx_tree, witness_tree, indices)
    first, first_parts = build([1])
    second, second_parts = build([2])
    joint, joint_parts = build([1, 2])
    def check(receipt, keys=expected, digest=message):
        verify(rpc, receipt, header, len(ids), keys, digest)
    check(first, {keys_by_txid[ids[1]]})
    check(second, {keys_by_txid[ids[2]]})
    check(joint)
    # Change a byte inside the signature-bearing witness while preserving the stripped txid.
    decoded = rpc('decoderawtransaction', raws[1].hex())
    target = bytes.fromhex(decoded['vin'][0]['txinwitness'][-2])
    require(target and raws[1].count(target) == 1, 'ambiguous witness mutation')
    offset = raws[1].index(target)
    mutated = bytearray(raws[1])
    mutated[offset] ^= 1
    require(rpc('decoderawtransaction', mutated.hex())['txid'] == ids[1], 'mutation changed txid')
    require(joint.count(raws[1]) == 1, 'ambiguous record mutation')
    controls = {
        'same_txid_changed_witness': rejects(lambda: check(joint.replace(raws[1], bytes(mutated), 1)), 'witness inclusion'),
        'one_of_two_approvals_omitted': rejects(lambda: check(first), 'opening count'),
        'changed_reviewed_payment': rejects(lambda: check(joint, digest=sha(message)), 'payment approval'),
        'extra_proof_byte': rejects(lambda: check(joint + b'\x00'), 'trailing receipt bytes'),
    }
    saved = {k: first_parts[k] + second_parts[k] - joint_parts[k] for k in joint_parts}
    delta = len(first) + len(second) - len(joint)
    require(sum(saved.values()) == delta and saved['witness_siblings'] > 0 and delta > 0, 'byte accounting')
    return {
        'schema': 1, 'algorithm': ALGORITHM, 'core': rpc('getnetworkinfo')['subversion'],
        'liboqs': oqs.oqs_version(), 'source_sha256': sha(Path(__file__).read_bytes()).hex(),
        'block': block, 'block_transactions': len(ids), 'opening_txids': ids[1:],
        'opening_wtxids': [hash256(tx)[::-1].hex() for tx in raws[1:]],
        'reviewed_digest': message.hex(), 'standard_relay_accepted': len(keys_by_txid),
        'individual_bytes': [len(first), len(second)], 'joint_bytes': len(joint), 'saved_bytes': delta,
        'individual_sections': [first_parts, second_parts], 'joint_sections': joint_parts,
        'saved_bytes_by_section': saved, 'negative_controls': controls,
        'tree_subsets_checked': check_tree_shapes(),
        'scope': 'Two known candidate keys, one reviewed payment, one active regtest block containing only coinbase and both openings. The verifier receives a trusted header and transaction count. Receipt sizes use this fixture framing. Inclusion does not establish enrollment priority or completeness of opening history.'
    }


if __name__ == '__main__':
    with private_core() as rpc:
        report = run(rpc)
    OUTPUT.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=OUTPUT.parent, delete=False) as pending:
        json.dump(report, pending, indent=2, sort_keys=True, allow_nan=False)
        pending.write('\n')
    os.replace(pending.name, OUTPUT)
    print(json.dumps(report, sort_keys=True))
    print('PASS', OUTPUT)
