"""SIT-BIP-0412 research carrier for a list of existing CR-R4 commitment digests.

A candidate transaction has one confirmed native P2WSH sponsor input. Its two
outputs are a zero-valued SLR1 marker and positive change to the same P2WSH.
The witness is [SIGHASH_ALL signature, nine slots, witnessScript]. Occupied
slots contain distinct 32-byte digests in ascending byte order, followed by
empty slots. Between two and nine slots must be occupied. The marker commits
to the count and the ordered digests. Base Bitcoin validation is a prerequisite.

A future recovery validator could index each digest at this transaction's
active-chain height and undo the entire list on disconnect. Every opening
would still require the existing CR-R4 checks. This program tests publication
and readback only. The digests are synthetic. It creates no recovery authority.
"""
import copy
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import tempfile


SLOTS = 9
FUND_SAT = 1_000_000
FEE = 1_000
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
DOMAIN = b'Sitoshi/0412/CR-R4-roster/v1'
PREFIX = b'SLR1'
DROP_SLOTS = bytes.fromhex('6d6d6d6d75')  # four OP_2DROP, one OP_DROP
SEQUENCE = bytes.fromhex('fdffffff')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return sha(sha(data))


def short_field(data):
    require(len(data) < 253, 'fixture requires single-byte CompactSize')
    return bytes([len(data)]) + data


def witness_program(script):
    return b'\x00\x20' + sha(script)


def marker(payload):
    require(len(payload) <= 75, 'direct push required')
    return b'\x6a' + short_field(payload)


def roster_marker(leaves):
    domain_hash = sha(DOMAIN)
    root = sha(domain_hash * 2 + bytes([len(leaves)]) + b''.join(leaves))
    return marker(PREFIX + root)


def unpack_confirmed(tx, prev_script):
    # The caller obtains tx from a validated block and resolves its actual prevout.
    require(len(tx['vin']) == 1 and len(tx['vout']) == 2, 'carrier shape')
    vin = tx['vin'][0]
    require(vin['scriptSig']['hex'] == '', 'native witness required')
    witness = [bytes.fromhex(x) for x in vin['txinwitness']]
    require(len(witness) == SLOTS + 2, 'slot count')
    sig, script = witness[0], witness[-1]
    require(sig[-1:] == b'\x01', 'SIGHASH_ALL required')
    require(len(script) == 40 and script.startswith(DROP_SLOTS + b'\x21') and script[6] in (2, 3) and script[-1:] == b'\xac', 'sponsor script')
    require(prev_script == witness_program(script), 'wrong funding script')
    slots = witness[1:-1]
    leaves = [leaf for leaf in slots if leaf]
    require(2 <= len(leaves) <= SLOTS, 'occupied slot count')
    require(all(len(x) == 32 for x in leaves), 'digest length')
    require(leaves == sorted(set(leaves)), 'digest order or duplicate')
    require(slots == leaves + [b''] * (SLOTS - len(leaves)), 'noncanonical padding')
    first, change = tx['vout']
    require(first['value'] == 0 and first['scriptPubKey']['hex'] == roster_marker(leaves).hex(), 'marker mismatch')
    require(change['value'] > 0 and change['scriptPubKey']['hex'] == prev_script.hex(), 'sponsor change')
    return leaves


def negative_controls(tx, prev_script, leaves):
    def rejects(candidate, prev):
        try:
            unpack_confirmed(candidate, prev)
        except ValueError:
            return
        raise AssertionError('malformed carrier accepted')

    cases = []
    for title, index, replacement in [('different digest', 1, sha(b'other digest').hex()), ('duplicate', 2, leaves[0].hex()), ('hole', 1, ''), ('short digest', 1, '00'), ('wrong sighash', 0, '3002')]:
        changed = copy.deepcopy(tx)
        changed['vin'][0]['txinwitness'][index] = replacement
        rejects(changed, prev_script)
        cases.append(title)
    changed = copy.deepcopy(tx)
    slots = changed['vin'][0]['txinwitness']
    slots[1], slots[2] = slots[2], slots[1]
    rejects(changed, prev_script)
    cases.append('reordered')
    changed = copy.deepcopy(tx)
    changed['vout'][0]['scriptPubKey']['hex'] = marker(leaves[0]).hex()
    rejects(changed, prev_script)
    cases.append('untyped marker')
    rejects(tx, witness_program(b'other script'))
    return cases + ['wrong prevout']


def run_bytes(argv, data=None):
    result = subprocess.run(argv, input=data, capture_output=True, timeout=60)
    if result.returncode:
        raise RuntimeError(result.stderr.decode(errors='replace')[-2000:])
    return result.stdout


class Signer:
    def __init__(self, directory):
        self.pem = str(directory / 'disposable.pem')
        run_bytes(['openssl', 'ecparam', '-name', 'secp256k1', '-genkey', '-noout', '-out', self.pem])
        der = run_bytes(['openssl', 'ec', '-in', self.pem, '-pubout', '-conv_form', 'compressed', '-outform', 'DER'])
        self.pub = der[-33:]
        require(self.pub[0] in (2, 3), 'compressed fixture key')

    def sign(self, bip143_preimage):
        # dgst supplies the second SHA-256. Normalize S for standard relay.
        der = run_bytes(['openssl', 'dgst', '-sha256', '-sign', self.pem], sha(bip143_preimage))
        require(der[0] == 48 and der[1] == len(der) - 2 and der[2] == 2, 'ECDSA sequence')
        cut = 4 + der[3]
        require(der[cut] == 2 and cut + 2 + der[cut + 1] == len(der), 'ECDSA integers')
        r = der[2:cut]
        s = int.from_bytes(der[cut + 2:], 'big')
        require(0 < s < ORDER, 'ECDSA S range')
        low = min(s, ORDER - s)
        encoded = low.to_bytes((low.bit_length() + 7) // 8, 'big')
        if encoded[0] & 128:
            encoded = b'\x00' + encoded
        return b'\x30' + short_field(r + b'\x02' + short_field(encoded)) + b'\x01'


def signed_spend(signer, coin, script, slots, payload_script, fee):
    txid, index, value = coin
    version = struct.pack('<I', 2)
    locktime = bytes(4)
    outpoint = bytes.fromhex(txid)[::-1] + struct.pack('<I', index)
    change = value - fee
    require(change > 0, 'fee consumes sponsor coin')
    outputs = bytes(8) + short_field(payload_script) + struct.pack('<Q', change) + short_field(witness_program(script))
    preimage = (version + hash256(outpoint) + hash256(SEQUENCE) + outpoint + short_field(script)
                + struct.pack('<Q', value) + SEQUENCE + hash256(outputs) + locktime + struct.pack('<I', 1))
    witness = [signer.sign(preimage), *slots, script]
    inputs = b'\x01' + outpoint + b'\x00' + SEQUENCE
    raw = (version + b'\x00\x01' + inputs + b'\x02' + outputs + bytes([len(witness)])
           + b''.join(short_field(item) for item in witness) + locktime)
    return raw.hex(), change


def binary(env_name, name):
    path = os.environ.get(env_name) or shutil.which(name)
    if path:
        return path
    for root in ('/opt', '/workspace', '/usr/local'):
        for pattern in (f'bitcoin*/bin/{name}', f'bin/{name}', f'bitcoin*/src/{name}'):
            for candidate in Path(root).glob(pattern):
                if candidate.is_file() and os.access(candidate, os.X_OK):
                    return str(candidate)
    raise RuntimeError(f'{name} unavailable; set {env_name}')


class Node:
    def __init__(self, directory):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
        self.cli = [binary('BITCOIN_CLI', 'bitcoin-cli'), *args, '-rpcwait', '-rpcwaittimeout=30']
        self.proc = subprocess.Popen([binary('BITCOIND', 'bitcoind'), *args, '-listen=0', '-connect=0', '-discover=0', '-dnsseed=0', '-acceptnonstdtxn=0', '-datacarrier=1', '-fallbackfee=0.0002', '-printtoconsole=0'], stdout=subprocess.DEVNULL)

    def rpc(self, name, *args):
        argv = self.cli + [name] + [arg if isinstance(arg, str) else json.dumps(arg, separators=(',', ':')) for arg in args]
        raw = run_bytes(argv).decode().strip()
        try:
            return json.loads(raw)
        except json.JSONDecodeError:
            return raw

    def close(self):
        self.proc.terminate() if self.proc.poll() is None else None
        try:
            self.proc.wait(timeout=20)
        except subprocess.TimeoutExpired:
            self.proc.kill()
            self.proc.wait()


def fund(node, script):
    spk = witness_program(script).hex()
    address = node.rpc('decodescript', spk)['address']
    txid = node.rpc('sendtoaddress', address, FUND_SAT / 100_000_000)
    decoded = node.rpc('decoderawtransaction', node.rpc('gettransaction', txid)['hex'])
    matches = [out['n'] for out in decoded['vout'] if out['scriptPubKey']['hex'] == spk]
    require(len(matches) == 1, 'unique sponsor funding output')
    return txid, matches[0], FUND_SAT


def submit(node, raw):
    result = node.rpc('testmempoolaccept', [raw])[0]
    require(result['allowed'], f'local mempool admission failed: {result}')
    return node.rpc('sendrawtransaction', raw)


def compare(node, signer, mine_address, count):
    leaves = sorted(sha(f'disposable opening {count}/{i}'.encode()) for i in range(count))
    plain_script = short_field(signer.pub) + b'\xac'
    roster_script = DROP_SLOTS + plain_script
    packed_coin = fund(node, roster_script)
    chain_coin = fund(node, plain_script)
    node.rpc('generatetoaddress', 1, mine_address)
    prev = node.rpc('gettxout', packed_coin[0], packed_coin[1])
    prev_spk = bytes.fromhex(prev['scriptPubKey']['hex'])
    raw, packed_change = signed_spend(signer, packed_coin, roster_script, leaves + [b''] * (SLOTS - count), roster_marker(leaves), FEE * count)
    packed_id = submit(node, raw)
    chain_ids = []
    for leaf in leaves:
        raw, change = signed_spend(signer, chain_coin, plain_script, [], marker(leaf), FEE)
        chain_id = submit(node, raw)
        chain_ids.append(chain_id)
        chain_coin = chain_id, 1, change
    require(packed_change == chain_coin[2] == FUND_SAT - FEE * count, 'fee parity')
    block_hash = node.rpc('generatetoaddress', 1, mine_address)[0]
    block = node.rpc('getblock', block_hash, 2)
    by_id = {tx['txid']: tx for tx in block['tx']}
    packed = by_id[packed_id]
    chain = [by_id[txid] for txid in chain_ids]
    require(unpack_confirmed(packed, prev_spk) == leaves, 'packed readback')
    require([tx['vout'][0]['scriptPubKey']['hex'] for tx in chain] == [marker(x).hex() for x in leaves], 'chain readback')
    negative = negative_controls(packed, prev_spk, leaves)
    chain_weight = sum(tx['weight'] for tx in chain)
    require(packed['weight'] < chain_weight, 'candidate does not reduce publication weight in fixture')
    return {'rungs': count, 'equal_total_fee_sat': count * FEE, 'block': block_hash, 'height': block['height'], 'packed_txid': packed_id, 'packed_wtxid': packed['hash'], 'packed_weight_WU': packed['weight'], 'chain_weight_WU': chain_weight, 'saved_publication_WU': chain_weight - packed['weight'], 'packed_wire_B': packed['size'], 'chain_wire_B': sum(tx['size'] for tx in chain), 'recovered_digests': len(leaves), 'malformed_readbacks_refused': negative}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-0412-') as tmp:
        directory = Path(tmp)
        signer = Signer(directory)
        node = Node(directory)
        try:
            info = node.rpc('getnetworkinfo')
            node.rpc('createwallet', 'roster')
            mine_address = node.rpc('getnewaddress', '', 'bech32')
            node.rpc('generatetoaddress', 101, mine_address)
            results = [compare(node, signer, mine_address, n) for n in (2, 9)]
        finally:
            node.close()
    print(json.dumps({'result': 'PASS', 'core_version': info['version'], 'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'rows': results, 'scope': 'Standard-policy local regtest publication from prefunded P2WSH inputs. Both layouts are mined together. Funding setup, full CR-F recovery, reorg indexing, signer support and network propagation are unmeasured. OpenSSL creates fresh disposable signatures, so observed weights can vary slightly.', 'verify_cmd': 'python3 implementation/crypto/dormant_witness_backed_fee_ladder.py'}, sort_keys=True))


if __name__ == '__main__':
    main()
