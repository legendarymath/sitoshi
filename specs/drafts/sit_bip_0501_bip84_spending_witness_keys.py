"""SIT-BIP-0501 research draft. BIP84 recovery at spending-key disclosure.

Scope. This optional relation covers a payment whose inputs are all native
P2WPKH. The verifier has the ordinary signed transaction, the previous outputs
from its validation view, and the existing T2721 statement digest for that
payment. Apply ordinary Bitcoin validation, including ECDSA, independently.

Public proof instance. Use a distinct circuit identifier for this relation.
Following the T2721 digest, absorb CompactSize(input count) and each 33-byte
compressed witness key in transaction input order into the proof transcript.
Make these same keys public inputs to the circuit. Read each key from item 1
of the corresponding two-item witness. Retain repeated keys at every position.
The transcript prefix below defines the circuit identifier including its final
zero byte. All of these bytes can be reconstructed by the verifier.

Private relation. Retain the seed, allowed derivation paths and all existing
seed and payment constraints. For each input, constrain the full compressed
encoding of its derived point, including parity, to equal its public key.
Ordinary validation establishes HASH160 of that key equals the spent program.
A hash collision could make the original script relation accept a different
derived key. The new relation deliberately requires the actual spending key.

Use this profile when the ordinary signed spend is available for validation.
An earlier commitment phase must keep its existing disclosure policy. Proof
transport and activation are separate design work. This draft assigns no
witness version, adds no P2WPKH stack item and changes no spend eligibility.
"""
import hashlib
import hmac
import json
import re
import socket
import subprocess
import tempfile
from decimal import Decimal

from z3 import BitVecSort, BitVecs, Function, Solver, sat, unsat


DOMAIN = b'Sitoshi/0501/BIP84/spending-witness-keys/v1\x00'
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
HARD = 1 << 31
ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'


def hash160(data):
    return hashlib.new('ripemd160', hashlib.sha256(data).digest()).digest()


def compact_size(n):
    if n < 253:
        return bytes([n])
    for size, prefix in ((2, 253), (4, 254), (8, 255)):
        if n < 1 << (8 * size):
            return bytes([prefix]) + n.to_bytes(size, 'little')
    raise ValueError('count overflow')


def public_instance(statement_digest, keys):
    if len(statement_digest) != 32 or not keys:
        raise ValueError('statement or input count')
    if any(len(key) != 33 or key[0] not in (2, 3) for key in keys):
        raise ValueError('compressed spending key required')
    return DOMAIN + statement_digest + compact_size(len(keys)) + b''.join(keys)


def extract_keys(tx, coins):
    keys = []
    used = set()
    for vin in tx['vin']:
        point = (vin['txid'], vin['vout'])
        if point in used or point not in coins:
            raise ValueError('previous output')
        used.add(point)
        items = vin.get('txinwitness', [])
        if vin['scriptSig']['hex'] or len(items) != 2:
            raise ValueError('native P2WPKH witness required')
        key = bytes.fromhex(items[1])
        if len(key) != 33 or key[0] not in (2, 3):
            raise ValueError('compressed key')
        if coins[point] != b'\x00\x14' + hash160(key):
            raise ValueError('spending key does not match previous output')
        keys.append(key)
    if not keys:
        raise ValueError('empty payment')
    return keys


def check_relation():
    key, witness = BitVecs('derived witness', 264)
    hash_key = Function('hash160', BitVecSort(264), BitVecSort(160))
    program, = BitVecs('program', 160)
    core = hash_key(witness) == program
    original = hash_key(key) == program
    checks = (([core, key == witness, ~original], unsat),
              ([original, key == witness, ~core], unsat),
              ([core, original, key != witness], sat))
    for constraints, expected in checks:
        solver = Solver()
        solver.add(*constraints)
        assert solver.check() == expected


def wif(secret):
    payload = b'\xef' + secret.to_bytes(32, 'big') + b'\x01'
    check = hashlib.sha256(hashlib.sha256(payload).digest()).digest()[:4]
    value = int.from_bytes(payload + check, 'big')
    digits = []
    while value:
        value, digit = divmod(value, 58)
        digits.append(ALPHABET[digit])
    return ''.join(reversed(digits))


def key_info(rpc, secret):
    descriptor = rpc('getdescriptorinfo', 'wpkh(' + wif(secret) + ')')['descriptor']
    match = re.fullmatch(r'wpkh\(([0-9a-f]{66})\)#[a-z0-9]{8}', descriptor)
    assert match, 'Core did not return a compressed public descriptor'
    return bytes.fromhex(match.group(1)), descriptor


def derive(rpc, seed, path):
    node = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    secret = int.from_bytes(node[:32], 'big')
    chain = node[32:]
    assert 0 < secret < ORDER
    for index in path:
        if index & HARD:
            data = b'\x00' + secret.to_bytes(32, 'big')
        else:
            data = key_info(rpc, secret)[0]
        child = hmac.digest(chain, data + index.to_bytes(4, 'big'), 'sha512')
        tweak = int.from_bytes(child[:32], 'big')
        secret = (secret + tweak) % ORDER
        if tweak >= ORDER or secret == 0:
            raise ValueError('invalid child at this exact fixture path')
        chain = child[32:]
    pub, desc = key_info(rpc, secret)
    return wif(secret), pub, rpc('deriveaddresses', desc)[0]


def experiment(rpc):
    seed = hashlib.sha512(b'Sitoshi public regtest spending-witness fixture').digest()
    account = [84 | HARD, 1 | HARD, HARD]
    a, b, change = [derive(rpc, seed, account + suffix)
                    for suffix in ([0, 0], [0, 1], [1, 0])]
    funding = rpc('generatetoaddress', 2, a[2]) + rpc('generatetoaddress', 1, b[2])
    rpc('generatetoaddress', 101, change[2])
    coins, inputs, balance = {}, [], Decimal(0)
    for block_hash, record in zip(funding, (a, a, b)):
        reward = rpc('getblock', block_hash, 2)['tx'][0]
        matches = [v for v in reward['vout'] if v['scriptPubKey'].get('address') == record[2]]
        assert len(matches) == 1
        index = matches[0]['n']
        utxo = rpc('gettxout', reward['txid'], index, False)
        assert utxo['coinbase'] and utxo['confirmations'] >= 100
        inputs.append({'txid': reward['txid'], 'vout': index})
        coins[reward['txid'], index] = bytes.fromhex(utxo['scriptPubKey']['hex'])
        balance += Decimal(str(utxo['value']))
    value = format(balance - Decimal('0.00001000'), '.8f')
    raw = rpc('createrawtransaction', inputs, [{change[2]: value}])
    signed = rpc('signrawtransactionwithkey', raw, [a[0], b[0]])
    assert signed['complete'] and rpc('testmempoolaccept', [signed['hex']])[0]['allowed']
    txid = rpc('sendrawtransaction', signed['hex'])
    block = rpc('generatetoaddress', 1, change[2])[0]
    assert rpc('getbestblockhash') == block
    tx, = [t for t in rpc('getblock', block, 2)['tx'] if t['txid'] == txid]
    assert [(v['txid'], v['vout']) for v in tx['vin']] == list(coins)
    keys = extract_keys(tx, coins)
    derived = [a[1], a[1], b[1]]
    assert keys == derived and len(set(keys)) == 2 and len(coins) == 3
    assert all(coins[p] == b'\x00\x14' + hash160(k) for p, k in zip(coins, derived))
    # This sentinel tests composition only. T2721 supplies the real digest at integration.
    sentinel = bytes(range(32))
    instance = public_instance(sentinel, keys)
    swapped = [keys[0], keys[2], keys[1]]
    parity = bytes([keys[0][0] ^ 1]) + keys[0][1:]
    for changed in (swapped, keys[:-1], [parity, *keys[1:]], [change[1], *keys[1:]]):
        assert changed != derived and public_instance(sentinel, changed) != instance
    assert public_instance(sentinel[::-1], keys) != instance
    assert compact_size(252) == b'\xfc' and compact_size(253) == b'\xfd\xfd\x00'
    bad = json.loads(json.dumps(tx))
    bad['vin'][0]['txinwitness'][1] = b[1].hex()
    try:
        extract_keys(bad, coins)
    except ValueError as err:
        assert str(err) == 'spending key does not match previous output'
    else:
        raise AssertionError('accepted a spending key from another program')
    print(json.dumps({'status': 'verified', 'core_version': rpc('getnetworkinfo')['version'],
                      'confirmed_txid': txid, 'active_block': block, 'inputs': len(keys),
                      'distinct_keys': len(set(keys)), 'ordered_public_key_bytes': sum(map(len, keys)),
                      'additional_key_payload_bytes': 0, 'private_hash160_calls_in_original_loop': len(derived),
                      'private_hash160_calls_in_key_equality_loop': 0, 'z3_checks': 3,
                      'scope': 'Cleartext derivation, confirmed spend and relation implication. Transcript serialization tested with a sentinel digest. Full proof bytes and prover or verifier CPU unmeasured.'}))


def main():
    check_relation()
    with tempfile.TemporaryDirectory(prefix='sitoshi-witness-keys-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        flags = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(port)]
        proc = subprocess.Popen(['bitcoind', *flags, '-listen=0', '-connect=0', '-dnsseed=0', '-printtoconsole=0'], stdout=subprocess.DEVNULL)
        def rpc(method, *args):
            values = [a if isinstance(a, str) else json.dumps(a) for a in args]
            result = subprocess.run(['bitcoin-cli', *flags, '-rpcwait', '-rpcwaittimeout=30', method, *values], capture_output=True, text=True, timeout=90)
            if result.returncode:
                raise RuntimeError(method + ' failed: ' + result.stderr.strip())
            output = result.stdout.strip()
            return json.loads(output) if output[:1] in ('{', '[') else output
        try:
            rpc('getblockchaininfo')
            experiment(rpc)
        finally:
            if proc.poll() is None:
                try:
                    rpc('stop')
                finally:
                    try:
                        proc.wait(timeout=15)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()


if __name__ == '__main__':
    main()
