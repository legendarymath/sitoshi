"""SIT-BIP-0501 research draft. Confirmed BIP84 payment statement, profile 1.

Public inputs are the Bitcoin genesis block hash, a canonical unsigned base
transaction T, and its input coins in vin order. Resolve each outpoint in the
confirmed UTXO view of one active tip. The tip identifies the observation and
is excluded from the digest so an unrelated confirmation preserves the claim.
Recheck the coins against the active view when evaluating a claim.

This profile accepts transaction version 2, empty scriptSigs, no witness in T,
1..64 distinct native P2WPKH inputs, and one or more outputs. The private
witness evaluated here is a 64-byte seed and one non-hardened receiving index
per input. Each coin script must equal the BIP84 script derived at
m/84'/1'/0'/0/index on regtest. Repeated indices are allowed. The digest does
not contain a seed, index list, extended key, or tip height.

Preimage in order: 32 genesis hash bytes in Bitcoin serialization order,
CompactSize(len(T)), T, CompactSize(input_count), then each previous CTxOut
serialized as uint64_le(satoshis) || CompactSize(script_length) || script.
Use minimal Bitcoin CompactSize throughout. The digest is BIP340-style tagged
SHA256 with ASCII tag Sitoshi/0501/BIP84ConfirmedPayment/v1. T includes
outpoints, sequences, outputs and locktime. The verifier obtains previous
amounts and scripts from chainstate. A supplied digest must match its result.

This is a cleartext relation evaluator on an isolated synthetic wallet. An
ordinary SIGHASH_ALL witness authorizes the fixture spend. A zero-knowledge
verifier for the private relation and any consensus activation are separate
work. Never supply operational keys to this program.
"""
import base64
import hashlib
import hmac
import json
import shutil
import socket
import struct
import subprocess
import tempfile
import time
import urllib.error
import urllib.request
from decimal import Decimal
from pathlib import Path


TAG = hashlib.sha256(b'Sitoshi/0501/BIP84ConfirmedPayment/v1').digest()
ORDER = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'


class ClaimError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    if n <= 0xffff and n >= 0:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 0xffffffff and n >= 0:
        return b'\xfe' + struct.pack('<I', n)
    return b'\xff' + struct.pack('<Q', n)


def field(data):
    return compact(len(data)) + data


def txout(amount, script):
    return struct.pack('<Q', amount) + field(script)


def satoshis(value):
    scaled = Decimal(value) * 100000000
    require(scaled == scaled.to_integral_value(), 'fractional satoshi')
    return int(scaled)


def hash256(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def base58check(payload):
    data = payload + hash256(payload)[:4]
    zeros = len(data) - len(data.lstrip(b'\x00'))
    value = int.from_bytes(data, 'big')
    digits = []
    while value:
        value, digit = divmod(value, 58)
        digits.append(ALPHABET[digit])
    return '1' * zeros + ''.join(reversed(digits))


class Core:
    def __init__(self, port, cookie):
        self.url = 'http://127.0.0.1:' + str(port)
        self.auth = 'Basic ' + base64.b64encode(cookie).decode('ascii')
        self.http = urllib.request.build_opener(urllib.request.ProxyHandler({}))

    def call(self, method, *params, wallet=None):
        path = '' if wallet is None else '/wallet/' + wallet
        data = json.dumps({'jsonrpc': '1.0', 'id': 'sr1', 'method': method, 'params': params}).encode()
        request = urllib.request.Request(self.url + path, data, {'Authorization': self.auth, 'Content-Type': 'application/json'})
        try:
            with self.http.open(request, timeout=90) as response:
                reply = json.load(response, parse_float=Decimal)
        except urllib.error.HTTPError as error:
            with error:
                reply = json.load(error, parse_float=Decimal)
        if reply.get('error'):
            raise RuntimeError(f"{method} RPC error {reply['error']['code']}")
        return reply['result']


def descriptor(core, seed):
    if len(seed) != 64:
        raise ClaimError('seed length')
    material = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    if not 0 < int.from_bytes(material[:32], 'big') < ORDER:
        raise ClaimError('invalid BIP32 master')
    payload = bytes.fromhex('04358394') + bytes(9) + material[32:] + b'\x00' + material[:32]
    body = 'wpkh(' + base58check(payload) + '/84h/1h/0h/0/*)'
    return body + '#' + core.call('getdescriptorinfo', body)['checksum']


def script_for(core, address):
    info = core.call('validateaddress', address)
    require(info['isvalid'], 'invalid fixture address')
    return bytes.fromhex(info['scriptPubKey'])


def base_tx(coins, outputs, locktime=0):
    data = bytearray(struct.pack('<i', 2) + compact(len(coins)))
    for txid, vout, sequence in coins:
        data.extend(bytes.fromhex(txid)[::-1] + struct.pack('<I', vout) + b'\x00' + struct.pack('<I', sequence))
    data.extend(compact(len(outputs)))
    for amount, script in outputs:
        data.extend(txout(amount, script))
    return bytes(data) + struct.pack('<I', locktime)


def statement(genesis, raw, prevouts):
    preimage = bytes.fromhex(genesis)[::-1] + field(raw) + compact(len(prevouts))
    return hashlib.sha256(TAG + TAG + preimage + b''.join(txout(*coin) for coin in prevouts)).digest()


def evaluate(core, raw, seed, indices, expected=None):
    tx = core.call('decoderawtransaction', raw.hex(), False)
    vin = tx['vin']
    if tx['version'] != 2 or not 1 <= len(vin) <= 64 or not tx['vout'] or len(indices) != len(vin):
        raise ClaimError('transaction profile')
    if any('txid' not in entry or entry['scriptSig']['hex'] for entry in vin):
        raise ClaimError('input profile')
    coins = [(entry['txid'], entry['vout'], entry['sequence']) for entry in vin]
    if len({coin[:2] for coin in coins}) != len(coins):
        raise ClaimError('duplicate outpoint')
    outputs = [(satoshis(out['value']), bytes.fromhex(out['scriptPubKey']['hex'])) for out in tx['vout']]
    if base_tx(coins, outputs, tx['locktime']) != raw:
        raise ClaimError('noncanonical base transaction')
    desc = descriptor(core, seed)
    scripts = {}
    prevouts = []
    tip = core.call('getbestblockhash')
    for (txid, vout, _), index in zip(coins, indices):
        if type(index) is not int or not 0 <= index < 2**31:
            raise ClaimError('receiving index')
        coin = core.call('gettxout', txid, vout, False)
        if coin is None:
            raise ClaimError('confirmed coin unavailable')
        if coin['bestblock'] != tip or coin['confirmations'] < 1:
            raise ClaimError('inconsistent chain view')
        if index not in scripts:
            address, = core.call('deriveaddresses', desc, [index, index])
            scripts[index] = script_for(core, address)
        actual = bytes.fromhex(coin['scriptPubKey']['hex'])
        if len(actual) != 22 or actual[:2] != b'\x00\x14' or actual != scripts[index]:
            raise ClaimError('seed path mismatch')
        prevouts.append((satoshis(coin['value']), actual))
    if core.call('getbestblockhash') != tip:
        raise ClaimError('inconsistent chain view')
    digest = statement(core.call('getblockhash', 0), raw, prevouts)
    if expected is not None and digest != expected:
        raise ClaimError('statement mismatch')
    return digest, prevouts


def rejects(reason, operation):
    try:
        operation()
    except ClaimError as error:
        require(str(error) == reason, f'expected {reason}, got {error}')
        return
    raise RuntimeError('accepted case requiring ' + reason)


def experiment(core):
    require(core.call('getblockchaininfo')['chain'] == 'regtest', 'isolated regtest required')
    core.call('createwallet', 'miner')
    core.call('createwallet', 'signer', False, True)
    seed = hashlib.sha512(b'Sitoshi SR1 public regtest fixture').digest()
    desc = descriptor(core, seed)
    result, = core.call('importdescriptors', [{'desc': desc, 'timestamp': 'now', 'range': [0, 1]}], wallet='signer')
    require(result['success'], 'private fixture descriptor import')
    receiving = core.call('deriveaddresses', desc, [0, 1])
    miner = core.call('getnewaddress', '', 'bech32', wallet='miner')
    destination = script_for(core, miner)
    alternate = script_for(core, core.call('getnewaddress', '', 'bech32', wallet='miner'))
    core.call('generatetoaddress', 103, miner)
    funding = []
    for index in (0, 0, 1):
        txid = core.call('sendtoaddress', receiving[index], '0.01000000', wallet='miner')
        raw = core.call('gettransaction', txid, wallet='miner')['hex']
        decoded = core.call('decoderawtransaction', raw)
        wanted = script_for(core, receiving[index]).hex()
        matches = [out['n'] for out in decoded['vout'] if out['scriptPubKey']['hex'] == wanted and satoshis(out['value']) == 1000000]
        require(len(matches) == 1, 'funding output identification')
        funding.append((txid, matches[0], 0xfffffffd))
    core.call('generatetoaddress', 1, miner)
    first, twin, second = funding
    require(len({item[:2] for item in funding}) == 3, 'distinct funding outpoints')
    outputs = [(1998000, destination)]
    raw = base_tx([first, second], outputs)
    digest, prev = evaluate(core, raw, seed, [0, 1])
    twin_raw = base_tx([twin, second], outputs)
    twin_digest, twin_prev = evaluate(core, twin_raw, seed, [0, 1])
    require(prev == twin_prev and digest != twin_digest, 'equal-value twin binding')
    variants = {
        'equal-value twin': (twin_raw, [0, 1]),
        'input order': (base_tx([second, first], outputs), [1, 0]),
        'destination': (base_tx([first, second], [(1998000, alternate)]), [0, 1]),
        'payment amount': (base_tx([first, second], [(1997999, destination)]), [0, 1]),
        'locktime': (base_tx([first, second], outputs, 1), [0, 1]),
        'sequence': (base_tx([(*first[:2], 0xfffffffc), second], outputs), [0, 1])}
    for changed, indices in variants.values():
        rejects('statement mismatch', lambda: evaluate(core, changed, seed, indices, digest))
    genesis = core.call('getblockhash', 0)
    wrong_prev = [(prev[0][0] + 1, prev[0][1]), prev[1]]
    rejects('statement mismatch', lambda: evaluate(core, raw, seed, [0, 1], statement(genesis, raw, wrong_prev)))
    rejects('statement mismatch', lambda: evaluate(core, raw, seed, [0, 1], statement('00' * 32, raw, prev)))
    rejects('seed path mismatch', lambda: evaluate(core, raw, bytes(64), [0, 1]))
    rejects('seed path mismatch', lambda: evaluate(core, raw, seed, [1, 0]))
    rejects('duplicate outpoint', lambda: evaluate(core, base_tx([first, first], outputs), seed, [0, 0]))
    core.call('generatetoaddress', 1, miner)
    evaluate(core, raw, seed, [0, 1], digest)
    signed = core.call('signrawtransactionwithwallet', raw.hex(), [], 'ALL', wallet='signer')
    require(signed['complete'], 'wallet signing')
    decoded = core.call('decoderawtransaction', signed['hex'])
    require(decoded['txid'] == hash256(raw)[::-1].hex(), 'signed payment base txid')
    for entry in decoded['vin']:
        witness = entry['txinwitness']
        require(len(witness) == 2 and bytes.fromhex(witness[0])[-1] == 1, 'P2WPKH SIGHASH_ALL')
    admission, = core.call('testmempoolaccept', [signed['hex']])
    require(admission['allowed'], 'Core mempool admission')
    txid = core.call('sendrawtransaction', signed['hex'])
    block, = core.call('generatetoaddress', 1, miner)
    require(txid in core.call('getblock', block, 1)['tx'], 'payment inclusion')
    rejects('confirmed coin unavailable', lambda: evaluate(core, raw, seed, [0, 1], digest))
    require(all(core.call('gettxout', *item[:2], False) is None for item in (first, second)), 'designated inputs spent')
    require(core.call('gettxout', *twin[:2], False) is not None, 'unused twin remains spendable')
    return {'status': 'verified', 'core_version': core.call('getnetworkinfo')['version'], 'funded_outpoints': len(funding), 'paid_inputs': len(decoded['vin']), 'digest_bytes': len(digest), 'statement_digest_hex': digest.hex(), 'confirmed_txid': txid, 'confirmed_block': block, 'distinct_template_controls': list(variants), 'equal_previous_txouts': twin_prev == prev, 'unspent_twin': True, 'scope': 'Synthetic cleartext seed evaluator and ordinary Core spend. Full recovery proof bytes and verification cost remain unmeasured.'}


def main():
    binary = shutil.which('bitcoind')
    require(binary is not None, 'bitcoind required')
    with tempfile.TemporaryDirectory(prefix='sr1-bip84-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = [binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0', '-fallbackfee=0.0002', '-printtoconsole=0', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={port}', '-datadir=' + directory]
        proc = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        core = None
        try:
            cookie = Path(directory, 'regtest', '.cookie')
            deadline = time.monotonic() + 55
            while time.monotonic() < deadline:
                require(proc.poll() is None, 'bitcoind startup failed')
                try:
                    probe = Core(port, cookie.read_bytes().strip())
                    probe.call('getblockcount')
                    core = probe
                    break
                except (OSError, RuntimeError, ValueError):
                    time.sleep(0.15)
            require(core is not None, 'regtest RPC startup timeout')
            report = experiment(core)
        finally:
            if proc.poll() is None:
                proc.terminate()
            try:
                proc.wait(timeout=30)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()
        print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
