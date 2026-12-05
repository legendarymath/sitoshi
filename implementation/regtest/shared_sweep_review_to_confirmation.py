"""Carry a shared-authority wallet review through a funded Bitcoin Core spend.

Core enforces the four ordinary key-path spends. The detached ML-DSA receipt
exercises the host approval boundary for SIT-BIP-0103. Its framing is local to
this benchmark. Run from the repository root with Bitcoin Core and oqs on PATH.
"""

import hashlib
import json
import os
import socket
import struct
import subprocess
import tempfile
from contextlib import contextmanager
from dataclasses import dataclass
from decimal import Decimal
from pathlib import Path

import oqs


PROFILE = 'ML-DSA-44'
DOMAIN = b'Sitoshi/host-review-fixture/v1\x00'
SAT = Decimal(100_000_000)
RESULT = Path(__file__).resolve().parents[2] / 'benchmarks/shared_sweep_review_to_confirmation.json'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sats(amount):
    exact = Decimal(str(amount)) * SAT
    require(exact == exact.to_integral_value(), 'fractional satoshi')
    return int(exact)


def btc(value):
    return format(Decimal(value) / SAT, '.8f')


def frame(data):
    return struct.pack('<I', len(data)) + data


def digest(data):
    return hashlib.sha256(data).digest()


@contextmanager
def isolated_core():
    with tempfile.TemporaryDirectory(prefix='sitoshi-review-') as directory:
        with socket.socket() as port_picker:
            port_picker.bind(('127.0.0.1', 0))
            port = port_picker.getsockname()[1]
        options = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
        daemon = [os.environ.get('BITCOIND', 'bitcoind'), *options, '-listen=0', '-connect=0', '-discover=0', '-server=1', '-fallbackfee=0.00002', '-printtoconsole=0']
        proc = subprocess.Popen(daemon)

        def rpc(method, *args, wallet=False):
            cli = [os.environ.get('BITCOIN_CLI', 'bitcoin-cli'), *options, '-rpcwait', '-rpcwaittimeout=25']
            if wallet:
                cli.append('-rpcwallet=review')
            encoded = [arg if isinstance(arg, str) else json.dumps(arg) for arg in args]
            result = subprocess.run([*cli, method, *encoded], text=True, capture_output=True, timeout=45)
            if result.returncode:
                raise RuntimeError(f'{method}: {result.stderr.strip()}')
            value = result.stdout.strip()
            if value.startswith(('{', '[')) or value in ('null', 'true', 'false'):
                return json.loads(value, parse_float=Decimal)
            return value

        try:
            rpc('getblockchaininfo')
            rpc('createwallet', 'review')
            yield rpc
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


@dataclass(frozen=True)
class Coin:
    txid: str
    index: int
    value: int
    script: bytes

    def encode(self):
        return bytes.fromhex(self.txid)[::-1] + struct.pack('<IQ', self.index, self.value) + frame(self.script)


@dataclass(frozen=True)
class Review:
    unsigned: bytes
    coins: tuple
    authority: bytes
    destination: str
    payment: int

    def receipt_message(self):
        return (DOMAIN + frame(PROFILE.encode('ascii')) + frame(self.authority) + frame(self.unsigned)
                + struct.pack('<I', len(self.coins)) + b''.join(coin.encode() for coin in self.coins))

    def display(self):
        return {'destination': self.destination, 'payment_sat': self.payment,
                'fee_sat': sum(coin.value for coin in self.coins) - self.payment,
                'inputs': len(self.coins), 'shared_authority_profile': PROFILE,
                'shared_authority_sha256': digest(self.authority).hex()}


def review_transaction(rpc, raw, enrolled_scripts, public_key):
    tx = rpc('decoderawtransaction', raw, False)
    require(len(tx['vout']) == 1, 'fixture requires one payment and no change')
    coins = []
    for entry in tx['vin']:
        require(entry['scriptSig']['hex'] == '', 'expected unsigned native SegWit input')
        prev = rpc('gettxout', entry['txid'], entry['vout'], True)
        require(prev and prev['confirmations'] >= 1, 'confirmed unspent funding output required')
        script = prev['scriptPubKey']['hex']
        require(enrolled_scripts.get(script) == public_key, 'funding script is outside the enrolled authority')
        coins.append(Coin(entry['txid'], entry['vout'], sats(prev['value']), bytes.fromhex(script)))
    require(len(set((c.txid, c.index) for c in coins)) == len(coins), 'duplicate input')
    output = tx['vout'][0]
    return Review(bytes.fromhex(raw), tuple(coins), public_key, output['scriptPubKey']['address'], sats(output['value']))


def exercise(rpc, signer, verifier):
    def fresh_address():
        return rpc('getnewaddress', '', 'bech32m', wallet=True)

    public_key = signer.generate_keypair()
    authorities = {}
    destinations = {}
    for index in range(4):
        address = fresh_address()
        script = rpc('getaddressinfo', address, wallet=True)['scriptPubKey']
        require(script.startswith('5120') and len(script) == 68, 'expected Taproot output key')
        authorities[script] = public_key
        destinations[address] = btc(40_000 + index * 1_000)
    require(len(authorities) == 4, 'enrollment must contain four distinct output keys')
    miner = fresh_address()
    rpc('generatetoaddress', 101, miner)
    funding_id = rpc('sendmany', '', destinations, wallet=True)
    funding_block = rpc('generatetoaddress', 1, miner)[0]
    funding = rpc('getrawtransaction', funding_id, True, funding_block)
    inputs = [{'txid': funding_id, 'vout': output['n']} for output in funding['vout'] if output['scriptPubKey']['hex'] in authorities]
    require(len(inputs) == 4, 'missing funded input')
    destination = fresh_address()
    intended_fee = 1200
    payment = sum(sats(v) for v in destinations.values()) - intended_fee

    def unsigned(ordered_inputs, amount):
        return rpc('createrawtransaction', ordered_inputs, [{destination: btc(amount)}], 0, True)

    raw = unsigned(inputs, payment)
    review = review_transaction(rpc, raw, authorities, public_key)
    screen = review.display()
    require(screen['destination'] == destination and screen['payment_sat'] == payment, 'payment display mismatch')
    require(screen['fee_sat'] == intended_fee and screen['inputs'] == 4, 'input or fee display mismatch')
    require(screen['shared_authority_sha256'] == digest(public_key).hex(), 'displayed authority mismatch')
    message = review.receipt_message()
    signature = signer.sign(message)

    def approves(candidate):
        return bool(verifier.verify(candidate.receipt_message(), signature, public_key))

    require(approves(review), 'original review failed')
    revisions = {
        'payment_reduced_one_sat': review_transaction(rpc, unsigned(inputs, payment - 1), authorities, public_key),
        'reversed_inputs': review_transaction(rpc, unsigned(list(reversed(inputs)), payment), authorities, public_key),
        'reversed_prevout_records_only': Review(review.unsigned, tuple(reversed(review.coins)), public_key, destination, payment),
    }
    controls = {name: approves(candidate) for name, candidate in revisions.items()}
    require(not any(controls.values()), f'receipt accepted a revision: {controls}')

    # Pass the bytes held by the reviewed object directly to the Core signer.
    signed = rpc('signrawtransactionwithwallet', review.unsigned.hex(), [], 'DEFAULT', wallet=True)
    require(signed['complete'], 'Core signer did not finish')
    decoded = rpc('decoderawtransaction', signed['hex'], True)
    witnesses = [entry['txinwitness'] for entry in decoded['vin']]
    require(len(witnesses) == 4 and all(len(w) == 1 and len(bytes.fromhex(w[0])) == 64 for w in witnesses), 'expected four default key-path signatures')
    expected_txid = digest(digest(review.unsigned))[::-1].hex()
    require(decoded['txid'] == expected_txid, 'Core signer changed the reviewed base transaction')
    policy = rpc('testmempoolaccept', [signed['hex']])[0]
    require(policy['allowed'], f'Core policy: {policy}')
    require(sats(policy['fees']['base']) == screen['fee_sat'], 'mempool fee differs from reviewed fee')
    require(approves(review), 'approval failed at broadcast boundary')
    txid = rpc('sendrawtransaction', signed['hex'])
    block = rpc('generatetoaddress', 1, miner)[0]
    mined = rpc('getrawtransaction', txid, True, block)
    require(txid == expected_txid and mined['hex'] == signed['hex'], 'confirmed bytes differ from submitted spend')
    # Core strips signature data to construct a PSBT from the confirmed bytes.
    psbt = rpc('converttopsbt', mined['hex'], True, True)
    base = rpc('decodepsbt', psbt)['tx']
    require(base['txid'] == expected_txid, 'confirmed PSBT transaction identity mismatch')
    # A v0 PSBT carries the entire unsigned transaction in its global map.
    import base64
    from io import BytesIO
    stream = BytesIO(base64.b64decode(psbt, validate=True))
    require(stream.read(5) == b'psbt\xff', 'PSBT magic')

    def compact():
        prefix = stream.read(1)
        require(len(prefix) == 1, 'truncated CompactSize')
        first = prefix[0]
        if first < 253:
            return first
        size = {253: 2, 254: 4, 255: 8}[first]
        field = stream.read(size)
        require(len(field) == size, 'truncated CompactSize payload')
        return int.from_bytes(field, 'little')

    globals_map = {}
    while True:
        length = compact()
        if length == 0:
            break
        key = stream.read(length)
        value_length = compact()
        value = stream.read(value_length)
        require(len(key) == length and len(value) == value_length and key not in globals_map, 'malformed PSBT global field')
        globals_map[key] = value
    require(globals_map.get(b'\x00') == review.unsigned, 'confirmed base bytes differ from reviewed bytes')
    return {'schema': 1, 'scope': 'Host review with detached ML-DSA approval; Core validates ordinary Taproot key-path spends.',
            'core': rpc('getnetworkinfo')['subversion'], 'liboqs': oqs.oqs_version(), 'display': screen,
            'confirmed_block': block, 'txid': txid, 'wtxid': mined['hash'], 'confirmed_weight_wu': mined['weight'],
            'confirmed_vsize': mined['vsize'], 'funding_txid': funding_id, 'core_policy_fee_sat': sats(policy['fees']['base']),
            'confirmed_base_matches_review': True, 'receipt_accepted_revisions': controls,
            'schnorr_witness_bytes': [len(bytes.fromhex(w[0])) for w in witnesses],
            'detached_signature_bytes': len(signature), 'receipt_message_hex': message.hex(),
            'receipt_signature_hex': signature.hex(), 'authority_pk_hex': public_key.hex(), 'confirmed_tx_hex': mined['hex']}


def main():
    with isolated_core() as rpc, oqs.Signature(PROFILE) as signer, oqs.Signature(PROFILE) as verifier:
        result = exercise(rpc, signer, verifier)
    RESULT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=RESULT.parent, delete=False, encoding='utf-8') as file:
        json.dump(result, file, indent=2)
        file.write('\n')
        temporary = Path(file.name)
    os.replace(temporary, RESULT)
    print('PASS', result['core'], result['display'], result['confirmed_weight_wu'], 'WU', result['receipt_accepted_revisions'], RESULT)


if __name__ == '__main__':
    main()
