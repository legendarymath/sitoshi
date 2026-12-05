"""Measure exact receipt storage for two conflicting, fully signed sweep alternatives.

Core validates Taproot key-path spends. ML-DSA authenticates a wallet storage
manifest. Its domain is specific to this experiment. One enrolled public key
is kept outside the measured slot. Each image holds both alternatives, their
fees, the common input-set commitment, the cap and a corruption checksum.
"""
import hashlib
import io
import json
import os
import socket
import struct
import subprocess
import sys
import tempfile
from decimal import Decimal
from pathlib import Path

import oqs


LIMIT = 8192
CAP = 10280
FEES = (6000, CAP)
SIZES = (2, 8, 16, 32)
DOMAIN = b'Sitoshi/0103/storage-trial/v1\x00'
HEADER = struct.Struct('<4sB32s32sQHB')
ENTRY = struct.Struct('<Q32sHI')
U64 = struct.Struct('<Q')
FULL, WITNESSES = 0, 1


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def digest(data):
    return hashlib.sha256(data).digest()


def take(stream, size):
    data = stream.read(size)
    require(len(data) == size, 'truncated receipt image')
    return data


def sat(amount):
    scaled = Decimal(str(amount)) * 100_000_000
    require(scaled == scaled.to_integral_value(), 'fractional satoshi')
    return int(scaled)


def message(pk, group, cap, fee, wire_hash):
    return DOMAIN + digest(pk) + group + U64.pack(cap) + U64.pack(fee) + wire_hash


def rebuild(unsigned, signatures, count):
    require(len(unsigned) >= 10 and len(signatures) == 64 * count, 'wrong template or witness length')
    witness = b''.join(b'\x01\x40' + signatures[i:i + 64] for i in range(0, len(signatures), 64))
    return unsigned[:4] + b'\x00\x01' + unsigned[4:-4] + witness + unsigned[-4:]


def encode(mode, pk, group, count, records):
    body = bytearray(HEADER.pack(b'SWR1', mode, digest(pk), group, CAP, count, len(records)))
    for row in records:
        stored = row['wire'] if mode == FULL else row['schnorr']
        pq = row['pq']
        body.extend(ENTRY.pack(row['fee'], digest(row['wire']), len(pq), len(stored)))
        body.extend(pq)
        body.extend(stored)
    return bytes(body) + digest(body)


def recover(image, pk, templates):
    require(len(image) <= LIMIT and len(image) >= HEADER.size + 32, 'slot size')
    body = image[:-32]
    require(digest(body) == image[-32:], 'image checksum')
    stream = io.BytesIO(body)
    magic, mode, key_id, group, cap, count, rows = HEADER.unpack(take(stream, HEADER.size))
    require(magic == b'SWR1' and mode in (FULL, WITNESSES) and key_id == digest(pk), 'slot identity')
    require(cap == CAP and count in SIZES and rows == len(FEES), 'slot policy')
    if mode == WITNESSES:
        require(len(templates) == rows, 'missing unsigned transaction')
    recovered = []
    with oqs.Signature('ML-DSA-44') as verifier:
        for index in range(rows):
            fee, expected_hash, pq_size, stored_size = ENTRY.unpack(take(stream, ENTRY.size))
            require(fee == FEES[index] and fee <= cap, 'unexpected alternative fee')
            require(pq_size == verifier.details['length_signature'], 'ML-DSA width')
            pq = take(stream, pq_size)
            stored = take(stream, stored_size)
            wire = stored if mode == FULL else rebuild(templates[index], stored, count)
            require(digest(wire) == expected_hash, 'signed transaction commitment')
            require(verifier.verify(message(pk, group, cap, fee, expected_hash), pq, pk), 'detached approval')
            recovered.append((wire, pq))
    require(not stream.read(1), 'trailing slot bytes')
    return recovered


def refused(action, reason):
    try:
        action()
    except ValueError as exc:
        require(str(exc) == reason, f'expected {reason}, got {exc}')
        return
    raise AssertionError('accepted: ' + reason)


def reader(directory):
    pk = (directory / 'enrolled.pk').read_bytes()
    for slot in sorted(directory.glob('*.slot')):
        mode, n = map(int, slot.stem.split('-'))
        image = slot.read_bytes()
        templates = [(directory / f'{n}-{i}.unsigned').read_bytes() for i in range(2)] if mode == WITNESSES else []
        rows = recover(image, pk, templates)
        for i, (wire, pq) in enumerate(rows):
            (directory / f'{slot.stem}-{i}.recovered').write_bytes(wire + pq)
        if mode == WITNESSES:
            refused(lambda: recover(image, pk, templates[::-1]), 'signed transaction commitment')
            changed = bytearray(templates[0])
            changed[-1] ^= 1
            refused(lambda: recover(image, pk, [bytes(changed), templates[1]]), 'signed transaction commitment')
            refused(lambda: recover(image, pk, []), 'missing unsigned transaction')
        refused(lambda: recover(image[:-1], pk, templates), 'image checksum')
        # A rewritten public checksum cannot make a damaged PQ receipt valid.
        damaged = bytearray(image[:-32])
        damaged[HEADER.size + ENTRY.size] ^= 1
        refused(lambda: recover(bytes(damaged) + digest(damaged), pk, templates), 'detached approval')


class Core:
    def __init__(self, directory):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        self.args = ['-regtest', '-datadir=' + str(directory), f'-rpcport={port}']
        self.proc = subprocess.Popen(['bitcoind', *self.args, '-server=1', '-listen=0', '-connect=0', '-printtoconsole=0', '-fallbackfee=0.00002000'], stdout=subprocess.DEVNULL)

    def call(self, method, *args, wallet=False, wait=False):
        flags = (['-rpcwallet=survey'] if wallet else []) + (['-rpcwait', '-rpcwaittimeout=40'] if wait else [])
        values = [arg if isinstance(arg, str) else json.dumps(arg, separators=(',', ':')) for arg in args]
        proc = subprocess.run(['bitcoin-cli', *self.args, *flags, method, *values], capture_output=True, text=True, timeout=60)
        if proc.returncode:
            raise RuntimeError(method + ' ' + proc.stderr.strip())
        raw = proc.stdout.strip()
        try:
            return json.loads(raw, parse_float=Decimal)
        except json.JSONDecodeError:
            return raw

    def close(self):
        try:
            if self.proc.poll() is None:
                self.call('stop')
        finally:
            try:
                self.proc.wait(timeout=15)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait()


def deposits(core):
    core.call('createwallet', 'survey')
    mine = core.call('getnewaddress', '', 'bech32m', wallet=True)
    core.call('generatetoaddress', 101, mine)
    addresses = [core.call('getnewaddress', '', 'bech32m', wallet=True) for _ in range(max(SIZES))]
    require(len(set(addresses)) == len(addresses), 'reused deposit key')
    funding = core.call('sendmany', '', {address: '0.00100000' for address in addresses}, wallet=True)
    core.call('generatetoaddress', 1, mine)
    coins = core.call('listunspent', 1, 1, addresses, wallet=True)
    by_address = {coin['address']: coin for coin in coins if coin['txid'] == funding}
    ordered = [by_address[address] for address in addresses]
    require(all(coin['scriptPubKey'].startswith('5120') and len(coin['scriptPubKey']) == 68 for coin in ordered), 'expected P2TR funding')
    return ordered, mine


def issue(core, signer, pk, coins, recipient, group, fee):
    inputs = [{'txid': coin['txid'], 'vout': coin['vout'], 'sequence': 4294967293} for coin in coins]
    output_sat = sum(sat(coin['amount']) for coin in coins) - fee
    amount = format(Decimal(output_sat).scaleb(-8), '.8f')
    unsigned = core.call('createrawtransaction', inputs, [{recipient: amount}])
    signed = core.call('signrawtransactionwithwallet', unsigned, wallet=True)
    require(signed['complete'], 'incomplete Core signing')
    decoded = core.call('decoderawtransaction', signed['hex'])
    vins = decoded['vin']
    require([(v['txid'], v['vout']) for v in vins] == [(c['txid'], c['vout']) for c in coins], 'input identity')
    require(len(decoded['vout']) == 1 and decoded['vout'][0]['scriptPubKey']['address'] == recipient and sat(decoded['vout'][0]['value']) == output_sat, 'recipient or value')
    require(all(len(v['txinwitness']) == 1 and len(v['txinwitness'][0]) == 128 for v in vins), 'expected DEFAULT key-path signatures')
    witness = b''.join(bytes.fromhex(v['txinwitness'][0]) for v in vins)
    wire, template = bytes.fromhex(signed['hex']), bytes.fromhex(unsigned)
    require(rebuild(template, witness, len(coins)) == wire, 'Core witness reconstruction')
    result, = core.call('testmempoolaccept', [signed['hex']])
    require(result.get('allowed') and result['wtxid'] == decoded['hash'] and sat(result['fees']['base']) == fee, str(result))
    pq = signer.sign(message(pk, group, CAP, fee, digest(wire)))
    return {'fee': fee, 'wire': wire, 'unsigned': template, 'schnorr': witness, 'pq': pq}


def experiment(core, directory):
    coins, recipient = deposits(core)
    report, expected = [], {}
    with oqs.Signature('ML-DSA-44') as signer:
        pk = signer.generate_keypair()
        (directory / 'enrolled.pk').write_bytes(pk)
        for n in SIZES:
            selected = coins[:n]
            group = digest(b''.join(bytes.fromhex(c['txid'])[::-1] + struct.pack('<I', c['vout']) for c in selected))
            records = [issue(core, signer, pk, selected, recipient, group, fee) for fee in FEES]
            require(records[0]['unsigned'] != records[1]['unsigned'], 'identical alternatives')
            for i, row in enumerate(records):
                (directory / f'{n}-{i}.unsigned').write_bytes(row['unsigned'])
            result = {'inputs': n, 'signed_tx_bytes': [len(r['wire']) for r in records], 'exact_signature_bytes_for_both': sum(len(r['pq']) + len(r['schnorr']) for r in records)}
            for mode, name in [(FULL, 'self_contained'), (WITNESSES, 'host_returns_unsigned')]:
                image = encode(mode, pk, group, n, records)
                fits = len(image) <= LIMIT
                result[name] = {'encoded_bytes': len(image), 'fits_slot_payload': fits}
                if fits:
                    stem = f'{mode}-{n}'
                    (directory / (stem + '.slot')).write_bytes(image)
                    expected.update({f'{stem}-{i}.recovered': r['wire'] + r['pq'] for i, r in enumerate(records)})
            report.append(result)
    # This interpreter starts without the ML-DSA secret key or access to a
    # signing API in the reader path. Original signed bytes stay in the parent.
    subprocess.run([sys.executable, os.path.abspath(__file__), '--read', str(directory)], check=True, timeout=60)
    require(expected and set(expected) == {p.name for p in directory.glob('*.recovered')}, 'incomplete recovery')
    for filename, original in expected.items():
        require((directory / filename).read_bytes() == original, 'release differs from original')
    require(any(r['host_returns_unsigned']['fits_slot_payload'] and not r['self_contained']['fits_slot_payload'] for r in report), 'no capacity distinction in tested sizes')
    require(report[-1]['exact_signature_bytes_for_both'] > LIMIT, 'largest signature set still fits')
    return {'schema': 'sitoshi/signed-sweep-receipt-capacity/1', 'core_version': core.call('getnetworkinfo')['version'], 'liboqs': oqs.oqs_version(), 'slot_bytes': LIMIT, 'enrolled_public_key_bytes_outside_slot': len(pk), 'alternative_fees_sat': FEES, 'exact_recoveries_across_encodings': len(expected), 'rows': report, 'scope': 'Two conflicting alternatives presented individually to Core. The detached ML-DSA signature authenticates the storage manifest. Payload sizes exclude any device-specific flash metadata. Physical power cuts and SIT-BIP-0103 consensus enforcement are outside this trial.'}


def main():
    with tempfile.TemporaryDirectory(prefix='survey-signed-capacity-') as tmp:
        root = Path(tmp)
        node, receipts = root / 'core', root / 'receipts'
        node.mkdir()
        receipts.mkdir()
        core = Core(node)
        try:
            core.call('getblockchaininfo', wait=True)
            result = experiment(core, receipts)
        finally:
            core.close()
        print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == '--read':
        reader(Path(sys.argv[2]))
    else:
        main()
