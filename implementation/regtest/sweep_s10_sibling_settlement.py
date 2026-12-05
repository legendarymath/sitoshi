"""Settle two S10-reviewed siblings together on an isolated Bitcoin Core regtest."""

import base64
import hashlib
import json
import os
from decimal import Decimal
from io import BytesIO
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from urllib.error import HTTPError
from urllib.request import Request, urlopen

import oqs


SAT = 100_000_000
CAP = 10_280
ALG = 'ML-DSA-44'
ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_s10_sibling_settlement.json'
VERSION = struct.pack('<I', 2)
SEQUENCE = bytes.fromhex('fdffffff')
LOCKTIME = bytes(4)


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def sats(value):
    scaled = Decimal(str(value)) * SAT
    check(scaled == scaled.to_integral_value(), 'fractional satoshi from Core')
    return int(scaled)


def u64(value):
    return struct.pack('<Q', value)


def outpoint(txid, index):
    return bytes.fromhex(txid)[::-1] + struct.pack('<I', index)


def txid(raw):
    return hashlib.sha256(hashlib.sha256(raw).digest()).digest()[::-1].hex()


def encode(prevout, outputs):
    body = b''.join(u64(amount) + bytes([len(script)]) + script for amount, script in outputs)
    return VERSION + b'\x01' + prevout + b'\x00' + SEQUENCE + bytes([len(outputs)]) + body + LOCKTIME


def decode(raw):
    # This fixture has one native Taproot input and one to three native Taproot outputs.
    stream = BytesIO(raw)

    def take(n):
        data = stream.read(n)
        if len(data) != n:
            raise ValueError('short transaction')
        return data

    if take(5) != VERSION + b'\x01':
        raise ValueError('transaction profile')
    prevout = take(36)
    if take(5) != b'\x00' + SEQUENCE:
        raise ValueError('input profile')
    count = take(1)[0]
    if not 1 <= count <= 3:
        raise ValueError('output count')
    outputs = []
    for _ in range(count):
        amount = int.from_bytes(take(8), 'little')
        if take(3) != bytes.fromhex('225120'):
            raise ValueError('output profile')
        outputs.append((amount, bytes.fromhex('5120') + take(32)))
    if take(4) != LOCKTIME or stream.read(1):
        raise ValueError('transaction tail')
    return prevout, outputs


def nonce_free_context(root, amount, change, public_key):
    # Fixed-width fixture fields; each restored reviewer receives the same trusted enrollment.
    return hashlib.sha256(b'Sitoshi/regtest/S10/enrollment/v1\x00' + root + u64(amount) + u64(CAP) + change + public_key).digest()


def statement(context, parent, total_bytes):
    return b'Sitoshi/regtest/S10/parent-total/v1\x00' + context + outpoint(txid(parent), 0)[:32] + total_bytes


def history_total(root, amount, parent):
    prevout, outputs = decode(parent)
    if prevout != root:
        raise ValueError('enrollment outpoint')
    parent_fee = amount - sum(value for value, _ in outputs)
    if not 0 <= parent_fee <= CAP:
        raise ValueError('parent fee')
    return CAP - parent_fee


def exact_shares(total, outputs, change):
    eligible = {i: value for i, (value, script) in enumerate(outputs) if script == change}
    denominator = sum(eligible.values())
    if not denominator:
        raise ValueError('missing change')
    shares = {}
    for i, value in eligible.items():
        share, remainder = divmod(total * value, denominator)
        if remainder:
            raise ValueError('fixture requires an exactly divisible split')
        shares[i] = share
    check(sum(shares.values()) == total, 'split conservation')
    return shares


def issue(signer, context, root, amount, parent):
    total = u64(history_total(root, amount, parent))
    return total + signer.sign(statement(context, parent, total))


def review(public_key, context, parent, change, receipt, candidate):
    if len(receipt) != 2428:
        raise ValueError('checkpoint length')
    with oqs.Signature(ALG) as verifier:
        if not verifier.verify(statement(context, parent, receipt[:8]), receipt[8:], public_key):
            raise ValueError('checkpoint signature')
    total = int.from_bytes(receipt[:8], 'little')
    if total > CAP:
        raise ValueError('parent total')
    _, outputs = decode(parent)
    shares = exact_shares(total, outputs, change)
    prevout, payments = decode(candidate)
    index = int.from_bytes(prevout[32:], 'little')
    if prevout != outpoint(txid(parent), index) or index not in shares:
        raise ValueError('ineligible outpoint')
    fee = outputs[index][0] - sum(value for value, _ in payments)
    if not 0 <= fee <= shares[index]:
        raise ValueError('child fee')
    return fee


def must_refuse(reason, action):
    try:
        action()
    except ValueError as exc:
        check(str(exc) == reason, f'expected {reason}, got {exc}')
        return reason
    raise AssertionError(f'expected refusal: {reason}')


class Node:
    def __init__(self, directory, port):
        self.cookie = Path(directory) / 'regtest' / '.cookie'
        self.url = f'http://127.0.0.1:{port}'

    def call(self, method, *params, wallet=None):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        url = self.url + ('/wallet/' + wallet if wallet else '/')
        payload = json.dumps({'jsonrpc': '1.0', 'id': 's10', 'method': method, 'params': params}).encode()
        request = Request(url, data=payload, headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(request, timeout=30) as response:
                reply = json.load(response, parse_float=Decimal)
        except HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
        if reply.get('error'):
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']


def run_fixture(node):
    call = node.call
    call('createwallet', 'signer')
    call('createwallet', 'recipient')

    def address(wallet):
        addr = call('getnewaddress', '', 'bech32m', wallet=wallet)
        return addr, bytes.fromhex(call('getaddressinfo', addr, wallet=wallet)['scriptPubKey'])

    miner, _ = address('signer')
    root_address, root_script = address('signer')
    _, change = address('signer')
    _, payment = address('recipient')
    check(len({root_script, change, payment}) == 3, 'address collision')
    call('generatetoaddress', 101, miner)
    funding_id = call('sendtoaddress', root_address, '0.01002000', wallet='signer')
    funding_block = call('generatetoaddress', 1, miner)[0]
    funding = call('getrawtransaction', funding_id, True, funding_block)
    roots = [v for v in funding['vout'] if v['scriptPubKey']['hex'] == root_script.hex()]
    check(len(roots) == 1, 'unique enrolled output')
    root = outpoint(funding_id, roots[0]['n'])
    amount = sats(roots[0]['value'])
    check(amount == 1_002_000, 'funding amount')

    def submit(raw):
        signed = call('signrawtransactionwithwallet', raw.hex(), wallet='signer')
        check(signed['complete'], 'Core wallet signature incomplete')
        submitted = call('sendrawtransaction', signed['hex'])
        check(submitted == txid(raw), 'submitted transaction differs from review')
        return submitted

    def mined(block, transaction):
        decoded = call('getrawtransaction', transaction, True, block)
        vin = decoded['vin']
        check(len(vin) == 1 and len(vin[0]['txinwitness']) == 1, 'native witness expected')
        check(decoded['version'] == 2 and decoded['locktime'] == 0, 'mined header')
        check(vin[0]['scriptSig']['hex'] == '' and vin[0]['sequence'] == 0xfffffffd, 'mined input profile')
        outputs = [(sats(v['value']), bytes.fromhex(v['scriptPubKey']['hex'])) for v in decoded['vout']]
        stripped = encode(outpoint(vin[0]['txid'], vin[0]['vout']), outputs)
        check(txid(stripped) == transaction, 'stripped archive identity')
        return stripped, decoded['weight']

    parent = encode(root, [(250_000, change), (250_000, payment), (500_000, change)])
    parent_id = submit(parent)
    parent_block = call('generatetoaddress', 1, miner)[0]
    archived, parent_weight = mined(parent_block, parent_id)
    check(archived == parent, 'archived parent differs')
    parent_fee = call('getblockstats', parent_block, ['totalfee'])['totalfee']
    check(parent_fee == 2_000, 'unexpected mined parent fee')
    with oqs.Signature(ALG) as issuer:
        public_key = issuer.generate_keypair()
        context = nonce_free_context(root, amount, change, public_key)
        receipt = issue(issuer, context, root, amount, archived)
    # All reviews below operate on public data after the receipt signer is closed.
    _, outputs = decode(archived)

    def candidate(index, fee):
        return encode(outpoint(parent_id, index), [(outputs[index][0] - fee, payment)])

    def restored(packet, child):
        return review(public_key, context, archived, change, packet, child)

    controls = {'equal_value_recipient': must_refuse('ineligible outpoint', lambda: restored(receipt, candidate(1, 1000)))}
    changed_total = u64(8279) + receipt[8:]
    controls['edited_total'] = must_refuse('checkpoint signature', lambda: restored(changed_total, candidate(0, 2760)))
    children = []
    for index, expected in ((0, 2760), (2, 5520)):
        child = candidate(index, expected)
        fee = restored(receipt, child)
        check(fee == expected, 'reviewed child fee')
        controls[f'vout_{index}_one_over'] = must_refuse('child fee', lambda: restored(receipt, candidate(index, expected + 1)))
        child_id = submit(child)
        children.append({'parent_vout': index, 'txid': child_id, 'reviewed_fee_sat': fee, 'stripped_hex': child.hex()})
    ids = {child['txid'] for child in children}
    check(set(call('getrawmempool')) == ids, 'siblings must coexist in mempool')
    sibling_block = call('generatetoaddress', 1, miner)[0]
    block = call('getblock', sibling_block, 1)
    check(len(block['tx']) == 3 and set(block['tx'][1:]) == ids, 'both siblings must settle together')
    for child in children:
        raw, weight = mined(sibling_block, child['txid'])
        check(raw.hex() == child.pop('stripped_hex'), 'mined sibling differs')
        prevout, paid = decode(raw)
        index = child['parent_vout']
        check(prevout == outpoint(parent_id, index), 'mined prevout')
        mined_fee = outputs[index][0] - sum(value for value, _ in paid)
        check(mined_fee == child['reviewed_fee_sat'], 'review differs from mined fee')
        child.update(mined_fee_sat=mined_fee, weight_wu=weight)
    total = call('getblockstats', sibling_block, ['totalfee'])['totalfee']
    check(total == sum(row['mined_fee_sat'] for row in children) == 8280, 'sibling block fee')
    check(parent_fee + total == CAP, 'compatible mined fees exceed or undershoot enrollment')
    remaining = call('gettxout', parent_id, 1)
    check(remaining and sats(remaining['value']) == 250_000 and remaining['scriptPubKey']['hex'] == payment.hex(), 'interleaved payment changed')
    return {'schema': 'sitoshi/regtest/s10-sibling-settlement/1', 'core_version': call('getnetworkinfo')['version'],
            'scope': 'One pinned funding output, an honest software issuer, one exactly divisible split, and two independent public-data fee reviews. Core enforces native Taproot spends. ML-DSA authenticates the off-chain parent total. Rounding, signer isolation and integrated PQ spend enforcement remain outside this fixture.',
            'enrollment_cap_sat': CAP, 'funding_txid': funding_id, 'parent_txid': parent_id, 'parent_block': parent_block,
            'parent_fee_sat': parent_fee, 'parent_weight_wu': parent_weight, 'parent_stripped_bytes': len(archived),
            'checkpoint_bytes': len(receipt), 'checkpoint_signature_bytes': len(receipt) - 8,
            'sibling_block': sibling_block, 'children': children, 'sibling_block_fee_sat': total,
            'compatible_mined_fee_sat': parent_fee + total, 'unspent_recipient_vout': 1, 'refusals': controls}


def main():
    binary = shutil.which('bitcoind')
    if not binary:
        raise RuntimeError('bitcoind must be on PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-s10-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        node = Node(directory, port)
        # Only coinbases precede the funding transaction, so the wallet needs a fallback rate (BTC/kvB).
        args = [binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-printtoconsole=0',
                '-fallbackfee=0.00020000', f'-datadir={directory}', f'-rpcport={port}']
        proc = subprocess.Popen(args)
        try:
            deadline = time.monotonic() + 40
            while True:
                if proc.poll() is not None:
                    raise RuntimeError(f'bitcoind exited with {proc.returncode}')
                try:
                    info = node.call('getblockchaininfo')
                    check(info['chain'] == 'regtest' and info['blocks'] == 0, 'fresh regtest required')
                    break
                except (OSError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            result = run_fixture(node)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
    result['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as handle:
        json.dump(result, handle, sort_keys=True, indent=2)
        handle.write('\n')
    os.replace(handle.name, DATASET)
    check(json.loads(DATASET.read_text(encoding='utf-8')) == result, 'dataset readback')
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
