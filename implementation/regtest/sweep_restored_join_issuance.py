"""Run a split, two renewals, a join and a final spend through one fee-authorizing path."""
import base64
import hashlib
import json
import os
import platform
import shutil
import socket
import statistics
import struct
import subprocess
import tempfile
import time
import urllib.request
from contextlib import contextmanager
from dataclasses import dataclass, replace
from decimal import Decimal
from pathlib import Path

import oqs


ALG = 'ML-DSA-44'
CAP = 10_280
MAX_MONEY = 21_000_000 * 100_000_000
VERIFY_CMD = 'python3 implementation/regtest/sweep_restored_join_issuance.py'
DATASET = 'benchmarks/sweep_restored_join_issuance.json'


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def u64(value):
    return struct.pack('<Q', value)


def short_size(n):
    if not 0 <= n < 253:
        raise ValueError('fixture CompactSize range')
    return bytes([n])


def point_bytes(point):
    txid, vout = point
    return bytes.fromhex(txid)[::-1] + struct.pack('<I', vout)


def sats(btc):
    scaled = Decimal(str(btc)) * 100_000_000
    check(scaled == scaled.to_integral_value(), 'fractional satoshi from Core')
    return int(scaled)


@dataclass(frozen=True)
class Tx:
    inputs: tuple
    outputs: tuple

    def raw(self):
        inputs = b''.join(point_bytes(p) + b'\x00\xfd\xff\xff\xff' for p in self.inputs)
        outputs = b''.join(u64(n) + short_size(len(s)) + s for n, s in self.outputs)
        return (struct.pack('<I', 2) + short_size(len(self.inputs)) + inputs
                + short_size(len(self.outputs)) + outputs + bytes(4))

    def txid(self):
        return sha(sha(self.raw()))[::-1].hex()


@dataclass(frozen=True)
class Record:
    parent: Tx
    receipt: bytes


@dataclass(frozen=True)
class Enrollment:
    root: tuple
    amount: int
    change: bytes
    cap: int
    public_key: bytes

    def domain(self):
        return sha(b'Sitoshi/regtest/join-issuance/v1\x00' + point_bytes(self.root)
                   + u64(self.amount) + u64(self.cap) + short_size(len(self.change))
                   + self.change + self.public_key)


class Refused(ValueError):
    pass


class RestoredSigner:
    def __init__(self, enrollment, signer, wallet):
        self.enrollment = enrollment
        self.domain = enrollment.domain()
        self.signer = signer
        self.wallet = wallet
        self.wallet_calls = 0
        self.issued = 0

    def message(self, txid, total_bytes):
        return self.domain + bytes.fromhex(txid)[::-1] + total_bytes

    def input_credit(self, point, archive):
        e = self.enrollment
        if point == e.root:
            return e.amount, e.cap
        txid, index = point
        record = archive.get(txid)
        if record is None or record.parent.txid() != txid:
            raise Refused('missing or mismatched parent')
        receipt = record.receipt
        if len(receipt) != 2428 or not self.signer.verify(
                self.message(txid, receipt[:8]), receipt[8:], e.public_key):
            raise Refused('checkpoint authentication')
        total = int.from_bytes(receipt[:8], 'little')
        outputs = record.parent.outputs
        if total > e.cap or not 0 <= index < len(outputs):
            raise Refused('checkpoint range')
        amount, script = outputs[index]
        if script != e.change or amount <= 0:
            raise Refused('ineligible output')
        eligible = sum(n for n, s in outputs if s == e.change)
        credit, remainder = divmod(total * amount, eligible)
        if remainder:
            raise Refused('outside exact-division fixture')
        return amount, credit

    def review(self, tx, archive):
        if not tx.inputs or len(set(tx.inputs)) != len(tx.inputs):
            raise Refused('missing or repeated input')
        if not tx.outputs or any(not 0 < n <= MAX_MONEY for n, _ in tx.outputs):
            raise Refused('output amount')
        credits = [self.input_credit(p, archive) for p in tx.inputs]
        amount = sum(n for n, _ in credits)
        allowance = sum(n for _, n in credits)
        fee = amount - sum(n for n, _ in tx.outputs)
        if amount > MAX_MONEY or allowance > self.enrollment.cap or not 0 <= fee <= allowance:
            raise Refused('fee budget')
        return fee, allowance - fee

    def authorize(self, tx, archive):
        fee, carry = self.review(tx, archive)
        self.wallet_calls += 1
        signed = self.wallet('signrawtransactionwithwallet', tx.raw().hex())
        check(signed['complete'], 'Core wallet did not finish signing')
        decoded = self.wallet('decoderawtransaction', signed['hex'])
        txid = tx.txid()
        check(decoded['txid'] == txid, 'signed transaction differs from reviewed transaction')
        receipt = b''
        if any(s == self.enrollment.change for _, s in tx.outputs):
            total = u64(carry)
            signature = self.signer.sign(self.message(txid, total))
            check(len(signature) == 2420, 'unexpected ML-DSA-44 signature width')
            receipt = total + signature
            self.issued += 1
        return signed['hex'], Record(tx, receipt), fee


@contextmanager
def core():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        raise RuntimeError('bitcoind required on PATH or in BITCOIND')
    with tempfile.TemporaryDirectory(prefix='sitoshi-join-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = [binary, '-regtest', '-server=1', '-listen=0', '-discover=0',
                '-fallbackfee=0.00020000', f'-datadir={tmp}', f'-rpcport={port}']
        proc = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        cookie = Path(tmp) / 'regtest' / '.cookie'

        def rpc(method, *params, wallet=False):
            url = f'http://127.0.0.1:{port}/' + ('wallet/signer' if wallet else '')
            data = json.dumps({'id': 'join', 'method': method, 'params': params}).encode()
            token = base64.b64encode(cookie.read_bytes().strip()).decode()
            req = urllib.request.Request(url, data, {'Authorization': 'Basic ' + token,
                                                     'Content-Type': 'application/json'})
            try:
                with urllib.request.urlopen(req, timeout=20) as response:
                    obj = json.load(response, parse_float=Decimal)
            except urllib.error.HTTPError as exc:
                raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
            if obj.get('error'):
                raise RuntimeError(str(obj['error']))
            return obj['result']

        try:
            deadline = time.monotonic() + 35
            while True:
                try:
                    info = rpc('getblockchaininfo')
                    break
                except (OSError, RuntimeError):
                    if proc.poll() is not None or time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            check(info['chain'] == 'regtest', 'wrong network')
            rpc('createwallet', 'signer')
            yield rpc
        finally:
            if proc.poll() is None:
                try:
                    rpc('stop')
                except (OSError, RuntimeError):
                    proc.terminate()
                try:
                    proc.wait(timeout=12)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def run(rpc):
    def wallet(method, *args):
        return rpc(method, *args, wallet=True)

    def address():
        addr = wallet('getnewaddress', '', 'bech32m')
        return addr, bytes.fromhex(wallet('getaddressinfo', addr)['scriptPubKey'])

    mine_addr, _ = address()
    change_addr, change = address()
    _, recipient = address()
    rpc('generatetoaddress', 101, mine_addr)
    funding = wallet('sendtoaddress', change_addr, 0.01)
    rpc('generatetoaddress', 1, mine_addr)
    decoded = rpc('decoderawtransaction', wallet('gettransaction', funding)['hex'])
    roots = [o for o in decoded['vout'] if o['scriptPubKey']['hex'] == change.hex()]
    check(len(roots) == 1 and sats(roots[0]['value']) == 1_000_000, 'funding output')
    root = (funding, roots[0]['n'])
    with oqs.Signature(ALG) as generator:
        pk = generator.generate_keypair()
        secret = generator.export_secret_key()
    enrollment = Enrollment(root, 1_000_000, change, CAP, pk)
    rows, refusals = {}, {}

    def sign(name, tx, archive):
        with oqs.Signature(ALG, secret_key=secret) as provider:
            reviewer = RestoredSigner(enrollment, provider, wallet)
            raw, record, fee = reviewer.authorize(tx, archive)
            check(reviewer.wallet_calls == 1, 'wallet sign call count')
        txid = rpc('sendrawtransaction', raw)
        check(txid == tx.txid(), 'submitted txid')
        rows[name] = {'txid': txid, 'reviewed_fee_sat': fee,
                      'checkpoint_bytes': len(record.receipt), 'stripped_bytes': len(tx.raw()),
                      'issued_carry_sat': int.from_bytes(record.receipt[:8], 'little') if record.receipt else None}
        return record

    def confirm(*names):
        block = rpc('getblock', rpc('generatetoaddress', 1, mine_addr)[0], 3)
        mined = {tx['txid']: tx for tx in block['tx'][1:]}
        check(set(mined) == {rows[name]['txid'] for name in names}, 'unexpected block contents')
        for name in names:
            row = rows[name]
            tx = mined[row['txid']]
            fee = sum(sats(i['prevout']['value']) for i in tx['vin']) - sum(sats(o['value']) for o in tx['vout'])
            check(fee == row['reviewed_fee_sat'], 'mined fee differs from signer review')
            row.update(mined_fee_sat=fee, weight_wu=tx['weight'], height=block['height'])

    def refuse(name, tx, archive, reason, policy=enrollment):
        with oqs.Signature(ALG, secret_key=secret) as provider:
            reviewer = RestoredSigner(policy, provider, wallet)
            try:
                reviewer.authorize(tx, archive)
            except Refused as exc:
                check(str(exc) == reason, name + ': wrong refusal')
            else:
                raise AssertionError(name + ': accepted')
            check((reviewer.wallet_calls, reviewer.issued) == (0, 0), name + ': signing occurred')
            refusals[name] = reason

    split = Tx((root,), ((300_000, change), (98_000, recipient), (600_000, change)))
    initial = sign('split', split, {})
    confirm('split')
    split_id = split.txid()
    first = Tx(((split_id, 0),), ((298_840, change),))
    second = Tx(((split_id, 2),), ((597_480, change),))
    a = sign('first_sibling', first, {split_id: initial})
    b = sign('second_sibling', second, {split_id: initial})
    confirm('first_sibling', 'second_sibling')
    archive = {first.txid(): a, second.txid(): b}
    points = ((first.txid(), 0), (second.txid(), 0))
    joined_value = first.outputs[0][0] + second.outputs[0][0]
    join = Tx(points, ((joined_value - 3000, change),))
    exact = replace(join, outputs=((joined_value - 4600, change),))
    refuse('join_one_over', replace(join, outputs=((joined_value - 4601, change),)), archive, 'fee budget')
    refuse('missing_second_parent', join, {first.txid(): a}, 'missing or mismatched parent')
    refuse('substituted_receipt', join, {**archive, first.txid(): replace(a, receipt=b.receipt)}, 'checkpoint authentication')
    refuse('edited_carry', join, {**archive, first.txid(): replace(a, receipt=u64(1601) + a.receipt[8:])}, 'checkpoint authentication')
    refuse('repeated_outpoint', replace(join, inputs=(points[0], points[0])), archive, 'missing or repeated input')
    refuse('changed_enrollment_cap', join, archive, 'checkpoint authentication', replace(enrollment, cap=CAP + 1))
    with oqs.Signature(ALG, secret_key=secret) as provider:
        reviewer = RestoredSigner(enrollment, provider, wallet)
        check(reviewer.review(exact, archive) == (4600, 0), 'join exact boundary')
        times = []
        for _ in range(31):
            start = time.thread_time_ns()
            result = reviewer.review(join, archive)
            times.append(time.thread_time_ns() - start)
            check(result == (3000, 1600), 'restored join review')
    merged = sign('join', join, archive)
    confirm('join')
    last = Tx(((join.txid(), 0),), ((join.outputs[0][0] - 1600, recipient),))
    tail = {join.txid(): merged}
    refuse('final_one_over', replace(last, outputs=((last.outputs[0][0] - 1, recipient),)), tail, 'fee budget')
    sign('final', last, tail)
    confirm('final')
    carries = [row['issued_carry_sat'] for row in rows.values()]
    check(carries == [8280, 1600, 3000, 1600, None], 'checkpoint succession')
    total = sum(row['mined_fee_sat'] for row in rows.values())
    check(total == enrollment.cap, 'compatible mined fees differ from enrollment cap')
    return {'schema': 'sitoshi/regtest/restored-join-issuance/1', 'verify_cmd': VERIFY_CMD,
            'core_version': rpc('getnetworkinfo')['version'], 'python': platform.python_version(),
            'algorithm': ALG, 'source_sha256': sha(Path(__file__).read_bytes()).hex(),
            'root': list(root), 'cap_sat': enrollment.cap, 'compatible_mined_fee_sat': total,
            'transactions': rows, 'refusals_before_signing': refusals,
            'join_review_thread_ns_samples': times, 'join_review_thread_ns_median': statistics.median(times),
            'scope': 'Shared wallet fee-authorization reference for 0102 and 0103. Core signs and mines native Taproot transactions. ML-DSA authenticates the off-chain carry. Each authorization reopens the same software key with one pinned root and one fixed change script. The split divides exactly. CPU samples cover public-data join review with a warm provider. PQ consensus spend validation, physical key isolation, production wallet integration and fractional splits require separate evidence.'}


def main():
    with core() as rpc:
        result = run(rpc)
    dest = Path(__file__).resolve().parents[2] / DATASET
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=dest.parent, delete=False) as tmp:
        json.dump(result, tmp, indent=2, sort_keys=True, allow_nan=False)
        tmp.write('\n')
    os.replace(tmp.name, dest)
    print(json.dumps({'dataset': DATASET, 'sha256': sha(dest.read_bytes()).hex(),
                      'mined_fee_sat': result['compatible_mined_fee_sat'],
                      'transactions': result['transactions'], 'refusals': result['refusals_before_signing'],
                      'join_review_thread_ns_median': result['join_review_thread_ns_median']}, sort_keys=True))


if __name__ == '__main__':
    main()
