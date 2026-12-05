# One owner-approved fee budget for both sweep formats

## Proposed signer rule for SIT-BIP-0102 and SIT-BIP-0103

A wallet that displays one aggregate fee allowance MUST give that allowance one durable identifier. Every signing path that draws on it MUST use the same ledger. Switching sweep format, restarting the application, confirming a transaction or disconnecting a block returns zero satoshis to that allowance. Creating a fresh allowance requires a distinct owner decision. A signer that loses the ledger must suspend use of the existing allowance. Restoring the signing key alone cannot reconstruct the outstanding approvals.

**Review before signing (S-R1).** The signer constructs the transaction from the owner's reviewed input order, outputs and transaction fields. It obtains every spent amount and script from an authenticated source, checks the deposit belongs to the selected profile, and computes the fee itself. The approval binds the profile, allowance, exact transaction and spent outputs. The signing interface accepts the reviewed fields. A host-supplied digest is insufficient. The wallet must make a successful durable reservation before releasing any signature that could authorize the spend.

**Replacement (S-R2).** Keep a set of reservations with their input sets and fees. A successor may take over a set of reservations only if it spends every input of every reservation it takes over and its fee covers their **sum**. Check the sum of the retained reservations and the successor against the allowance. Keep issued receipts available for audit after takeover. An older signed transaction can still confirm. The containment rule makes a successor conflict with every approval it represents, and the fee rule preserves enough budget for the older alternatives. A signer may conservatively refuse a replacement.

**Confirmation and disconnect.** Neither event authorizes retirement. Turn 389 separately tested a parent-specific allowance for one exact child output. On one Core branch the parent and child paid 2,000 and 8,280 sat. On the other branch the conflicting parent paid 10,280 sat. That evidence supports the named parent/output fixture only. This common signer rule uses fixed, independently enrolled deposits and grants no additional credit for descendants.

## What the executable checks

The owner enrolls two 0102 deposits and one 0103 deposit under one allowance. The signer issues separate approvals on all three, then a 0102 replacement covering both 0102 inputs. After each issue, an independent oracle enumerates every jointly spendable subset of the entire receipt history. The oracle reads the test's original owner requests and ignores the signer's retirement flags. A second database connection checks recovery and exact-receipt replay. Refused requests must leave both the provider-call count and the durable ledger unchanged.

The test signs detached review receipts with real ML-DSA-44. Its transaction template fixes version, sequence and locktime, accepts one recipient and encodes an empty scriptSig for each input. The enrolled scripts are opaque fixture bytes. The test covers host signer policy. Consensus validity of the 0102 opening and the 0103 Schnorr path belongs to their respective spend validators. The fixture trusts enrollment, the owner's review interface and the local database. Physical storage rollback, two independently restored devices and proof of the owner's interaction require separate evidence.

## Executable fixture

```python
from dataclasses import dataclass, replace
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sqlite3
import struct
import tempfile
import json
import oqs


CAP = 10280
DOMAIN = b'Sitoshi/shared-sweep-review/test-v1\x00'
PAYEE = b'\x00\x14' + sha256(b'reviewed recipient').digest()[:20]


def h(data):
    return sha256(data).digest()


def u64(n):
    return struct.pack('<Q', n)


def short(data):
    if len(data) >= 253:
        raise ValueError('fixture supports single-byte CompactSize only')
    return bytes([len(data)]) + data


def outpoint(label):
    return h(label) + struct.pack('<I', 0)


A, B, C = map(outpoint, (b'first tree deposit', b'second tree deposit', b'hybrid deposit'))
COINS = {
    A: (102, 50000, b'\x52\x20' + h(b'tree A')),
    B: (102, 60000, b'\x52\x20' + h(b'tree B')),
    C: (103, 70000, b'\x51\x20' + h(b'hybrid C')),
}


class Refused(ValueError):
    pass


@dataclass(frozen=True)
class Review:
    profile: int
    inputs: tuple
    recipient: bytes
    payment: int
    fee: int


def request(profile, inputs, fee):
    payment = sum(COINS[key][1] for key in inputs) - fee
    return Review(profile, inputs, PAYEE, payment, fee)


def enrollment(pubkey):
    records = b''.join(key + bytes([profile]) + u64(amount) + short(script)
                       for key, (profile, amount, script) in sorted(COINS.items()))
    return h(DOMAIN + b'enroll' + h(pubkey) + u64(CAP) + short(PAYEE) + records)


def reviewed_bytes(r, allowance):
    if r.profile not in (102, 103) or not 1 <= len(r.inputs) <= len(COINS):
        raise Refused('profile or input count')
    if len(set(r.inputs)) != len(r.inputs):
        raise Refused('repeated outpoint')
    if any(key not in COINS or COINS[key][0] != r.profile for key in r.inputs):
        raise Refused('unenrolled outpoint or wrong profile')
    total = sum(COINS[key][1] for key in r.inputs)
    if r.recipient != PAYEE or not 0 < r.payment <= total or total - r.payment != r.fee:
        raise Refused('payment review')
    vin = b''.join(key + b'\x00' + struct.pack('<I', 0xfffffffd) for key in r.inputs)
    tx = (struct.pack('<i', 2) + bytes([len(r.inputs)]) + vin + b'\x01'
          + u64(r.payment) + short(r.recipient) + struct.pack('<I', 0))
    prevouts = b''.join(u64(COINS[key][1]) + short(COINS[key][2]) for key in r.inputs)
    return DOMAIN + b'approve' + allowance + bytes([r.profile]) + short(tx) + prevouts + u64(r.fee)


def create_store(path, allowance):
    with sqlite3.connect(path) as db:
        db.execute('CREATE TABLE policy (identity BLOB PRIMARY KEY)')
        db.execute('INSERT INTO policy VALUES (?)', (allowance,))
        db.execute('CREATE TABLE approvals (id BLOB PRIMARY KEY, inputs BLOB NOT NULL, fee INTEGER NOT NULL, active INTEGER NOT NULL, signature BLOB NOT NULL)')


class Signer:
    def __init__(self, path, provider, pubkey):
        self.allowance = enrollment(pubkey)
        self.db = sqlite3.connect(path.as_uri() + '?mode=rw', uri=True)
        self.db.execute('PRAGMA synchronous=FULL')
        if self.db.execute('SELECT identity FROM policy').fetchall() != [(self.allowance,)]:
            raise ValueError('wrong allowance')
        self.provider = provider
        self.calls = 0

    def approve(self, r):
        message = reviewed_bytes(r, self.allowance)
        identity = h(message)
        supplied = set(r.inputs)
        with self.db:
            self.db.execute('BEGIN IMMEDIATE')
            old = self.db.execute('SELECT signature FROM approvals WHERE id=?', (identity,)).fetchone()
            if old is not None:
                return bytes(old[0])
            rows = list(self.db.execute('SELECT id, inputs, fee FROM approvals WHERE active=1'))
            covered = []
            for key, packed, fee in rows:
                inputs = {packed[i:i + 36] for i in range(0, len(packed), 36)}
                if inputs <= supplied:
                    covered.append((key, fee))
            credit = sum(fee for _, fee in covered)
            if r.fee < credit:
                covered, credit = [], 0
            if sum(row[2] for row in rows) - credit + r.fee > CAP:
                raise Refused('aggregate fee budget')
            self.db.executemany('UPDATE approvals SET active=0 WHERE id=?', [(key,) for key, _ in covered])
            self.calls += 1
            signature = self.provider.sign(message)
            self.db.execute('INSERT INTO approvals VALUES (?,?,?,?,?)',
                            (identity, b''.join(r.inputs), r.fee, 1, signature))
        return signature

    def snapshot(self):
        return self.db.execute('SELECT * FROM approvals ORDER BY id').fetchall()


def compatible_peak(history):
    peak = 0
    for size in range(1, len(history) + 1):
        for group in combinations(history, size):
            inputs = [key for r in group for key in r.inputs]
            if len(inputs) == len(set(inputs)):
                peak = max(peak, sum(r.fee for r in group))
    return peak


def run(root, provider, verifier):
    pubkey = provider.generate_keypair()
    allowance = enrollment(pubkey)
    path = root / 'shared.sqlite'
    create_store(path, allowance)
    signer = Signer(path, provider, pubkey)
    history = []
    peaks = []

    def issue(r):
        signature = signer.approve(r)
        message = reviewed_bytes(r, allowance)
        assert len(signature) == 2420 and verifier.verify(message, signature, pubkey)
        assert not verifier.verify(message + b'\x00', signature, pubkey)
        history.append(r)
        peaks.append(compatible_peak(history))
        reserved = sum(row[2] for row in signer.snapshot() if row[3])
        assert peaks[-1] <= reserved <= CAP
        return signature

    def refuse(r, reason):
        before = signer.calls, signer.snapshot()
        try:
            signer.approve(r)
        except Refused as exc:
            assert str(exc) == reason
        else:
            raise AssertionError('unexpected approval')
        assert (signer.calls, signer.snapshot()) == before

    left = request(102, (A,), 1200)
    right = request(102, (B,), 1800)
    hybrid = request(103, (C,), 7280)
    joined = request(102, (A, B), 3000)
    first_receipt = issue(left)
    issue(right)
    issue(hybrid)
    refuse(request(102, (A, B), 2999), 'aggregate fee budget')
    joined_receipt = issue(joined)
    assert not verifier.verify(reviewed_bytes(replace(joined, inputs=(B, A)), allowance), joined_receipt, pubkey)
    assert peaks == [1200, 3000, CAP, CAP]
    before_restart = signer.snapshot()
    assert sorted(row[2] for row in before_restart if row[3]) == [3000, 7280]
    assert signer.calls == 4
    signer.db.close()
    signer = Signer(path, provider, pubkey)
    assert signer.snapshot() == before_restart
    assert signer.approve(joined) == joined_receipt and signer.approve(left) == first_receipt
    assert signer.calls == 0 and signer.snapshot() == before_restart
    refuse(request(103, (C,), 7281), 'aggregate fee budget')
    refuse(request(102, (A,), 3001), 'aggregate fee budget')
    refuse(replace(hybrid, payment=hybrid.payment - 1), 'payment review')
    refuse(replace(hybrid, recipient=b'\x51'), 'payment review')
    refuse(replace(hybrid, profile=102), 'unenrolled outpoint or wrong profile')
    refuse(replace(hybrid, inputs=(outpoint(b'unknown'),)), 'unenrolled outpoint or wrong profile')
    refuse(replace(joined, inputs=(A, A)), 'repeated outpoint')
    signer.db.close()
    return {'schema': 'sitoshi/shared-sweep-budget/1', 'cap_sat': CAP,
            'compatible_peak_after_each_issue_sat': peaks, 'issued_receipts': len(history),
            'retained_reservations_sat': [3000, 7280], 'replayed_exact_receipts': 2,
            'provider_calls_after_restart': signer.calls, 'liboqs': oqs.oqs_version()}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('fixture requires assertions')
    with tempfile.TemporaryDirectory() as directory, oqs.Signature('ML-DSA-44') as provider, oqs.Signature('ML-DSA-44') as verifier:
        print(json.dumps(run(Path(directory).resolve(), provider, verifier), sort_keys=True))
```
