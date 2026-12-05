'''SIT-BIP-0101 research fixture. Run with Python 3 and liboqs-python.

A dedicated native witness program commits to a salted ML-DSA-44 key hash.
Every input must use this profile and the same key. Input zero carries
[salt, public_key, signature]. Every later input carries [salt]. All salts
are 32 bytes. Exact item counts and lengths are mandatory. There is no
Script execution, annex, alternate sighash, key path or per-input fallback.
The fixed-size key and signature are fields of the proposed witness version.

The signed message is a tagged SHA-256 digest of the chain ID (32 bytes),
non-witness transaction serialization, and every spent TxOut in input order.
The verifier obtains spent outputs from its UTXO view. An offline signer
must authenticate those outputs, check the openings, display the outputs
and fee, and calculate this digest itself. A host-supplied digest is insufficient.

The comparator uses fresh ML-DSA keys, ordinary unsalted key hashes and one
signature per input. Both profiles use native inputs with empty scriptSig.
OP_16 and OP_15 are simulation identifiers only. Never fund either script.
The prototype starts after canonical transaction decoding and ordinary Bitcoin
UTXO, money-range, fee, maturity, finality and block-weight checks.
'''

from dataclasses import dataclass, replace
import hashlib
import hmac
import json
import platform
from statistics import median
from time import perf_counter_ns

import oqs


ALG = 'ML-DSA-44'
PK_BYTES = 1312
SIG_BYTES = 2420
CHAIN = hashlib.sha256(b'Sitoshi isolated survey fixture').digest()
SWEEP = bytes([0x60, 32])
SINGLE = bytes([0x5f, 32])


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(label, data):
    tag = sha(('Sitoshi/0101/v1/' + label).encode('ascii'))
    return sha(tag + tag + data)


def u32(value):
    return value.to_bytes(4, 'little')


def compact(value):
    if value < 253:
        return bytes([value])
    for marker, size in ((253, 2), (254, 4), (255, 8)):
        if value < 1 << (8 * size):
            return bytes([marker]) + value.to_bytes(size, 'little')
    raise ValueError('CompactSize overflow')


def field(data):
    return compact(len(data)) + data


def invoice_salt(scan_key, index):
    return hmac.digest(scan_key, b'Sitoshi/0101/invoice/v1' + index.to_bytes(8, 'little'), 'sha256')


def receive_script(key_hash, salt):
    return SWEEP + tagged('receive', key_hash + salt)


@dataclass(frozen=True)
class Output:
    value: int
    script: bytes

    def wire(self):
        return self.value.to_bytes(8, 'little') + field(self.script)


@dataclass(frozen=True)
class Input:
    outpoint: bytes
    sequence: int
    prev: Output

    def wire(self):
        return self.outpoint + bytes([0]) + u32(self.sequence)


@dataclass(frozen=True)
class Tx:
    inputs: tuple
    outputs: tuple
    version: int = 2
    locktime: int = 0

    def stripped(self):
        return (u32(self.version) + compact(len(self.inputs))
                + b''.join(i.wire() for i in self.inputs) + compact(len(self.outputs))
                + b''.join(o.wire() for o in self.outputs) + u32(self.locktime))

    def digest(self, profile, chain):
        if len(chain) != 32:
            raise ValueError('expected chain ID in fixed wire byte order')
        prevouts = b''.join(i.prev.wire() for i in self.inputs)
        return tagged(profile, chain + self.stripped() + prevouts)


def witness_wire(stacks):
    return b''.join(compact(len(stack)) + b''.join(field(item) for item in stack) for stack in stacks)


def weight(tx, stacks):
    return 4 * len(tx.stripped()) + 2 + len(witness_wire(stacks))


def verify_sweep(tx, stacks, verifier, chain=CHAIN):
    if not tx.inputs or len(stacks) != len(tx.inputs) or len(stacks[0]) != 3:
        return False
    _, key, signature = stacks[0]
    if len(key) != PK_BYTES or len(signature) != SIG_BYTES:
        return False
    key_hash = tagged('key', key)
    seen = set()
    for index, (coin, stack) in enumerate(zip(tx.inputs, stacks)):
        if len(stack) != (3 if index == 0 else 1) or len(stack[0]) != 32:
            return False
        if len(coin.outpoint) != 36 or coin.outpoint in seen:
            return False
        seen.add(coin.outpoint)
        if coin.prev.script != receive_script(key_hash, stack[0]):
            return False
    return verifier.verify(tx.digest('sweep-all', chain), signature, key)


def verify_independent(tx, stacks, verifier):
    if not tx.inputs or len(stacks) != len(tx.inputs):
        return False
    base = tx.digest('independent-all', CHAIN)
    seen = set()
    for index, (coin, stack) in enumerate(zip(tx.inputs, stacks)):
        if len(stack) != 2 or len(coin.outpoint) != 36 or coin.outpoint in seen:
            return False
        seen.add(coin.outpoint)
        key, signature = stack
        if len(key) != PK_BYTES or len(signature) != SIG_BYTES:
            return False
        if coin.prev.script != SINGLE + tagged('key', key):
            return False
        if not verifier.verify(tagged('input', base + u32(index)), signature, key):
            return False
    return True


def timed(check):
    samples = []
    for _ in range(15):
        start = perf_counter_ns()
        valid = check()
        samples.append(perf_counter_ns() - start)
        if not valid:
            raise AssertionError('valid fixture rejected')
    return round(median(samples) / 1000, 2)


def negative_controls(tx, stacks, verifier, other_key):
    first, second = tx.inputs[:2]
    salt, key, signature = stacks[0]
    def changed_input(index, coin):
        inputs = list(tx.inputs)
        inputs[index] = coin
        return replace(tx, inputs=tuple(inputs))
    def changed_output(index, output):
        outputs = list(tx.outputs)
        outputs[index] = output
        return replace(tx, outputs=tuple(outputs))
    different_amount = replace(second.prev, value=second.prev.value + 1)
    other_script = receive_script(tagged('key', other_key), stacks[1][0])
    changed_sig = bytes([signature[0] ^ 1]) + signature[1:]
    cases = {
        'changed_prevout_amount': (changed_input(1, replace(second, prev=different_amount)), stacks),
        'other_authority': (changed_input(1, replace(second, prev=replace(second.prev, script=other_script))), stacks),
        'changed_outpoint': (changed_input(0, replace(first, outpoint=sha(b'other coin') + u32(0))), stacks),
        'duplicate_coin': (changed_input(1, first), [stacks[0], [salt]] + stacks[2:]),
        'changed_sequence': (changed_input(0, replace(first, sequence=0)), stacks),
        'changed_final_destination': (changed_output(-1, replace(tx.outputs[-1], script=b'\x51')), stacks),
        'changed_final_amount': (changed_output(-1, replace(tx.outputs[-1], value=1)), stacks),
        'changed_version': (replace(tx, version=3), stacks),
        'changed_locktime': (replace(tx, locktime=1), stacks),
        'changed_signature': (tx, [[salt, key, changed_sig]] + stacks[1:]),
        'missing_opening': (tx, stacks[:-1]),
        'surplus_item': (tx, [stacks[0], stacks[1] + [b'']] + stacks[2:]),
        'wrong_salt': (tx, [stacks[0], [salt]] + stacks[2:]),
        'changed_order_with_correct_openings': (replace(tx, inputs=(second, first) + tx.inputs[2:]), [[stacks[1][0], key, signature], [salt]] + stacks[2:]),
    }
    for name, (candidate, witness) in cases.items():
        if verify_sweep(candidate, witness, verifier):
            raise AssertionError(name)
    if verify_sweep(tx, stacks, verifier, chain=sha(b'another chain')):
        raise AssertionError('wrong chain accepted')
    return sorted([*cases, 'changed_chain'])


def run(n, sweep_signer, sweep_key, scan_key, verifier):
    salts = [invoice_salt(scan_key, i) for i in range(n)]
    key_hash = tagged('key', sweep_key)
    inputs = tuple(Input(sha(b'fixture outpoint' + u32(i)) + u32(0), 0xfffffffd,
                         Output(100000, receive_script(key_hash, salt))) for i, salt in enumerate(salts))
    outputs = (Output(50000, b'\x00\x20' + sha(b'recipient')),
               Output(n * 100000 - 51000, b'\x00\x20' + sha(b'change')))
    tx = Tx(inputs, outputs)
    sig = sweep_signer.sign(tx.digest('sweep-all', CHAIN))
    stacks = [[salts[0], sweep_key, sig]] + [[salt] for salt in salts[1:]]
    if len({i.prev.script for i in inputs}) != n:
        raise AssertionError('duplicate receive scripts')
    restored = [receive_script(key_hash, invoice_salt(bytes.fromhex(scan_key.hex()), i)) for i in range(n)]
    if restored != [i.prev.script for i in inputs]:
        raise AssertionError('descriptor did not reproduce issued addresses')

    from contextlib import ExitStack
    with ExitStack() as contexts:
        signers = [contexts.enter_context(oqs.Signature(ALG)) for _ in inputs]
        keys = [device.generate_keypair() for device in signers]
        coins = tuple(replace(i, prev=replace(i.prev, script=SINGLE + tagged('key', k))) for i, k in zip(inputs, keys))
        baseline = replace(tx, inputs=coins)
        base = baseline.digest('independent-all', CHAIN)
        independent = [[k, device.sign(tagged('input', base + u32(j)))] for j, (device, k) in enumerate(zip(signers, keys))]
    ordinary_us = timed(lambda: verify_independent(baseline, independent, verifier))
    sweep_us = timed(lambda: verify_sweep(tx, stacks, verifier))
    saved = weight(baseline, independent) - weight(tx, stacks)
    # Each later input omits one framed key and one framed signature. Every input adds one framed salt.
    predicted = (n - 1) * (len(field(sweep_key)) + len(field(sig))) - sum(len(field(s)) for s in salts)
    if saved != predicted or (saved > 0) != (n > 1):
        raise AssertionError('serialization or break-even mismatch')
    report = {'inputs': n, 'independent_witness_B': len(witness_wire(independent)),
              'sweep_witness_B': len(witness_wire(stacks)), 'independent_tx_WU': weight(baseline, independent),
              'sweep_tx_WU': weight(tx, stacks), 'saved_WU': saved,
              'independent_host_verify_median_us': ordinary_us, 'sweep_host_verify_median_us': sweep_us}
    if n == 2:
        report['rejected_controls'] = negative_controls(tx, stacks, verifier, keys[0])
    return report


def main():
    with oqs.Signature(ALG) as signer, oqs.Signature(ALG) as verifier:
        key = signer.generate_keypair()
        scan_key = sha(b'public fixture scan key only')
        results = [run(n, signer, key, scan_key, verifier) for n in (1, 2, 8, 32)]
    print(json.dumps({'profile': 'SIT-BIP-0101/v1', 'algorithm': ALG, 'algorithm_version': signer.details.get('version'),
                      'host': platform.machine(), 'python': platform.python_version(), 'runs': results,
                      'timing_scope': 'Median of 15 host checks on decoded transactions, including digest, commitments and liboqs calls. Excludes disk, wire parsing and device I/O.'}, indent=2))


if __name__ == '__main__':
    main()
