"""Check receiver-local recovery of enrolled UOV public keys on the Core pod."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import statistics
import struct
import subprocess
import sys
import tempfile
import time

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
SCHEME = 'OV-Is-pkc'
OWNERS = 256
KEY_BYTES = 66576
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
REPLAYS = {
    'release_slh128s_complete_fors_floor_z3.py': 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186',
    'release_fe1_reference_prefix_induction_z3.py': 'd04ea8f681fd715aca99c8e1dc15fe19e25fa5be7b926154b6bbdc32dbd8ba98',
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def field_product(a, b):
    result = 0
    for _ in range(8):
        if b & 1:
            result ^= a
        a = ((a << 1) & 255) ^ (0x1b if a & 128 else 0)
        b >>= 1
    return result


TABLE = [bytes(field_product(a, b) for b in range(256)) for a in range(256)]
INVERSE = [0] + [row.index(1) for row in TABLE[1:]]


def formal_check():
    # The two syndromes of an undetected pair of symbol errors first give
    # e_i = e_j, then (i XOR j) * e_i = 0. Distinct slots give i XOR j != 0.
    coefficient, error = z3.BitVecs('coefficient error', 8)
    term = coefficient
    product = z3.BitVecVal(0, 8)
    for bit in range(8):
        product = product ^ z3.If(z3.Extract(bit, bit, error) == 1, term, z3.BitVecVal(0, 8))
        term = (term << 1) ^ z3.If(z3.Extract(7, 7, term) == 1, z3.BitVecVal(0x1b, 8), z3.BitVecVal(0, 8))
    solver = z3.Solver()
    solver.set(timeout=30000)
    solver.add(coefficient != 0, error != 0, product == 0)
    result = solver.check()
    require(result == z3.unsat, f'nonzero field product check returned {result}')
    # Check the exact byte lookup and inverse tables used by the decoder.
    identity = bytes(range(256))
    for difference in range(1, 256):
        require(TABLE[difference].translate(TABLE[INVERSE[difference]]) == identity, 'inverse table')
    # Run every owner pair through the production decoder at one symbol width.
    # Full-length liboqs keys are checked separately below.
    count = 0
    for i in range(256):
        for j in range(i + 1, 256):
            x, y = (29 * i + j) & 255, (71 * j + i) & 255
            p = bytes([x ^ y])
            q = bytes([TABLE[i][x] ^ TABLE[j][y]])
            require(decode_pair(i, j, p, q) == (bytes([x]), bytes([y])), 'pair decoder')
            count += 1
    return {'nonzero_product_counterexample': str(result), 'inverse_maps_checked': 255, 'owner_pairs_checked': count}


def xor(left, right):
    require(len(left) == len(right), 'unequal record widths')
    return (int.from_bytes(left, 'little') ^ int.from_bytes(right, 'little')).to_bytes(len(left), 'little')


def decode_pair(i, j, p, q):
    # p = x + y, q = i*x + j*y, all operations in GF(256).
    y = xor(q, p.translate(TABLE[i])).translate(TABLE[INVERSE[i ^ j]])
    return xor(p, y), y


def parity(slots):
    p = q = 0
    for index, key in enumerate(slots):
        if key is None:
            continue
        require(len(key) == KEY_BYTES, 'bad public key width')
        p ^= int.from_bytes(key, 'little')
        q ^= int.from_bytes(key.translate(TABLE[index]), 'little')
    return p.to_bytes(KEY_BYTES, 'little'), q.to_bytes(KEY_BYTES, 'little')


class RepairError(ValueError):
    pass


def recover(slots, records, bindings):
    missing = [i for i, key in enumerate(slots) if key is None]
    if len(missing) > 2:
        raise RepairError('parity capacity exceeded')
    result = list(slots)
    if missing:
        known_p, known_q = parity(slots)
        p = xor(records[0], known_p)
        if len(missing) == 1:
            recovered = (p,)
        else:
            q = xor(records[1], known_q)
            recovered = decode_pair(*missing, p, q)
        for index, key in zip(missing, recovered):
            result[index] = key
    if len(result) != len(bindings) or any(digest(key) != binding for key, binding in zip(result, bindings)):
        raise RepairError('owner binding mismatch')
    return result


def unsigned_sweep():
    # Deterministic synthetic prevouts and one P2TR-shaped output, in wire order.
    inputs = []
    for index in range(OWNERS):
        outpoint = digest(b'Sitoshi/UOV/fixture' + struct.pack('<H', index)) + bytes(4)
        inputs.append(outpoint + b'\x00' + b'\xff' * 4)
    output = struct.pack('<Q', 100000) + b'\x22\x51\x20' + digest(b'Sitoshi/UOV/payout')
    return struct.pack('<I', 2) + b'\xfd\x00\x01' + b''.join(inputs) + b'\x01' + output + bytes(4)


def expect_rejection(slots, records, bindings, reason):
    try:
        recover(slots, records, bindings)
    except RepairError as exc:
        require(str(exc) == reason, 'wrong rejection reason')
        return
    raise RuntimeError('unexpected recovery success')


def measure():
    # Enrollment is trusted input in this receiver experiment. Each owner keeps
    # its private key only long enough to sign the same unsigned transaction.
    body = unsigned_sweep()
    message = digest(b'Sitoshi/UOV/repair-fixture/v1' + body)
    keys, signatures = [], []
    for _ in range(OWNERS):
        with oqs.Signature(SCHEME) as signer:
            keys.append(signer.generate_keypair())
            signatures.append(signer.sign(message))
    bindings = [digest(key) for key in keys]
    require(len(set(bindings)) == OWNERS, 'duplicate enrollment')
    require(all(len(key) == KEY_BYTES for key in keys), 'unexpected public key size')
    require(all(len(sig) == 96 for sig in signatures), 'unexpected signature size')
    start = time.thread_time_ns()
    records = parity(keys)
    encode_ns = time.thread_time_ns() - start
    rows = []
    with oqs.Signature(SCHEME) as verifier:
        for missing in [(), (0,), (255,), (0, 1), (0, 255), (127, 128), (254, 255)]:
            damaged = list(keys)
            for index in missing:
                damaged[index] = None
            samples = []
            for _ in range(5):
                start = time.thread_time_ns()
                restored = recover(damaged, records, bindings)
                samples.append(time.thread_time_ns() - start)
            require(restored == keys, 'whole-key readback mismatch')
            require(all(verifier.verify(message, sig, key) for sig, key in zip(signatures, restored)), 'approval failure')
            rows.append({'missing_slots': list(missing), 'repair_and_binding_thread_ns': samples, 'median_ns': int(statistics.median(samples)), 'approvals_verified': len(signatures)})
    damaged = list(keys)
    damaged[0] = damaged[255] = None
    changed_q = bytes([records[1][0] ^ 1]) + records[1][1:]
    expect_rejection(damaged, (records[0], changed_q), bindings, 'owner binding mismatch')
    wrong_bindings = list(bindings)
    wrong_bindings[0] = bindings[1]
    expect_rejection(damaged, records, wrong_bindings, 'owner binding mismatch')
    damaged[1] = None
    expect_rejection(damaged, records, bindings, 'parity capacity exceeded')
    return {'scheme': SCHEME, 'owners': OWNERS, 'public_key_bytes': KEY_BYTES, 'raw_cache_bytes': sum(map(len, keys)), 'parity_bytes': sum(map(len, records)), 'authenticated_binding_bytes': sum(map(len, bindings)), 'unsigned_transaction_bytes': len(body), 'detached_signature_bytes': sum(map(len, signatures)), 'receiver_redelivery_bytes_for_tested_losses': 0, 'parity_build_thread_ns': encode_ns, 'approval_stream_sha256': digest(b''.join(signatures)).hex(), 'rows': rows, 'rejected_controls': ['changed parity', 'wrong owner binding', 'three missing keys']}


def replay():
    receipts = []
    for name, expected in REPLAYS.items():
        path = Path(__file__).with_name(name)
        require(digest(path.read_bytes()).hex() == expected, f'source changed: {name}')
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, text=True, capture_output=True, timeout=120)
        require(run.returncode == 0, name + '\n' + (run.stdout + run.stderr)[-1800:])
        decoder = json.JSONDecoder()
        for pos, char in enumerate(run.stdout):
            if char != '{':
                continue
            try:
                receipt, _ = decoder.raw_decode(run.stdout[pos:])
            except ValueError:
                continue
            if isinstance(receipt, dict) and receipt.get('status') == 'PASS':
                break
        else:
            raise RuntimeError('missing PASS receipt from ' + name)
        receipts.append({'script': name, 'source_sha256': expected, 'exit': run.returncode})
    return receipts


def update_draft(data, proof):
    path = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = path.read_bytes()
    marker = '// release-uov-two-key-erasure-repair-v1'
    if marker.encode() in original:
        return 'already recorded'
    medians = [r['median_ns'] for r in data['rows'] if r['missing_slots']]
    section = f'''\n\n{marker}
== Recovering missing UOV public keys at the receiver

Turn 1126 measured a 66,576-byte delivery cost for each missing compact UOV public key. A receiver with a previously authenticated roster of 256 owners can compute two parity records locally during enrollment. Together they occupy {data['parity_bytes']:,} bytes in addition to {data['raw_cache_bytes']:,} bytes of public keys and {data['authenticated_binding_bytes']:,} bytes of owner key hashes. The receiver must retain the parity, owner order and trusted hashes when key records are lost.

The first parity record is the bytewise sum in GF(256). The second weights each key by its distinct slot index in the same field. For two missing slots, their index difference is nonzero and has an inverse. Z3 excluded a zero product of two nonzero field elements. The decoder also recovered a test symbol pair at all {proof['owner_pairs_checked']:,} choices of two slots.

On one pinned Core pod CPU, the full-key fixture recovered each of the tested single and double losses using zero downloaded key bytes. Stock liboqs verified the same 256 detached approvals after each repair. Across the loss fixtures, median repair time including all owner-hash checks ranged from {min(medians)/1e6:.3f} to {max(medians)/1e6:.3f} ms over five runs per fixture. Changed parity in the two-loss case and an incorrect owner hash both stopped recovery. Three missing keys exceeded the decoder's capacity.

The fixture used synthetic prevouts. The storage and timing figures describe a receiver that has already obtained every key and retains the two parity records independently of the lost slots. Initial enrollment, complete cache loss, disk I/O and Bitcoin consensus verification are outside this experiment.
'''
    candidate = original + section.encode('utf-8')
    with tempfile.TemporaryDirectory(dir=path.parent) as td:
        pdf = Path(td) / 'draft.pdf'
        with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as out:
            staging = Path(out.name)
        try:
            staging.write_bytes(candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staging), str(pdf)], cwd=ROOT, check=True, timeout=100)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'draft compile produced no PDF')
            require(path.read_bytes() == original, 'archival draft changed during verification')
            os.replace(staging, path)
        finally:
            staging.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(digest(public.read_bytes()).hex() == V07, 'public v0.7 digest mismatch')
    print('Checking SLH-DSA and SIT-BIP-0304 receipts', file=sys.stderr, flush=True)
    replays = replay()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    proof = formal_check()
    print('Testing whole-key repairs and stock UOV approvals', file=sys.stderr, flush=True)
    data = measure()
    draft = update_draft(data, proof) if args.update_draft else 'check only'
    print(json.dumps({'status': 'PASS', 'pinned_cpu': cpu, 'z3_version': z3.get_version_string(), 'formal': proof, 'measurement': data, 'formal_replays': replays, 'public_v07_sha256': V07, 'draft': draft}, sort_keys=True))


if __name__ == '__main__':
    main()
