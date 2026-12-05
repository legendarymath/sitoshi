"""Measure complete detached-approval backups, including the historical public keys.

The PSBTs describe synthetic P2WSH spends. Each pair has identical transaction,
final witness, signer, enrollment slot and PQ signature. Only key carriage varies.
The trusted enrollment index is saved separately and counted in both totals.
"""
import hashlib
import json
import platform
import struct
import zlib
from contextlib import ExitStack

import oqs


PROFILES = (
    ('ML-DSA-44', 1312, 2420),
    ('Falcon-padded-512', 897, 666),
    ('SLH_DSA_PURE_SHA2_128S', 32, 7856),
)
HISTORIES = {
    'single_payment': [(0, 0)],
    'rotate_after_each_payment': [(0, 0), (1, 0)],
    'four_payments_one_key': [(0, i) for i in range(4)],
    'four_per_key_grouped': [(slot, i) for slot in range(2) for i in range(4)],
    'four_per_key_interleaved': [(slot, i) for i in range(4) for slot in range(2)],
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 4294967295:
        return b'\xfe' + struct.pack('<I', n)
    return b'\xff' + struct.pack('<Q', n)


def field(raw):
    return compact(len(raw)) + raw


def vector(items):
    return compact(len(items)) + b''.join(field(item) for item in items)


def pair(key, value):
    return field(key) + field(value)


def sha(raw):
    return hashlib.sha256(raw).digest()


APPROVAL_KEY = b'\xfc' + field(b'sitoshi-cost-study') + b'\x01'
WITNESS_SCRIPT = b'\x51'
SPK = b'\x00\x20' + sha(WITNESS_SCRIPT)


def payment(slot, index):
    outpoint = sha(b'fixture-prevout' + bytes([slot, index])) + struct.pack('<I', 0)
    vin = b'\x01' + outpoint + field(b'') + struct.pack('<I', 0xfffffffd)
    vout = b'\x01' + struct.pack('<Q', 9000 + index) + field(SPK)
    version, locktime = struct.pack('<I', 2), struct.pack('<I', 0)
    unsigned = version + vin + vout + locktime
    witness = vector([WITNESS_SCRIPT])
    signed = version + b'\x00\x01' + vin + vout + witness + locktime
    witness_utxo = struct.pack('<Q', 10000) + field(SPK)
    input_map = pair(b'\x01', witness_utxo) + pair(b'\x08', witness) + b'\x00'
    return unsigned, sha(sha(signed)), input_map


def psbt(unsigned, input_map, record):
    global_map = pair(b'\x00', unsigned) + pair(APPROVAL_KEY, record) + b'\x00'
    return b'psbt\xff' + global_map + input_map + b'\x00'


def backup_size(profile, trusted_index, key_store, documents):
    # One payload allows DEFLATE to reuse bytes across adjacent PSBTs. The
    # independently trusted index has the same encoding and cost in both cases.
    payload = b'SCB1' + field(profile) + vector(key_store) + vector(documents)
    packed = zlib.compress(payload, level=9)
    require(zlib.decompress(packed) == payload, 'compressed backup round trip')
    return {
        'psbt_payload_bytes': sum(map(len, documents)),
        'framed_key_store_bytes': len(vector(key_store)),
        'trusted_index_bytes': len(trusted_index),
        'raw_total_bytes': len(trusted_index) + len(payload),
        'deflate_total_bytes': len(trusted_index) + len(packed),
    }


def run_profile(name, public_width, signature_width):
    profile = name.encode('ascii')
    with ExitStack() as contexts:
        signers = [contexts.enter_context(oqs.Signature(name)) for _ in range(2)]
        public = [signer.generate_keypair() for signer in signers]
        require(public[0] != public[1], 'distinct historical keys required')
        require(all(len(k) == public_width for k in public), 'provider public key width')
        pins = [sha(b'SCB1-key' + field(profile) + key) for key in public]
        variants = {}
        for slot, signer in enumerate(signers):
            for index in range(4):
                unsigned, wtxid, input_map = payment(slot, index)
                message = b'SCB1-exact-witness' + field(profile) + bytes([slot]) + wtxid
                signature = signer.sign(message)
                require(len(signature) == signature_width, 'provider signature width')
                require(signer.verify(message, signature, public[slot]), 'approval verification')
                require(not signer.verify(message, signature, public[1-slot]), 'historical key control')
                full_record = b'\x00' + bytes([slot]) + field(public[slot]) + field(signature)
                ref_record = b'\x01' + bytes([slot]) + field(pins[slot]) + field(signature)
                variants[slot, index] = (psbt(unsigned, input_map, full_record),
                                         psbt(unsigned, input_map, ref_record))

    histories = {}
    for label, order in HISTORIES.items():
        slots = sorted({slot for slot, _ in order})
        trusted = b'SCI1' + field(profile) + vector([bytes([s]) + pins[s] for s in slots])
        keys = [bytes([s]) + public[s] for s in slots]
        full = backup_size(profile, trusted, [], [variants[k][0] for k in order])
        ref = backup_size(profile, trusted, keys, [variants[k][1] for k in order])
        raw_saved = full['raw_total_bytes'] - ref['raw_total_bytes']
        if len(order) == len(slots) or public_width == 32:
            require(raw_saved < 0, 'single-use or equal-width raw storage control')
        else:
            require(raw_saved > 0, 'reused large key raw storage control')
        histories[label] = {'payments': len(order), 'historical_keys': len(slots),
                            'full_key': full, 'key_reference': ref,
                            'raw_bytes_saved_by_reference': raw_saved,
                            'deflate_bytes_saved_by_reference': full['deflate_total_bytes'] - ref['deflate_total_bytes']}
    for layout in ('full_key', 'key_reference'):
        require(histories['four_per_key_grouped'][layout]['raw_total_bytes'] ==
                histories['four_per_key_interleaved'][layout]['raw_total_bytes'], 'raw order invariance')
    return histories


def main():
    results = {name: run_profile(name, pk, sig) for name, pk, sig in PROFILES}
    print(json.dumps({'result': 'PASS', 'profiles': results, 'python': platform.python_version(),
                      'zlib_runtime': zlib.ZLIB_RUNTIME_VERSION,
                      'verify_cmd': 'python3 implementation/crypto/hybrid_complete_backup_cost.py',
                      'scope': 'Serialized logical backups, fresh software signatures, independently trusted index. Compressed totals vary by sample. Synthetic outpoints. Filesystem allocation, redundancy, encryption and hardware signing are outside the measurement.'}, sort_keys=True))


if __name__ == '__main__':
    main()
