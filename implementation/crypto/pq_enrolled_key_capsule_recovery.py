"""Measure exact backup and recovery of independently enrolled liboqs keys.

Public research fixtures only. The offline key and the encrypted records are
both required for recovery. The caller supplies the enrolled public descriptor.
Nothing is written to disk. Worker stdin/stdout carry private test material;
the public report contains only sizes, times, fingerprints and dispositions.
"""
import hashlib
import hmac
import json
import os
import secrets
import statistics
import struct
import subprocess
import sys
import time

import oqs


DOMAIN = b'Sitoshi/enrolled-key-backup/v1\x00'
VERSION = b'\x01'
NONCE_BYTES = 12
TAG_BYTES = 16
SUITES = {
    1: ('ML-DSA-44',),
    2: ('Falcon-padded-512',),
    3: ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SLH_DSA_PURE_SHA2_128s'),
    4: ('MAYO-1',),
    5: ('SQIsign-p324-3',),
}
FULL = 0
SLH_SECRET_FIELDS = 1


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


# Use the installed AEAD implementation. Both backends use the same wire format.
try:
    from cryptography.exceptions import InvalidTag
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM

    def encrypt(key, nonce, payload, aad):
        return AESGCM(key).encrypt(nonce, payload, aad)

    def decrypt(key, nonce, body, aad):
        try:
            return AESGCM(key).decrypt(nonce, body, aad)
        except InvalidTag as error:
            raise ValueError('record authentication failed') from error

    AEAD_BACKEND = 'cryptography AESGCM'
except ImportError:
    from Crypto.Cipher import AES

    def encrypt(key, nonce, payload, aad):
        cipher = AES.new(key, AES.MODE_GCM, nonce=nonce, mac_len=TAG_BYTES)
        cipher.update(aad)
        ciphertext, tag = cipher.encrypt_and_digest(payload)
        return ciphertext + tag

    def decrypt(key, nonce, body, aad):
        cipher = AES.new(key, AES.MODE_GCM, nonce=nonce, mac_len=TAG_BYTES)
        cipher.update(aad)
        return cipher.decrypt_and_verify(body[:-TAG_BYTES], body[-TAG_BYTES:])

    AEAD_BACKEND = 'PyCryptodome AES-GCM'


def method_for(suite):
    enabled = set(oqs.get_enabled_sig_mechanisms())
    for candidate in SUITES[suite]:
        if candidate in enabled:
            return candidate
    raise RuntimeError(f'required liboqs suite unavailable: {SUITES[suite]}')


def descriptor(suite, slot, public):
    # Fixed suite identifier, big-endian wallet slot, then the stock public key.
    return struct.pack('>BI', suite, slot) + public


def record_key(root, salt):
    # RFC 5869 HKDF-SHA-256, one output block. Each seal draws a new salt.
    prk = hmac.digest(salt, root, 'sha256')
    return hmac.digest(prk, DOMAIN + b'AES-256-GCM\x01', 'sha256')


def seal(root, desc, mode, payload):
    salt = secrets.token_bytes(32)
    nonce = secrets.token_bytes(NONCE_BYTES)
    header = VERSION + bytes([mode]) + salt + nonce
    body = encrypt(record_key(root, salt), nonce, payload, DOMAIN + header + desc)
    return header + body


def restore(root, desc, record, wanted_mode, secret_len, public_len):
    if len(root) != 32 or len(desc) != 5 + public_len:
        raise ValueError('invalid root or descriptor length')
    suite = desc[0]
    if wanted_mode == FULL:
        payload_len = secret_len
    elif wanted_mode == SLH_SECRET_FIELDS and suite == 3 and (secret_len, public_len) == (64, 32):
        payload_len = 32
    else:
        raise ValueError('unsupported key representation')
    header_len = 2 + 32 + NONCE_BYTES
    if len(record) != header_len + payload_len + TAG_BYTES:
        raise ValueError('invalid record length')
    header = record[:header_len]
    if header[:2] != VERSION + bytes([wanted_mode]):
        raise ValueError('invalid version or representation')
    payload = decrypt(record_key(root, header[2:34]), header[34:], record[header_len:], DOMAIN + header + desc)
    return payload if wanted_mode == FULL else payload + desc[5:]


def flipped(value, offset):
    data = bytearray(value)
    data[offset] ^= 1
    return bytes(data)


def negative_controls(root, desc, record, mode, sk_len, pk_len):
    cases = {
        'offline_key': (flipped(root, 0), desc, record),
        'descriptor_suite': (root, flipped(desc, 0), record),
        'descriptor_slot': (root, flipped(desc, 4), record),
        'descriptor_public_key': (root, flipped(desc, 5), record),
        'version': (root, desc, flipped(record, 0)),
        'representation': (root, desc, flipped(record, 1)),
        'salt': (root, desc, flipped(record, 2)),
        'nonce': (root, desc, flipped(record, 34)),
        'ciphertext': (root, desc, flipped(record, 46)),
        'tag': (root, desc, flipped(record, -1)),
        'truncated': (root, desc, record[:-1]),
        'trailing_byte': (root, desc, record + b'\x00'),
    }
    for label, args in cases.items():
        try:
            restore(*args, mode, sk_len, pk_len)
        except ValueError:
            continue
        raise RuntimeError(f'released secret on failed control: {label}')
    return list(cases)


def worker(action, request):
    suite = request['suite']
    method = method_for(suite)
    if action == 'enroll':
        root = bytes.fromhex(request['root'])
        with oqs.Signature(method) as signer:
            public = signer.generate_keypair()
            secret = signer.export_secret_key()
        desc = descriptor(suite, request['slot'], public)
        records = {'full': seal(root, desc, FULL, secret).hex()}
        if suite == 3:
            require(len(secret) == 64 and len(public) == 32 and secret[32:] == public,
                    'installed SLH secret-key layout does not support public-suffix omission')
            records['slh_secret_fields'] = seal(root, desc, SLH_SECRET_FIELDS, secret[:32]).hex()
        return {'desc': desc.hex(), 'records': records, 'oracle': hashlib.sha256(secret).hexdigest(),
                'secret_bytes': len(secret), 'method': method}
    desc = bytes.fromhex(request['desc'])
    payment = bytes.fromhex(request['payment'])
    if action == 'verify':
        signature = bytes.fromhex(request['signature'])
        with oqs.Signature(method) as verifier:
            require(verifier.verify(payment, signature, desc[5:]), 'enrolled key rejected restored payment')
            require(not verifier.verify(flipped(payment, 0), signature, desc[5:]), 'changed payment accepted')
        return {'verified': True}
    require(action == 'recover', 'unknown worker action')
    root = bytes.fromhex(request['root'])
    record = bytes.fromhex(request['record'])
    mode = request['mode']
    with oqs.Signature(method) as implementation:
        sk_len = implementation.details['length_secret_key']
        pk_len = implementation.details['length_public_key']
    require(desc[0] == suite, 'wrong suite selected by caller')
    start = time.thread_time_ns()
    secret = restore(root, desc, record, mode, sk_len, pk_len)
    restore_ns = time.thread_time_ns() - start
    with oqs.Signature(method, secret_key=secret) as signer:
        signature = signer.sign(payment)
    controls = negative_controls(root, desc, record, mode, sk_len, pk_len)
    return {'signature': signature.hex(), 'oracle': hashlib.sha256(secret).hexdigest(),
            'restore_ns': restore_ns, 'controls': controls}


def invoke(action, request):
    run = subprocess.run([sys.executable, __file__, action], input=json.dumps(request), text=True,
                         capture_output=True, timeout=180, check=False)
    if run.returncode:
        raise RuntimeError(f'{action} worker failed: {run.stderr[-2400:]}')
    # Some liboqs-python builds emit a startup notice on stdout.
    return json.loads(run.stdout.splitlines()[-1])


def main():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    root = secrets.token_bytes(32).hex()
    rows = []
    slots = []
    stored_records = set()
    for suite in SUITES:
        for slot in (0, 1):
            base = {'suite': suite, 'slot': slot, 'root': root}
            enrolled = invoke('enroll', base)
            desc = bytes.fromhex(enrolled['desc'])
            require(desc[:5] == struct.pack('>BI', suite, slot), 'enrollment returned wrong descriptor')
            sizes = {}
            for label, wire in enrolled['records'].items():
                require(wire not in stored_records, 'duplicate encrypted fixture')
                stored_records.add(wire)
                payment = secrets.token_bytes(32).hex()
                mode = FULL if label == 'full' else SLH_SECRET_FIELDS
                request = dict(base, payment=payment, desc=desc.hex(), record=wire, mode=mode)
                recovered = invoke('recover', request)
                # The recovery worker never receives the enrollment fingerprint or native key.
                require(hmac.compare_digest(enrolled['oracle'], recovered['oracle']), 'native secret changed')
                independent = invoke('verify', {'suite': suite, 'payment': payment, 'desc': desc.hex(),
                                                'signature': recovered['signature']})
                require(independent['verified'], 'independent verification failed')
                sizes[label] = len(bytes.fromhex(wire))
                rows.append({'method': enrolled['method'], 'slot': slot, 'representation': label,
                             'public_key_sha256': hashlib.sha256(desc[5:]).hexdigest(),
                             'public_key_bytes': len(desc) - 5, 'descriptor_bytes': len(desc),
                             'native_secret_bytes': enrolled['secret_bytes'], 'record_bytes': sizes[label],
                             'signature_bytes': len(bytes.fromhex(recovered['signature'])),
                             'restore_thread_ns': recovered['restore_ns'], 'exact_secret': True,
                             'payment_verified': True, 'changed_payment_rejected': True,
                             'rejected_controls': recovered['controls']})
            if suite == 3:
                require(sizes['full'] - sizes['slh_secret_fields'] == len(desc) - 5,
                        'SLH record saving disagrees with omitted public-key bytes')
            slots.append((len(desc), sizes))
    require(len({row['public_key_sha256'] for row in rows}) == len(slots), 'enrollments reused a key')
    totals = {'offline_root_bytes': len(bytes.fromhex(root)), 'descriptor_bytes': sum(d for d, _ in slots),
              'all_full_record_bytes': sum(s['full'] for _, s in slots),
              'slh_compact_otherwise_full_record_bytes': sum(min(s.values()) for _, s in slots)}
    print(json.dumps({'status': 'PASS', 'core': core, 'liboqs': oqs.oqs_version(), 'aead': AEAD_BACKEND,
                      'enrollments': len(slots), 'tested_restores': len(rows), 'inventory': totals,
                      'rows': rows, 'scope': 'Existing stock keys on one installed build. The offline root alone cannot recover a lost record. Descriptor bytes are counted once per enrollment. Timings cover one record opening per fresh worker and include first-use backend costs. The test does not measure physical wallet RAM, descriptor durability, cross-build secret import or Bitcoin consensus acceptance.'}, sort_keys=True))


if __name__ == '__main__':
    if len(sys.argv) == 1:
        main()
    else:
        print(json.dumps(worker(sys.argv[1], json.load(sys.stdin))))
