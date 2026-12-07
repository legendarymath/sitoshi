"""Compare two external recovery descriptors for already-enrolled ML-DSA-44 keys.

Run with the pod Python that provides oqs. Only synthetic enrollment keys are used.
The compact descriptor supports recovery. A watch-only wallet needing the full
public key must still store it or obtain it independently.
"""
import ctypes as ct
import ctypes.util
import hashlib
import hmac
import json
import os
import secrets
import statistics
import subprocess
import sys
import time

import oqs

SUITE = 'ML-DSA-44'
DOMAIN = b'Sitoshi/seedless-ML-DSA-44/recovery-test/v1/'
Q = 8380417
N = 256
ROOTS = [pow(1753, int(f'{i:08b}'[::-1], 2), Q) for i in range(N)]
INV_N = pow(N, -1, Q)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def keyed(key, data):
    return hmac.digest(key, data, 'sha256')


def pack(values, width):
    if any(x < 0 or x >= 1 << width for x in values):
        raise ValueError('coefficient outside packing range')
    acc = sum(x << (width * i) for i, x in enumerate(values))
    return acc.to_bytes((width * len(values) + 7) // 8, 'little')


def compact_secret(sk):
    require(len(sk) == 2560, 'unexpected stock signing key length')
    bits = int.from_bytes(sk[128:896], 'little')
    rank = 0
    for i in reversed(range(2048)):
        digit = (bits >> (3 * i)) & 7
        require(digit < 5, 'noncanonical stock eta field')
        rank = rank * 5 + digit
    return sk[:64] + rank.to_bytes(595, 'little')


def transform(values, inverse=False):
    a = values.copy()
    step = 1 if inverse else 128
    k = 256 if inverse else 0
    while 1 <= step <= 128:
        for start in range(0, N, 2 * step):
            k += -1 if inverse else 1
            root = ROOTS[k]
            for j in range(start, start + step):
                x, y = a[j], a[j + step]
                if inverse:
                    a[j], a[j + step] = (x + y) % Q, (-root * (x - y)) % Q
                else:
                    t = root * y
                    a[j], a[j + step] = (x + t) % Q, (x - t) % Q
        step = step * 2 if inverse else step // 2
    return [(x * INV_N) % Q for x in a] if inverse else a


def matrix_entry(rho, row, col):
    xof = hashlib.shake_128(rho + bytes((col, row)))
    length = 840
    while True:
        raw = xof.digest(length)
        result = []
        for pos in range(0, length, 3):
            x = int.from_bytes(raw[pos:pos + 3], 'little') & 0x7fffff
            if x < Q:
                result.append(x)
                if len(result) == N:
                    return result
        length *= 2


def rebuild(payload):
    if len(payload) != 659:
        raise ValueError('compact payload length')
    rho, k = payload[:32], payload[32:64]
    rank = int.from_bytes(payload[64:], 'little')
    digits = []
    for _ in range(2048):
        rank, d = divmod(rank, 5)
        digits.append(d)
    if rank:
        raise ValueError('noncanonical base-five payload')
    short = [[2 - x for x in digits[i:i + N]] for i in range(0, len(digits), N)]
    s1hat = [transform(poly) for poly in short[:4]]
    t1, low = [], []
    for row in range(4):
        accum = [0] * N
        for col in range(4):
            a = matrix_entry(rho, row, col)
            for i in range(N):
                accum[i] += a[i] * s1hat[col][i]
        for x, s in zip(transform(accum, True), short[4 + row]):
            t = (x + s) % Q
            high = (t + 4095) >> 13
            t1.append(high)
            low.append(4096 - (t - (high << 13)))
    pk = rho + pack(t1, 10)
    sk = rho + k + hashlib.shake_256(pk).digest(64) + pack(digits, 3) + pack(low, 13)
    return pk, sk


def native(name, result, *args):
    fn = getattr(CRYPTO, name)
    fn.restype, fn.argtypes = result, list(args)
    return fn


CRYPTO = ct.CDLL(ctypes.util.find_library('crypto') or 'libcrypto.so.3')
P, I, IP = ct.c_void_p, ct.c_int, ct.POINTER(ct.c_int)
ctx_new = native('EVP_CIPHER_CTX_new', P)
ctx_free = native('EVP_CIPHER_CTX_free', None, P)
aes_gcm = native('EVP_aes_256_gcm', P)
cipher_init = native('EVP_CipherInit_ex', I, P, P, P, P, P, I)
cipher_update = native('EVP_CipherUpdate', I, P, P, IP, P, I)
cipher_final = native('EVP_CipherFinal_ex', I, P, P, IP)
ctrl = native('EVP_CIPHER_CTX_ctrl', I, P, I, I, P)


def gcm(encrypt, key, nonce, aad, data, tag=b''):
    ctx = ctx_new()
    require(ctx, 'EVP context allocation')
    try:
        require(cipher_init(ctx, aes_gcm(), None, key, nonce, int(encrypt)) == 1, 'GCM init')
        n = I()
        out = ct.create_string_buffer(len(data) + 16)
        require(cipher_update(ctx, None, ct.byref(n), aad, len(aad)) == 1, 'GCM AAD')
        require(cipher_update(ctx, out, ct.byref(n), data, len(data)) == 1, 'GCM update')
        used = n.value
        tagbuf = ct.create_string_buffer(16)
        if not encrypt:
            if len(tag) != 16:
                raise ValueError('GCM tag length')
            tagbuf.raw = tag
            require(ctrl(ctx, 0x11, 16, tagbuf) == 1, 'GCM set tag')
        if cipher_final(ctx, ct.byref(out, used), ct.byref(n)) != 1:
            if encrypt:
                raise RuntimeError('GCM encryption failed')
            raise ValueError('record authentication')
        result = out.raw[:used + n.value]
        if encrypt:
            require(ctrl(ctx, 0x10, 16, tagbuf) == 1, 'GCM get tag')
            return result + tagbuf.raw
        return result
    finally:
        ctx_free(ctx)


def enrollment_tag(root, slot, pk, sk):
    return keyed(keyed(root, DOMAIN + b'enrollment key'), slot + pk + sk)


def record_key(root, salt):
    return keyed(root, DOMAIN + b'record key/' + salt)


def seal(mode, root, descriptor, payload):
    header = b'SMR1' + bytes([mode])
    salt, nonce = secrets.token_bytes(16), secrets.token_bytes(12)
    body = gcm(True, record_key(root, salt), nonce, DOMAIN + header + descriptor, payload)
    return header + salt + nonce + body


def recover(root, descriptor, record):
    if len(record) != 5 + 16 + 12 + 659 + 16 or record[:4] != b'SMR1':
        raise ValueError('record framing')
    mode = record[4]
    if mode not in (0, 1) or len(descriptor) != (1316, 36)[mode]:
        raise ValueError('descriptor framing')
    payload = gcm(False, record_key(root, record[5:21]), record[21:33],
                  DOMAIN + record[:5] + descriptor, record[33:-16], record[-16:])
    pk, sk = rebuild(payload)
    expected = pk if mode == 0 else enrollment_tag(root, descriptor[:4], pk, sk)
    if not hmac.compare_digest(expected, descriptor[4:]):
        raise ValueError('enrollment mismatch')
    return pk, sk


def worker():
    request = json.load(sys.stdin)
    root, descriptor, record, payment = [bytes.fromhex(request[k]) for k in ('root', 'descriptor', 'record', 'payment')]
    start = time.thread_time_ns()
    pk, sk = recover(root, descriptor, record)
    duration = time.thread_time_ns() - start
    with oqs.Signature(SUITE, secret_key=sk) as signer:
        sig = signer.sign(payment)
    print(json.dumps({'pk_hash': digest(pk), 'sk_hash': digest(sk), 'signature': sig.hex(), 'restore_cpu_ns': duration}))


def fresh(root, descriptor, record, payment):
    request = dict(root=root.hex(), descriptor=descriptor.hex(), record=record.hex(), payment=payment.hex())
    child = subprocess.run([sys.executable, os.path.abspath(__file__), 'restore'], input=json.dumps(request),
                           capture_output=True, text=True, timeout=60)
    require(child.returncode == 0, 'fresh restore failed: ' + child.stderr[-800:])
    return json.loads(child.stdout.splitlines()[-1])


def flip(data, pos):
    return data[:pos] + bytes([data[pos] ^ 1]) + data[pos + 1:]


def rejected(root, descriptor, record, reason):
    try:
        recover(root, descriptor, record)
    except ValueError as err:
        require(str(err) == reason, 'wrong rejection stage')
        return
    raise RuntimeError('invalid restore accepted')


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    root = secrets.token_bytes(32)
    rows = []
    for index in range(4):
        slot = index.to_bytes(4, 'big')
        with oqs.Signature(SUITE) as stock:
            pk = stock.generate_keypair()
            sk = stock.export_secret_key()
            payload = compact_secret(sk)
            require(rebuild(payload) == (pk, sk), 'stock enrollment byte mismatch')
            descriptors = [slot + pk, slot + enrollment_tag(root, slot, pk, sk)]
            for mode in (index % 2, 1 - index % 2):
                descriptor = descriptors[mode]
                record = seal(mode, root, descriptor, payload)
                message = hashlib.sha256(DOMAIN + b'payment' + slot + bytes([mode]) + secrets.token_bytes(32)).digest()
                restored = fresh(root, descriptor, record, message)
                require(restored['pk_hash'] == digest(pk) and restored['sk_hash'] == digest(sk), 'fresh restore digest mismatch')
                sig = bytes.fromhex(restored['signature'])
                require(stock.verify(message, sig, pk), 'stock payment verification')
                require(not stock.verify(flip(message, 0), sig, pk), 'changed payment accepted')
                for pos in (0, len(descriptor) - 1):
                    rejected(root, flip(descriptor, pos), record, 'record authentication')
                rejected(flip(root, 0), descriptor, record, 'record authentication')
                rejected(root, descriptor, flip(record, 33), 'record authentication')
                rejected(root, descriptor, flip(record, len(record) - 1), 'record authentication')
                rejected(root, descriptor, record[:-1], 'record framing')
                if mode == 1:
                    other = flip(payload, 32)
                    other_pk, other_sk = rebuild(other)
                    require(other_pk == pk and other_sk == flip(sk, 32), 'K-only control setup')
                    rejected(root, descriptor, seal(mode, root, descriptor, other), 'enrollment mismatch')
                rows.append({'slot': index, 'mode': mode, 'descriptor_B': len(descriptor), 'record_B': len(record),
                             'payload_B': len(payload), 'per_key_B': len(descriptor) + len(record),
                             'fresh_restore_cpu_ns': restored['restore_cpu_ns'], 'signature_B': len(sig)})
    totals = [len(root) + sum(r['per_key_B'] for r in rows if r['mode'] == m) for m in (0, 1)]
    require(totals[0] - totals[1] == 4 * (1316 - 36), 'paired recovery inventory')
    print(json.dumps({'status': 'PASS', 'suite': SUITE, 'cpu': cpu, 'rows': rows, 'shared_offline_root_B': len(root),
                      'four_key_inventory_B': dict(full_public_descriptor=totals[0], enrollment_tag=totals[1]),
                      'exact_enrollment_byte_comparisons': 4, 'fresh_secret_digest_matches': len(rows),
                      'payments_verified': len(rows), 'changed_payments_rejected': len(rows), 'authenticated_K_edits_rejected': 4,
                      'median_restore_cpu_ns': [statistics.median(r['fresh_restore_cpu_ns'] for r in rows if r['mode'] == m) for m in (0, 1)],
                      'scope': 'Paired experimental framing. T2490 records need re-enrollment. Inventory counts one shared root and one copy of each descriptor and ciphertext. A separately retained watch-only key, redundant media and filesystem overhead are outside the comparison. A trusted enrollment copy is required to detect rollback. Timing covers authenticated open, Python reconstruction and descriptor comparison on one host.'}))


if __name__ == '__main__':
    if sys.argv[1:] == ['restore']:
        worker()
    else:
        main()
