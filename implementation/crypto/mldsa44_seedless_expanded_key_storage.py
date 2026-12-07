"""RunPod interop gate for backing up an existing expanded ML-DSA-44 key.

Use disposable liboqs enrollments. The Python arithmetic is a reference codec.
The authenticated record is a benchmark format, with no Bitcoin wire changes.
"""
import ctypes as ct
import ctypes.util
import hashlib
import hmac
import json
import os
import statistics
import time

import oqs


Q = 8380417
N = 256
ROWS = 4
SHORT_COUNT = 2 * ROWS * N
RADIX_LIMIT = 5 ** SHORT_COUNT
RADIX_BYTES = ((RADIX_LIMIT - 1).bit_length() + 7) // 8
COMPACT_BYTES = 64 + RADIX_BYTES
FULL_BYTES = 2560
PUBLIC_BYTES = 1312
METHOD = 'ML-DSA-44'
DOMAIN = b'Sitoshi/ML-DSA-44/seedless-backup/experiment-1\x00'
ROOTS = [pow(1753, int(format(i, '08b')[::-1], 2), Q) for i in range(N)]
INV_N = pow(N, -1, Q)


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def reject(operation, label):
    try:
        operation()
    except ValueError:
        return
    raise RuntimeError('unexpected acceptance: ' + label)


def pack_words(words, bits):
    value = 0
    for word in reversed(words):
        if not 0 <= word < 1 << bits:
            raise ValueError('word outside packing range')
        value = (value << bits) | word
    return value.to_bytes((len(words) * bits + 7) // 8, 'little')


def short_digits(expanded):
    if len(expanded) != FULL_BYTES:
        raise ValueError('expanded key length')
    packed = int.from_bytes(expanded[128:896], 'little')
    digits = [(packed >> (3 * i)) & 7 for i in range(SHORT_COUNT)]
    if any(d > 4 for d in digits):
        raise ValueError('invalid eta encoding')
    return digits


def compress(expanded):
    rank = 0
    for digit in reversed(short_digits(expanded)):
        rank = 5 * rank + digit
    return expanded[:64] + rank.to_bytes(RADIX_BYTES, 'little')


def transform(poly, inverse=False):
    out = list(poly)
    index = N if inverse else 0
    widths = (1, 2, 4, 8, 16, 32, 64, 128) if inverse else (128, 64, 32, 16, 8, 4, 2, 1)
    for width in widths:
        for start in range(0, N, 2 * width):
            index += -1 if inverse else 1
            root = ROOTS[index]
            for j in range(start, start + width):
                left, right = out[j], out[j + width]
                if inverse:
                    out[j] = (left + right) % Q
                    out[j + width] = (right - left) * root % Q
                else:
                    product = right * root % Q
                    out[j] = (left + product) % Q
                    out[j + width] = (left - product) % Q
    return [v * INV_N % Q for v in out] if inverse else out


def matrix_entry(rho, row, column):
    xof = hashlib.shake_128(rho + bytes((column, row)))
    stream = xof.digest(840)
    pos = 0
    coeffs = []
    while len(coeffs) < N:
        if pos == len(stream):
            stream = xof.digest(len(stream) + 168)
        word = int.from_bytes(stream[pos:pos + 3], 'little') & 0x7fffff
        pos += 3
        if word < Q:
            coeffs.append(word)
    return coeffs


def rebuild(compact, enrolled_pk):
    if len(compact) != COMPACT_BYTES or len(enrolled_pk) != PUBLIC_BYTES:
        raise ValueError('key width')
    rank = int.from_bytes(compact[64:], 'little')
    if rank >= RADIX_LIMIT:
        raise ValueError('noncanonical base-five payload')
    digits = []
    for _ in range(SHORT_COUNT):
        rank, digit = divmod(rank, 5)
        digits.append(digit)
    polys = [[2 - d for d in digits[i:i + N]] for i in range(0, SHORT_COUNT, N)]
    rho = compact[:32]
    s1hat = [transform(p) for p in polys[:ROWS]]
    high_rows = []
    low_rows = []
    for r in range(ROWS):
        acc = [0] * N
        for c in range(ROWS):
            entry = matrix_entry(rho, r, c)
            for j in range(N):
                acc[j] += entry[j] * s1hat[c][j]
        product = transform([x % Q for x in acc], inverse=True)
        t = [(x + y) % Q for x, y in zip(product, polys[ROWS + r])]
        high = [(x + 4095) >> 13 for x in t]
        low_encoded = [4096 - (x - (h << 13)) for x, h in zip(t, high)]
        high_rows.append(pack_words(high, 10))
        low_rows.append(pack_words(low_encoded, 13))
    public = rho + b''.join(high_rows)
    if not hmac.compare_digest(public, enrolled_pk):
        raise ValueError('reconstructed public key differs from enrollment')
    tr = hashlib.shake_256(public).digest(64)
    return compact[:64] + tr + pack_words(digits, 3) + b''.join(low_rows)


# Use OpenSSL EVP directly. No Python cryptography package or pip install.
P, I = ct.c_void_p, ct.c_int
IP = ct.POINTER(I)
crypto = ct.CDLL(ctypes.util.find_library('crypto') or 'libcrypto.so')


def bind(name, result, *args):
    fn = getattr(crypto, name)
    fn.restype, fn.argtypes = result, list(args)
    return fn


ctx_new = bind('EVP_CIPHER_CTX_new', P)
ctx_free = bind('EVP_CIPHER_CTX_free', None, P)
gcm = bind('EVP_aes_256_gcm', P)
init = bind('EVP_CipherInit_ex', I, P, P, P, P, P, I)
update = bind('EVP_CipherUpdate', I, P, P, IP, P, I)
final = bind('EVP_CipherFinal_ex', I, P, P, IP)
control = bind('EVP_CIPHER_CTX_ctrl', I, P, I, I, P)
openssl_version = bind('OpenSSL_version', ct.c_char_p, I)


def aead(key, nonce, aad, data, tag=None):
    encrypt = tag is None
    if len(key) != 32 or len(nonce) != 12 or (not encrypt and len(tag) != 16):
        raise ValueError('GCM parameter width')
    ctx = ctx_new()
    check(ctx, 'EVP allocation failed')
    out = ct.create_string_buffer(len(data) + 16)
    count = I()
    try:
        check(init(ctx, gcm(), None, key, nonce, int(encrypt)) == 1, 'GCM init')
        if aad:
            check(update(ctx, None, ct.byref(count), aad, len(aad)) == 1, 'GCM AAD')
        check(update(ctx, out, ct.byref(count), data, len(data)) == 1, 'GCM data')
        used = count.value
        if not encrypt:
            check(control(ctx, 0x11, 16, tag) == 1, 'GCM set tag')
        ok = final(ctx, ct.byref(out, used), ct.byref(count))
        if ok != 1:
            if encrypt:
                raise RuntimeError('GCM encryption final failed')
            raise ValueError('record authentication failed')
        result = out.raw[:used + count.value]
        if encrypt:
            mac = ct.create_string_buffer(16)
            check(control(ctx, 0x10, 16, mac) == 1, 'GCM get tag')
            result += mac.raw
        return result
    finally:
        ctx_free(ctx)
        ct.memset(out, 0, ct.sizeof(out))


def record_key(root, salt):
    prk = hmac.digest(salt, root, 'sha256')
    return hmac.digest(prk, DOMAIN + b'key\x01', 'sha256')


def seal(root, descriptor, mode, payload):
    salt, nonce = os.urandom(32), os.urandom(12)
    header = bytes((1, mode)) + salt + nonce
    return header + aead(record_key(root, salt), nonce, DOMAIN + descriptor + header, payload)


def unseal(root, descriptor, record):
    if len(record) < 62 or record[0] != 1 or record[1] not in (0, 1):
        raise ValueError('record header')
    size = (FULL_BYTES, COMPACT_BYTES)[record[1]]
    if len(record) != size + 62:
        raise ValueError('record length')
    return aead(record_key(root, record[2:34]), record[34:46], DOMAIN + descriptor + record[:46], record[46:-16], record[-16:])


def flipped(data, offset):
    changed = bytearray(data)
    changed[offset] ^= 1
    return bytes(changed)


def run():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    # AES-256-GCM known answer: zero key, 96-bit zero IV, one zero block, no AAD.
    vector = bytes.fromhex('cea7403d4d606b6e074ec5d3baf39d18d0d1c8a799996bf0265b98b5d48ab919')
    check(aead(bytes(32), bytes(12), b'', bytes(16)) == vector, 'OpenSSL encrypt KAT')
    check(aead(bytes(32), bytes(12), b'', vector[:16], vector[16:]) == bytes(16), 'OpenSSL decrypt KAT')
    check(COMPACT_BYTES == 659, 'base-five width')
    probe = [(j * j + 3 * j + 7) % Q for j in range(N)]
    check(transform(transform(probe), inverse=True) == probe, 'NTT round trip')
    root = os.urandom(32)
    rows = []
    times = []
    for slot in range(4):
        with oqs.Signature(METHOD) as enrollment:
            pk = bytes(enrollment.generate_keypair())
            original = bytes(enrollment.export_secret_key())
        descriptor = slot.to_bytes(4, 'big') + pk
        compact = compress(original)
        check(rebuild(compact, pk) == original, 'lossy conversion at enrollment')
        reject(lambda: rebuild(compact[:64] + RADIX_LIMIT.to_bytes(RADIX_BYTES, 'little'), pk), 'first unused rank')
        reject(lambda: rebuild(compact, flipped(pk, 32)), 'unrelated enrolled key')
        for mode, payload in enumerate((original, compact)):
            record = seal(root, descriptor, mode, payload)
            controls = []
            for name, changed in [('header', flipped(record, 0)), ('mode', flipped(record, 1)), ('salt', flipped(record, 2)), ('nonce', flipped(record, 34)), ('ciphertext', flipped(record, 46)), ('tag', flipped(record, -1)), ('truncated', record[:-1]), ('trailing', record + b'\x00')]:
                reject(lambda: unseal(root, descriptor, changed), name)
                controls.append(name)
            for name, key, desc in [('offline_key', flipped(root, 0), descriptor), ('slot', root, flipped(descriptor, 0)), ('enrolled_pk', root, flipped(descriptor, 4))]:
                reject(lambda: unseal(key, desc, record), name)
                controls.append(name)
            start = time.thread_time_ns()
            raw = unseal(root, descriptor, record)
            opened = time.thread_time_ns()
            recovered = rebuild(raw, descriptor[4:]) if mode else raw
            finished = time.thread_time_ns()
            check(hmac.compare_digest(recovered, original), 'expanded secret differs')
            payment = hashlib.sha256(DOMAIN + b'payment' + bytes((slot, mode)) + os.urandom(32)).digest()
            with oqs.Signature(METHOD, secret_key=recovered) as signer:
                sig = signer.sign(payment)
            with oqs.Signature(METHOD) as verifier:
                check(verifier.verify(payment, sig, pk), 'restored payment rejected')
                check(not verifier.verify(flipped(payment, 0), sig, pk), 'changed payment accepted')
            if mode:
                times.append(finished - opened)
            rows.append(dict(slot=slot, representation=('full', 'compact')[mode], payload_bytes=len(raw), record_bytes=len(record), descriptor_bytes=len(descriptor), signature_bytes=len(sig), open_cpu_ns=opened - start, rebuild_cpu_ns=finished - opened if mode else None, exact_secret=True, payment_verified=True, changed_payment_rejected=True, rejected_controls=controls))
    full, small = ({r['record_bytes'] for r in rows if r['representation'] == name} for name in ('full', 'compact'))
    check(len(full) == len(small) == 1 and len(rows) == 8, 'inconsistent receipt')
    saved = full.pop() - small.pop()
    check(saved == FULL_BYTES - COMPACT_BYTES, 'paired framing difference')
    print(json.dumps(dict(status='PASS', liboqs=oqs.oqs_version(), openssl=openssl_version(0).decode(), core=core, shared_offline_key_bytes=len(root), enrollments=4, restores=len(rows), encrypted_bytes_saved_per_key=saved, median_compact_rebuild_cpu_ns=statistics.median(times), rows=rows, scope='Authenticated encrypted record and original descriptor required. Exact K is checked against enrollment in the experiment. Public-key reconstruction alone does not authenticate K. Timing covers host reference arithmetic. Physical signing RAM, leakage, backup durability and cross-build import remain unmeasured.')))


if __name__ == '__main__':
    run()
