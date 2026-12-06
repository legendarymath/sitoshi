"""Check a packed ML-DSA-44 restore cache against independent liboqs keys.

Run from the repository root. The memory comparison covers the four retained
NTT(s1) polynomials. Matrix expansion, work buffers and the wallet process
are outside that measurement. Both layouts use the same scalar row product.
"""
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import oqs
import z3

Q = 8380417
N = 256
KEYS = 8
U32 = ct.c_uint32
U8 = ct.c_uint8
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
MARKER = '// release-mldsa44-restore-transform-cache-v1'
C_SOURCE = r'''
#include <stdint.h>
#include <string.h>

typedef struct { uint32_t v[1024]; } Dense;
typedef struct { uint8_t v[2944]; } Packed;
_Static_assert(sizeof(Dense) == 4096, "dense layout");
_Static_assert(sizeof(Packed) == 2944, "packed layout");

/* The final coefficient ends on the buffer boundary. Load only its bytes. */
static uint32_t read23(const uint8_t *p, unsigned i) {
    unsigned bit = 23u * i, offset = bit >> 3, shift = bit & 7u;
    unsigned count = (shift + 30u) / 8u;
    uint32_t word = 0;
    for (unsigned k = 0; k < count; ++k)
        word |= (uint32_t)p[offset + k] << (8u * k);
    return (word >> shift) & 0x7fffffu;
}
unsigned cache_bytes(unsigned packed) { return packed ? sizeof(Packed) : sizeof(Dense); }
void unpack_cache(const uint8_t *p, uint32_t *out) {
    for (unsigned i = 0; i < 1024; ++i) out[i] = read23(p, i);
}
/* a is the public 4-by-4 NTT matrix, in row, column, coefficient order. */
void row_products(const uint32_t *a, const uint8_t *cache, int packed, uint32_t *out) {
    for (unsigned row = 0; row < 4; ++row) {
        for (unsigned j = 0; j < 256; ++j) {
            uint64_t acc = 0;
            for (unsigned col = 0; col < 4; ++col) {
                unsigned i = col * 256 + j;
                uint32_t v;
                if (packed) v = read23(cache, i);
                else memcpy(&v, cache + sizeof(v) * i, sizeof(v));
                acc += (uint64_t)a[row * 1024 + i] * v;
            }
            out[row * 256 + j] = (uint32_t)(acc % 8380417u);
        }
    }
}
'''


def require(value, message):
    if not value:
        raise RuntimeError(message)


def formal():
    word = z3.BitVec('packed_window', 32)
    value = z3.BitVec('coefficient', 32)
    for shift in range(8):
        mask = z3.BitVecVal(0x7fffff << shift, 32)
        encoded = (word & ~mask) | (value << shift)
        decoded = z3.LShR(encoded, shift) & 0x7fffff
        solver = z3.Solver()
        solver.add(z3.ULT(value, Q), z3.Or(decoded != value, (encoded & ~mask) != (word & ~mask)))
        require(solver.check() == z3.unsat, f'packing at bit offset {shift}')
    i = z3.Int('coefficient_index')
    bit = 23 * i
    end = bit / 8 + ((bit % 8) + 30) / 8
    bounds = z3.Solver()
    bounds.add(i >= 0, i < 1024, end > 2944)
    require(bounds.check() == z3.unsat, 'native read extends beyond cache')
    bounds = z3.Solver()
    bounds.add(i == 1023, end == 2944)
    require(bounds.check() == z3.sat, 'last-byte endpoint')
    require(4 * (Q - 1) ** 2 < 2 ** 64, 'native accumulator width')
    # This cardinality bound concerns unrestricted field vectors. The wallet
    # can also keep the small secret and recompute its transform on demand.
    require(256 ** 2943 < Q ** 1024 <= 256 ** 2944, 'whole-byte cardinality')
    # Replay the adopted SIT-BIP-0002 first-use and transaction-local reference
    # accounting. At least one disclosure precedes any reference in this model.
    d, r = z3.Ints('disclosures references')
    charged = 3973 * d + 3907 * r
    budget = z3.Solver()
    budget.add(d >= 1, r >= 0, charged <= 4000000, d + r >= 1024)
    require(budget.check() == z3.unsat, '1024 checks fit frozen charged rows')
    endpoint = 3973 + 1022 * 3907
    require(endpoint <= 4000000 < endpoint + 3907, '1023-check accounting endpoint')
    return {'packing_offsets_unsat': 8, 'past_end': 'unsat', 'last_byte': 'sat', 'max_four_product_sum': 4 * (Q - 1) ** 2, 'SIT0002_charge_only_1023_WU': endpoint, 'SIT0002_1024_under_budget': 'unsat'}


ROOTS = [pow(1753, int(f'{i:08b}'[::-1], 2), Q) for i in range(N)]


def transform(poly, inverse=False):
    a = [v % Q for v in poly]
    index = 255 if inverse else 1
    lengths = (1, 2, 4, 8, 16, 32, 64, 128) if inverse else (128, 64, 32, 16, 8, 4, 2, 1)
    for length in lengths:
        for start in range(0, N, 2 * length):
            root = ROOTS[index]
            index += -1 if inverse else 1
            for j in range(start, start + length):
                x, y = a[j], a[j + length]
                if inverse:
                    a[j], a[j + length] = (x + y) % Q, ((y - x) * root) % Q
                else:
                    a[j], a[j + length] = (x + y * root) % Q, (x - y * root) % Q
    if inverse:
        scale = pow(N, -1, Q)
        return [v * scale % Q for v in a]
    return a


def fields(data, width):
    n, remainder = divmod(8 * len(data), width)
    require(remainder == 0, 'field alignment')
    value = int.from_bytes(data, 'little')
    return [(value >> (width * i)) & ((1 << width) - 1) for i in range(n)]


def pack(values, width):
    require(all(0 <= v < 1 << width for v in values), 'field out of range')
    word = sum(v << (width * i) for i, v in enumerate(values))
    return word.to_bytes((width * len(values) + 7) // 8, 'little')


def expand_matrix(rho):
    result = []
    for row in range(4):
        for col in range(4):
            stream = hashlib.shake_128(rho + bytes([col, row]))
            size = 840
            while True:
                raw = stream.digest(size)
                values = [int.from_bytes(raw[i:i+3], 'little') & 0x7fffff for i in range(0, size, 3)]
                accepted = [v for v in values if v < Q]
                if len(accepted) >= N:
                    result.extend(accepted[:N])
                    break
                size *= 2
    return (U32 * len(result))(*result)


def cache_buffer(values, packed):
    if packed:
        data = pack(values, 23)
    else:
        data = bytes((U32 * len(values))(*values))
    return (U8 * len(data)).from_buffer_copy(data)


def native_library(directory):
    source = directory / 'row_products.c'
    library = directory / 'row_products.so'
    source.write_text(C_SOURCE, encoding='utf-8')
    subprocess.run(['gcc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', str(source), '-o', str(library)], check=True)
    lib = ct.CDLL(str(library))
    lib.cache_bytes.argtypes = [ct.c_uint]
    lib.cache_bytes.restype = ct.c_uint
    lib.row_products.argtypes = [ct.POINTER(U32), ct.POINTER(U8), ct.c_int, ct.POINTER(U32)]
    lib.row_products.restype = None
    lib.unpack_cache.argtypes = [ct.POINTER(U8), ct.POINTER(U32)]
    lib.unpack_cache.restype = None
    # Include both field endpoints at every possible bit alignment.
    for offset in range(2):
        values = [(0, Q - 1)[((i // 8) + offset) % 2] for i in range(1024)]
        output = (U32 * 1024)()
        lib.unpack_cache(cache_buffer(values, True), output)
        require(list(output) == values, 'native boundary-vector decode')
    return lib


def restored_key(lib, pk, sk):
    require(len(pk) == 1312 and len(sk) == 2560, 'ML-DSA-44 encoding')
    rho = sk[:32]
    eta = fields(sk[128:896], 3)
    require(len(eta) == 2048 and max(eta) <= 4, 'eta coefficients')
    secret = [2 - v for v in eta]
    s1hat = []
    for j in range(0, 1024, N):
        s1hat.extend(transform(secret[j:j+N]))
    matrix = expand_matrix(rho)
    for packed in (False, True):
        cache = cache_buffer(s1hat, packed)
        require(len(cache) == lib.cache_bytes(packed), 'native cache extent')
        products = (U32 * 1024)()
        lib.row_products(matrix, cache, packed, products)
        t = []
        for j in range(0, 1024, N):
            restored = transform(products[j:j+N], inverse=True)
            t.extend((v + s) % Q for v, s in zip(restored, secret[1024+j:1024+j+N]))
        high = [(v + 4095) >> 13 for v in t]
        low_encoding = [4096 - (v - (h << 13)) for v, h in zip(t, high)]
        recovered = rho + pack(high, 10)
        require(recovered == pk, 'public-key reconstruction')
        require(pack(low_encoding, 13) == sk[896:], 'Power2Round secret-key bytes')
        require(hashlib.shake_256(recovered).digest(64) == sk[64:128], 'public-key digest in secret key')
    return recovered


def fresh_wallets(lib):
    for j in range(KEYS):
        with oqs.Signature('ML-DSA-44') as signer:
            pk = signer.generate_keypair()
            restored = restored_key(lib, pk, signer.export_secret_key())
            message = hashlib.sha256(b'Sitoshi restore cache test' + bytes([j]) + pk).digest()
            sig = signer.sign(message)
        with oqs.Signature('ML-DSA-44') as verifier:
            require(len(sig) == 2420 and verifier.verify(message, sig, restored), 'restored-key verification')
            changed = bytes([message[0] ^ 1]) + message[1:]
            require(not verifier.verify(changed, sig, restored), 'digest control')


def archive(directory, dense, packed):
    draft = Path('specs/drafts/SIT-BIP-0001.typ')
    body = f'''{MARKER}
== ML-DSA-44 wallet memory during signing and restore

Turn 2282 verified signatures from 16 independently generated keys on a host with a 32,768-byte guarded signing stack. The largest sampled written span reached 32,768 bytes. Total signing thread time was 13.103944 times the paired native total. Physical-device peak RAM and leakage remain open.

A separate restore test retained the four transformed secret polynomials in {packed:,} bytes. Four arrays of 32-bit coefficients occupied {dense:,} bytes. The {dense-packed:,}-byte saving applies to that cache. Matrix expansion, transform work buffers, stack overhead and output storage are additional. A wallet can also regenerate transforms from the encoded secret.

Both layouts rebuilt all 1,312 public-key bytes and the encoded rounding residual for each of eight fresh liboqs keys. Each restored key verified its payment-test digest and rejected a changed digest. Z3 checked all eight packing offsets and the final buffer boundary. The adopted SIT-BIP-0002 disclosure and reference rows still charge 3,973 and 3,907 WU. This experiment measured neither signing latency with the packed cache nor whole-device RAM.
'''
    original = draft.read_bytes()
    if MARKER.encode() in original:
        require(body.encode() in original.replace(b'\r\n', b'\n'), 'archive marker has different content')
        return 'already present'
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
    try:
        candidate.write_bytes(original + b'\n\n' + body.encode())
        shutil.copymode(draft, candidate)
        subprocess.run(['typst', 'compile', '--root', '.', str(candidate), str(directory / 'draft-check.pdf')], check=True)
        require(draft.read_bytes() == original, 'draft changed during compile')
        os.replace(candidate, draft)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    pdf = Path('specs/releases/Sitoshi-PQ-BTC-v1.3.pdf')
    digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
    require(digest == PUBLIC_HASH, 'public v1.3 digest')
    proof = formal()
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        lib = native_library(directory)
        dense, packed = lib.cache_bytes(0), lib.cache_bytes(1)
        fresh_wallets(lib)
        result = archive(directory, dense, packed)
    print(json.dumps({'status': 'PASS', 'independent_keys': KEYS, 'public_keys_checked_in_each_layout': KEYS, 'dense_cache_B': dense, 'packed_cache_B': packed, 'cache_saving_B': dense - packed, 'formal': proof, 'z3': z3.get_version_string(), 'draft': result, 'public_v1.3_sha256': digest}, sort_keys=True))


if __name__ == '__main__':
    main()
