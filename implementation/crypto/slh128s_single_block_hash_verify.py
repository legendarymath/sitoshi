"""Compare two SHA2-128s verifiers on identical pure FIPS 205 signatures.

Run with --fixtures FILE to retain the public test panel and replay it later.
The file contains messages, public keys and signatures only.
"""
import argparse
import ctypes
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile
import time

import oqs


SOURCE = r'''
#include <openssl/crypto.h>
#include <openssl/sha.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>

typedef unsigned char byte;
typedef struct {
    SHA256_CTX prefix;
    int direct;
} verifier;

static void put32(byte *dst, uint32_t value) {
    for (int i = 3; i >= 0; --i) {
        dst[i] = (byte)value;
        value >>= 8;
    }
}

static void address(byte out[22], unsigned layer, uint64_t tree, unsigned type,
                    unsigned keypair, unsigned height, unsigned index) {
    out[0] = (byte)layer;
    for (int i = 8; i >= 1; --i) {
        out[i] = (byte)tree;
        tree >>= 8;
    }
    out[9] = (byte)type;
    put32(out + 10, keypair);
    put32(out + 14, height);
    put32(out + 18, index);
}

static void prepare(verifier *v, const byte *public_seed, int direct) {
    byte block[64] = {0};
    memcpy(block, public_seed, 16);
    SHA256_Init(&v->prefix);
    SHA256_Update(&v->prefix, block, sizeof(block));
    v->direct = direct;
}

static void tweak_hash(const verifier *v, const byte addr[22], const byte *input,
                       size_t size, byte out[16]) {
    SHA256_CTX state = v->prefix;
    if (v->direct && (size == 16 || size == 32)) {
        byte tail[64] = {0};
        memcpy(tail, addr, 22);
        memcpy(tail + 22, input, size);
        tail[22 + size] = 0x80;
        /* Upper four length bytes are zero. Include the prehashed seed block. */
        put32(tail + 60, (uint32_t)((64 + 22 + size) * 8));
        SHA256_Transform(&state, tail);
        for (int i = 0; i < 4; ++i) put32(out + 4 * i, state.h[i]);
    } else {
        byte digest[32];
        SHA256_Update(&state, addr, 22);
        SHA256_Update(&state, input, size);
        SHA256_Final(digest, &state);
        memcpy(out, digest, 16);
    }
}

int short_hash(const byte *seed, const byte *addr, const byte *input, size_t size,
               int direct, byte *out) {
    if (size != 16 && size != 32) return 0;
    verifier v;
    prepare(&v, seed, direct);
    tweak_hash(&v, addr, input, size, out);
    return 1;
}

const char *crypto_version(void) { return OpenSSL_version(OPENSSL_VERSION); }

static void message_digest(const byte *pk, const byte *r, const byte *msg,
                           size_t size, byte digest[32]) {
    const byte pure_empty_context[2] = {0, 0};
    const byte counter[4] = {0, 0, 0, 0};
    byte inner[32];
    SHA256_CTX state;
    SHA256_Init(&state);
    SHA256_Update(&state, r, 16);
    SHA256_Update(&state, pk, 32);
    SHA256_Update(&state, pure_empty_context, 2);
    SHA256_Update(&state, msg, size);
    SHA256_Final(inner, &state);
    /* The 128s message digest uses the first 30 bytes of MGF1 block zero. */
    SHA256_Init(&state);
    SHA256_Update(&state, r, 16);
    SHA256_Update(&state, pk, 16);
    SHA256_Update(&state, inner, 32);
    SHA256_Update(&state, counter, 4);
    SHA256_Final(digest, &state);
}

static void parent(const verifier *v, const byte addr[22], unsigned child_index,
                   byte node[16], const byte sibling[16]) {
    byte pair[32];
    unsigned side = child_index & 1U;
    memcpy(pair + 16 * side, node, 16);
    memcpy(pair + 16 * (1U - side), sibling, 16);
    tweak_hash(v, addr, pair, sizeof(pair), node);
}

static const byte *fors(const verifier *v, const byte *sig, const byte *digest,
                        uint64_t tree, unsigned leaf, byte root[16]) {
    byte roots[14 * 16], addr[22];
    for (unsigned i = 0; i < 14; ++i) {
        unsigned index = 0;
        for (unsigned j = 0; j < 12; ++j) {
            unsigned bit = 12 * i + j;
            index = (index << 1) | ((digest[bit / 8] >> (7 - bit % 8)) & 1U);
        }
        index += i << 12;
        byte *node = roots + 16 * i;
        address(addr, 0, tree, 3, leaf, 0, index);
        tweak_hash(v, addr, sig, 16, node);
        sig += 16;
        for (unsigned h = 1; h <= 12; ++h) {
            address(addr, 0, tree, 3, leaf, h, index >> 1);
            parent(v, addr, index, node, sig);
            sig += 16;
            index >>= 1;
        }
    }
    address(addr, 0, tree, 4, leaf, 0, 0);
    tweak_hash(v, addr, roots, sizeof(roots), root);
    return sig;
}

static const byte *xmss(const verifier *v, const byte *sig, unsigned layer,
                        uint64_t tree, unsigned leaf, byte root[16]) {
    unsigned digits[35], checksum = 0;
    byte ends[35 * 16], addr[22];
    for (unsigned i = 0; i < 32; ++i) {
        digits[i] = (root[i / 2] >> ((i & 1) ? 0 : 4)) & 15U;
        checksum += 15 - digits[i];
    }
    digits[32] = checksum >> 8;
    digits[33] = (checksum >> 4) & 15U;
    digits[34] = checksum & 15U;
    for (unsigned i = 0; i < 35; ++i) {
        byte *node = ends + 16 * i;
        memcpy(node, sig, 16);
        sig += 16;
        address(addr, layer, tree, 0, leaf, i, 0);
        for (unsigned step = digits[i]; step < 15; ++step) {
            put32(addr + 18, step);
            tweak_hash(v, addr, node, 16, node);
        }
    }
    address(addr, layer, tree, 1, leaf, 0, 0);
    tweak_hash(v, addr, ends, sizeof(ends), root);
    for (unsigned h = 1; h <= 9; ++h) {
        address(addr, layer, tree, 2, 0, h, leaf >> 1);
        parent(v, addr, leaf, root, sig);
        sig += 16;
        leaf >>= 1;
    }
    return sig;
}

int check(const byte *pk, size_t pk_size, const byte *msg, size_t msg_size,
          const byte *sig, size_t sig_size, int direct) {
    if (pk_size != 32 || sig_size != 7856) return 0;
    const byte *end = sig + sig_size;
    byte digest[32], root[16];
    verifier v;
    prepare(&v, pk, direct);
    message_digest(pk, sig, msg, msg_size, digest);
    uint64_t tree = 0;
    for (unsigned i = 21; i < 28; ++i) tree = (tree << 8) | digest[i];
    tree &= (UINT64_C(1) << 54) - 1;
    unsigned leaf = (((unsigned)digest[28] << 8) | digest[29]) & 511U;
    sig = fors(&v, sig + 16, digest, tree, leaf, root);
    for (unsigned layer = 0; layer < 7; ++layer) {
        sig = xmss(&v, sig, layer, tree, leaf, root);
        leaf = (unsigned)(tree & 511U);
        tree >>= 9;
    }
    return sig == end && memcmp(root, pk + 16, 16) == 0;
}
'''


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def select_scheme():
    for name in oqs.get_enabled_sig_mechanisms():
        normalized = name.upper().replace('-', '').replace('_', '')
        if normalized in ('SLHDSAPURESHA2128S', 'SLHDSASHA2128S'):
            return name
    raise RuntimeError('pure SHA2-128s missing from liboqs')


def panel(path, name):
    if path and path.exists():
        data = json.loads(path.read_text())
        require(data['scheme'] == name, 'fixture scheme mismatch')
        rows = [tuple(bytes.fromhex(row[key]) for key in ('pk', 'msg', 'sig')) for row in data['rows']]
    else:
        rows = []
        for i in range(16):
            msg = hashlib.sha256(b'Sitoshi/SLH128s/payment/' + bytes([i])).digest()
            with oqs.Signature(name) as signer:
                pk = signer.generate_keypair()
                rows.append((pk, msg, signer.sign(msg)))
    require(len(rows) == 16 and len({row[0] for row in rows}) == 16, 'need 16 independent public keys')
    require(all(tuple(map(len, row)) == (32, 32, 7856) for row in rows), 'wrong fixture widths')
    return rows


def bind(directory):
    src = directory / 'verify.c'
    lib = directory / 'verify.so'
    src.write_text(SOURCE)
    subprocess.run(['cc', '-O3', '-std=c11', '-fPIC', '-shared', '-Wno-deprecated-declarations', str(src), '-lcrypto', '-o', str(lib)], check=True)
    mod = ctypes.CDLL(str(lib))
    buf, size, integer = ctypes.c_char_p, ctypes.c_size_t, ctypes.c_int
    mod.check.argtypes = [buf, size, buf, size, buf, size, integer]
    mod.check.restype = integer
    mod.short_hash.argtypes = [buf, buf, buf, size, integer, ctypes.POINTER(ctypes.c_char)]
    mod.short_hash.restype = integer
    mod.crypto_version.argtypes = []
    mod.crypto_version.restype = buf
    return mod


def validate_blocks(mod):
    count = 0
    for size in (16, 32):
        for i in range(128):
            material = hashlib.shake_256(b'SLH short hash fixture' + bytes([size, i])).digest(38 + size)
            seed, addr, value = material[:16], material[16:38], material[38:]
            expected = hashlib.sha256(seed + bytes(48) + addr + value).digest()[:16]
            for mode in (0, 1):
                out = ctypes.create_string_buffer(16)
                ok = mod.short_hash(seed, addr, value, size, mode, out)
                require(ok and out.raw == expected, 'short hash disagrees with hashlib')
                count += 1
    return count


def flip(value, index):
    changed = bytearray(value)
    changed[index] ^= 1
    return bytes(changed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fixtures', type=Path)
    args = parser.parse_args()
    affinity = os.sched_getaffinity(0)
    cpu = min(affinity)
    os.sched_setaffinity(0, {cpu})
    scheme = select_scheme()
    rows = panel(args.fixtures, scheme)
    fixture_hash = hashlib.sha256(b''.join(b''.join(row) for row in rows)).hexdigest()
    with tempfile.TemporaryDirectory() as tmp, oqs.Signature(scheme) as stock:
        mod = bind(Path(tmp))
        block_checks = validate_blocks(mod)

        def native(pk, msg, sig, mode):
            return bool(mod.check(pk, len(pk), msg, len(msg), sig, len(sig), mode))

        methods = {
            'incremental': lambda pk, msg, sig: native(pk, msg, sig, 0),
            'padded_block': lambda pk, msg, sig: native(pk, msg, sig, 1),
            'stock': lambda pk, msg, sig: stock.verify(msg, sig, pk),
        }
        pk, msg, sig = rows[0]
        controls = {'public_seed': (flip(pk, 0), msg, sig), 'public_root': (flip(pk, 16), msg, sig), 'payment': (pk, flip(msg, 0), sig)}
        for label, offset in [('randomizer', 0), ('fors_secret', 16), ('fors_sibling', 32), ('first_wots', 16 + 14 * 13 * 16), ('top_sibling', len(sig) - 1)]:
            controls[label] = (pk, msg, flip(sig, offset))
        for label, verify in methods.items():
            require(all(verify(*row) for row in rows), label + ' rejected a stock signature')
            for field, changed in controls.items():
                require(not verify(*changed), label + ' accepted changed ' + field)
        for mode in (0, 1):
            for framed in (sig[:-1], sig + b'\0'):
                require(not native(pk, msg, framed, mode), 'native verifier accepted wrong signature size')

        if args.fixtures and not args.fixtures.exists():
            values = [dict(zip(('pk', 'msg', 'sig'), (x.hex() for x in row))) for row in rows]
            with args.fixtures.open('x') as dst:
                json.dump({'scheme': scheme, 'rows': values}, dst)
        print(json.dumps({'scheme': scheme, 'openssl': mod.crypto_version().decode(), 'architecture': platform.machine(), 'pinned_cpu': cpu, 'fixture_sha256': fixture_hash, 'short_hash_checks': block_checks, 'changed_fields_rejected_by_each': list(controls)}))
        for width in (1, len(rows)):
            batch = rows[:width]
            raw = {name: [] for name in methods}
            paired = []
            for order in itertools.permutations(methods):
                elapsed = {}
                for name in order:
                    verify = methods[name]
                    start = time.thread_time_ns()
                    accepted = sum(verify(*row) for row in batch)
                    elapsed[name] = time.thread_time_ns() - start
                    require(accepted == width, 'timed verification failed')
                    raw[name].append(elapsed[name])
                paired.append(elapsed['padded_block'] / elapsed['incremental'])
            print(json.dumps({'payments': width, 'signature_B': sum(len(row[2]) for row in batch), 'thread_cpu_ns': raw, 'median_ms': {name: statistics.median(samples) / 1e6 for name, samples in raw.items()}, 'padded_over_incremental_paired': paired, 'padded_faster_pairs': sum(r < 1 for r in paired)}))
    print(json.dumps({'status': 'verified', 'scope': 'Pure SHA2-128s with empty context, synthetic independent keys, warm one-core verification. Native modes share the full verifier and Python wrapper. Stock uses its own wrapper. Measures neither signing RAM nor Bitcoin block connection.'}))


if __name__ == '__main__':
    main()
