"""Measure exact upper-XMSS verification reuse for pure SLH-DSA-SHA2-128s.

Run without arguments for fresh disposable keys. --save FILE retains only the
public corpus. --replay FILE runs the same experiment on those exact bytes.
The C implementation is a single-threaded research verifier for 32-byte
messages and an empty FIPS 205 context. liboqs is the independent oracle.
"""
import argparse
import ctypes
import hashlib
import json
import os
import platform
import statistics
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import oqs

ALG = 'SLH_DSA_PURE_SHA2_128S'
COUNT = 256
C_SOURCE = r'''
#include <openssl/sha.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>

typedef unsigned char byte;
typedef struct {
    unsigned valid, leaf;
    byte pk[32], root[16], certificate[704];
} Entry;
static Entry table[512];
static unsigned hits;
void clear_cache(void) { memset(table, 0, sizeof table); hits = 0; }
unsigned cache_hits(void) { return hits; }
size_t cache_bytes(void) { return sizeof table; }

static void be32(byte *p, uint32_t x) {
    p[0] = (byte)(x >> 24); p[1] = (byte)(x >> 16);
    p[2] = (byte)(x >> 8); p[3] = (byte)x;
}
/* FIPS 205 SHA2 compressed address. Start each invocation from the
   precomputed public-seed block. The output may alias its input. */
static void thash(const SHA256_CTX *prefix, unsigned layer, uint64_t tree,
                  unsigned type, unsigned keypair, unsigned field1,
                  unsigned field2, const byte *data, size_t len, byte out[16]) {
    byte addr[22], digest[32];
    addr[0] = (byte)layer;
    for (int i = 8; i > 0; --i) { addr[i] = (byte)tree; tree >>= 8; }
    addr[9] = (byte)type;
    be32(addr + 10, keypair); be32(addr + 14, field1); be32(addr + 18, field2);
    SHA256_CTX h = *prefix;
    SHA256_Update(&h, addr, sizeof addr); SHA256_Update(&h, data, len);
    SHA256_Final(digest, &h); memcpy(out, digest, 16);
}

static void ascend(const SHA256_CTX *prefix, unsigned layer, uint64_t tree,
                   unsigned type, unsigned keypair, unsigned index,
                   unsigned height, const byte *path, byte node[16]) {
    for (unsigned j = 0; j < height; ++j) {
        byte pair[32]; unsigned side = index & 1U;
        memcpy(pair + 16 * side, node, 16);
        memcpy(pair + 16 * (1U - side), path + 16 * j, 16);
        index >>= 1;
        thash(prefix, layer, tree, type, keypair, j + 1, index, pair, 32, node);
    }
}

static void xmss(const SHA256_CTX *prefix, unsigned layer, uint64_t tree,
                 unsigned leaf, const byte *cert, byte node[16]) {
    unsigned digits[35], checksum = 0;
    byte ends[35 * 16];
    for (unsigned i = 0; i < 32; ++i) {
        digits[i] = (node[i / 2] >> ((i & 1U) ? 0 : 4)) & 15U;
        checksum += 15 - digits[i];
    }
    digits[32] = checksum >> 8; digits[33] = (checksum >> 4) & 15;
    digits[34] = checksum & 15;
    for (unsigned i = 0; i < 35; ++i) {
        byte *end = ends + 16 * i;
        memcpy(end, cert + 16 * i, 16);
        for (unsigned step = digits[i]; step < 15; ++step)
            thash(prefix, layer, tree, 0, leaf, i, step, end, 16, end);
    }
    thash(prefix, layer, tree, 1, leaf, 0, 0, ends, sizeof ends, node);
    ascend(prefix, layer, tree, 2, 0, leaf, 9, cert + sizeof ends, node);
}

int verify32(const byte *pk, const byte *msg, const byte *sig, size_t siglen,
             int use_cache) {
    if (siglen != 7856) return 0;
    byte block[64] = {0}, inner[32], expanded[32], node[16], roots[14 * 16];
    const byte pure_empty[2] = {0, 0}, counter[4] = {0};
    SHA256_CTX h, prefix;
    memcpy(block, pk, 16); SHA256_Init(&prefix); SHA256_Update(&prefix, block, 64);
    /* H_msg takes R, PK.seed, PK.root and the encoded pure-mode message. */
    SHA256_Init(&h); SHA256_Update(&h, sig, 16); SHA256_Update(&h, pk, 32);
    SHA256_Update(&h, pure_empty, 2); SHA256_Update(&h, msg, 32); SHA256_Final(inner, &h);
    SHA256_Init(&h); SHA256_Update(&h, sig, 16); SHA256_Update(&h, pk, 16);
    SHA256_Update(&h, inner, 32); SHA256_Update(&h, counter, 4); SHA256_Final(expanded, &h);
    uint64_t tree = 0;
    for (unsigned i = 21; i < 28; ++i) tree = (tree << 8) | expanded[i];
    tree &= (((uint64_t)1 << 54) - 1);
    unsigned leaf = ((unsigned)expanded[28] << 8 | expanded[29]) & 511;
    const byte *p = sig + 16;
    for (unsigned i = 0; i < 14; ++i) {
        unsigned index = 0;
        for (unsigned j = 12*i; j < 12*i + 12; ++j)
            index = (index << 1) | ((expanded[j/8] >> (7 - j%8)) & 1);
        index += i << 12;
        byte *root = roots + 16*i;
        thash(&prefix, 0, tree, 3, leaf, 0, index, p, 16, root);
        ascend(&prefix, 0, tree, 3, leaf, index, 12, p + 16, root);
        p += 13*16;
    }
    thash(&prefix, 0, tree, 4, leaf, 0, 0, roots, sizeof roots, node);
    for (unsigned layer = 0; layer < 6; ++layer) {
        xmss(&prefix, layer, tree, leaf, p, node);
        p += 704; leaf = (unsigned)(tree & 511); tree >>= 9;
    }
    if (tree != 0 || p + 704 != sig + siglen) return 0;
    if (!use_cache) {
        xmss(&prefix, 6, 0, leaf, p, node);
        return memcmp(node, pk + 16, 16) == 0;
    }
    unsigned slot = (leaf ^ ((unsigned)pk[0] << 8) ^ pk[1]) & 511;
    Entry *entry = &table[slot];
    if (entry->valid && entry->leaf == leaf && memcmp(entry->pk, pk, 32) == 0 &&
        memcmp(entry->root, node, 16) == 0 && memcmp(entry->certificate, p, 704) == 0) {
        ++hits; return 1;
    }
    byte input_root[16]; memcpy(input_root, node, 16);
    xmss(&prefix, 6, 0, leaf, p, node);
    if (memcmp(node, pk + 16, 16) != 0) return 0;
    entry->leaf = leaf; memcpy(entry->pk, pk, 32); memcpy(entry->root, input_root, 16);
    memcpy(entry->certificate, p, 704); entry->valid = 1;
    return 1;
}
'''


def check(condition, message):
    if not condition:
        raise ValueError(message)


def make_panel(shared):
    key = None
    if shared:
        with oqs.Signature(ALG) as signer:
            key = (signer.generate_keypair(), signer.export_secret_key())

    def sign_one(index):
        msg = hashlib.sha256(f'sitoshi/slh-xmss/{shared}/{index}'.encode()).digest()
        if key is None:
            with oqs.Signature(ALG) as signer:
                pk = signer.generate_keypair()
                sig = signer.sign(msg)
        else:
            pk, sk = key
            with oqs.Signature(ALG, secret_key=sk) as signer:
                sig = signer.sign(msg)
        return pk, msg, sig

    with ThreadPoolExecutor(max_workers=min(8, len(os.sched_getaffinity(0)))) as pool:
        return list(pool.map(sign_one, range(COUNT)))


def load_native(directory):
    source = Path(directory) / 'slh_cache.c'
    library = Path(directory) / 'slh_cache.so'
    source.write_text(C_SOURCE, encoding='ascii')
    subprocess.run(['cc', '-O3', '-std=c11', '-Wno-deprecated-declarations', '-shared',
                    '-fPIC', str(source), '-o', str(library), '-lcrypto'], check=True)
    lib = ctypes.CDLL(str(library))
    lib.verify32.argtypes = [ctypes.c_char_p] * 3 + [ctypes.c_size_t, ctypes.c_int]
    lib.verify32.restype = ctypes.c_int
    lib.clear_cache.argtypes = []; lib.clear_cache.restype = None
    lib.cache_hits.argtypes = []; lib.cache_hits.restype = ctypes.c_uint
    lib.cache_bytes.argtypes = []; lib.cache_bytes.restype = ctypes.c_size_t
    return lib


def change(data, index):
    value = bytearray(data)
    value[index] ^= 1
    return bytes(value)


def run_panel(lib, oracle, rows, shared):
    n = len(rows)
    check(all(len(k) == 32 and len(m) == 32 and len(s) == 7856 for k, m, s in rows), 'fixture lengths')
    check(len({m for _, m, _ in rows}) == n, 'duplicate message')
    check(len({k for k, _, _ in rows}) == (1 if shared else n), 'key ownership control')
    for pk, msg, sig in rows:
        check(oracle.verify(msg, sig, pk), 'stock rejected corpus')
    pk, msg, sig = rows[0]
    controls = [(pk, change(msg, 0), sig), (change(pk, 31), msg, sig),
                (change(pk, 0), msg, sig), (pk, msg, change(sig, 16)),
                (pk, msg, change(sig, len(sig) - 704)), (pk, msg, change(sig, -1)),
                (pk, msg, sig[:-1])]
    lib.clear_cache()
    check(lib.verify32(pk, msg, sig, len(sig), 1) == 1 and lib.cache_hits() == 0, 'cold admission')
    for key, message, signature in controls:
        check(not oracle.verify(message, signature, key), 'stock control')
        for mode in (0, 1):
            check(lib.verify32(key, message, signature, len(signature), mode) == 0, 'native control')
    check(lib.cache_hits() == 0, 'control credited a hit')
    check(lib.verify32(pk, msg, sig, len(sig), 1) == 1 and lib.cache_hits() == 1, 'warm replay')
    times = {'uncached': [], 'cached': [], 'stock': []}
    hits = []
    orders = [('uncached', 'cached', 'stock'), ('cached', 'stock', 'uncached'),
              ('stock', 'uncached', 'cached'), ('cached', 'uncached', 'stock'),
              ('uncached', 'stock', 'cached'), ('stock', 'cached', 'uncached')]
    for order in orders:
        for arm in order:
            lib.clear_cache()
            start = time.thread_time_ns()
            if arm == 'stock':
                accepted = sum(oracle.verify(m, s, k) for k, m, s in rows)
            else:
                cached = int(arm == 'cached')
                accepted = sum(lib.verify32(k, m, s, len(s), cached) for k, m, s in rows)
            elapsed = time.thread_time_ns() - start
            check(accepted == n, f'{arm} accepted {accepted}/{n}')
            times[arm].append(elapsed)
            if arm == 'cached':
                hits.append(lib.cache_hits())
    check(len(set(hits)) == 1, 'cache hits differ between identical cold starts')
    if not shared:
        check(hits[0] == 0, 'distinct keys received cache credit')
    savings = [(u-c)/n for u, c in zip(times['uncached'], times['cached'])]
    return {'messages': n, 'keys': 1 if shared else n, 'hits_per_cold_pass': hits[0],
            'controls_rejected_by_all_three_paths': len(controls), 'raw_panel_thread_ns': times,
            'median_ms_per_signature': {k: statistics.median(v)/n/1e6 for k, v in times.items()},
            'paired_median_ns_saved_per_signature': statistics.median(savings),
            'paired_rounds_cache_faster': sum(value > 0 for value in savings)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group()
    options.add_argument('--save', type=Path)
    options.add_argument('--replay', type=Path)
    args = parser.parse_args()
    if args.replay:
        encoded = json.loads(args.replay.read_text())
        panels = {name: [tuple(bytes.fromhex(v) for v in row) for row in rows]
                  for name, rows in encoded.items()}
    else:
        panels = {'shared': make_panel(True), 'distinct': make_panel(False)}
        if args.save:
            with args.save.open('x') as out:
                json.dump({name: [[v.hex() for v in row] for row in rows]
                           for name, rows in panels.items()}, out)
    check(set(panels) == {'shared', 'distinct'}, 'missing or unknown panel')
    check(all(len(rows) == COUNT for rows in panels.values()), 'panel length')
    fingerprint = hashlib.sha256()
    for name in ('shared', 'distinct'):
        for row in panels[name]:
            for value in row:
                fingerprint.update(value)
    with tempfile.TemporaryDirectory() as tmp, oqs.Signature(ALG) as oracle:
        lib = load_native(tmp)
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        results = [run_panel(lib, oracle, panels[name][:n], name == 'shared')
                   for n in (64, COUNT) for name in ('shared', 'distinct')]
        print(json.dumps({'algorithm': ALG, 'machine': platform.machine(), 'cpu': cpu,
                          'liboqs': oqs.oqs_version(), 'cache_table_bytes': lib.cache_bytes(),
                          'corpus_sha256': fingerprint.hexdigest(), 'panels': results,
                          'scope': 'Unique synthetic 32-byte messages. Cold means the software table is empty. CPU times include Python call overhead. No transaction parsing, persistent node cache, physical wallet or consensus repricing is modeled.'}))


if __name__ == '__main__':
    main()
