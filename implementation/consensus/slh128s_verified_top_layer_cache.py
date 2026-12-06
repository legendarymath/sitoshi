"""Measure reuse of verified SLH-DSA-SHA2-128s top layers across distinct signatures.

Run from the repository root with the pod Python. The timed paths share all
native code except the optional top-layer lookup and insertion. liboqs supplies
an independent acceptance oracle. Keys are ephemeral and never written to disk.
"""
import ctypes
import hashlib
import json
import os
import platform
import random
import statistics
import subprocess
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / 'benchmarks/slh128s_verified_top_layer_cache.json'
PANEL_SIZE = 96
ROUNDS = 9
NATIVE = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <vector>
#include <openssl/sha.h>

using Byte = unsigned char;
using Node = std::array<Byte, 16>;
constexpr unsigned height = 9, chains = 35;
constexpr unsigned layer_bytes = (chains + height) * 16;
constexpr unsigned signature_bytes = 7856;
static_assert(16 + 14 * 13 * 16 + 7 * layer_bytes == signature_bytes);

void put_be(Byte *out, uint64_t value, unsigned size) {
    for (unsigned i = size; i > 0; --i) {
        out[i - 1] = static_cast<Byte>(value);
        value >>= 8;
    }
}
uint64_t read_be(const Byte *p, unsigned size) {
    uint64_t x = 0;
    for (unsigned i = 0; i < size; ++i) x = (x << 8) | p[i];
    return x;
}
struct Address {
    Byte bytes[22]{};
    Address(unsigned layer, uint64_t tree, unsigned type, unsigned keypair) {
        bytes[0] = static_cast<Byte>(layer);
        put_be(bytes + 1, tree, 8);
        bytes[9] = static_cast<Byte>(type);
        put_be(bytes + 10, keypair, 4);
    }
    void position(unsigned first, unsigned second) {
        put_be(bytes + 14, first, 4);
        put_be(bytes + 18, second, 4);
    }
};
struct Hashes {
    SHA256_CTX prefix;
    explicit Hashes(const Byte *pk) {
        Byte padded[64]{};
        std::memcpy(padded, pk, 16);
        SHA256_Init(&prefix);
        SHA256_Update(&prefix, padded, sizeof(padded));
    }
    Node hash(const Address &addr, const Byte *data, size_t length) const {
        SHA256_CTX ctx = prefix;
        Byte full[32];
        SHA256_Update(&ctx, addr.bytes, sizeof(addr.bytes));
        SHA256_Update(&ctx, data, length);
        SHA256_Final(full, &ctx);
        Node out;
        std::copy_n(full, out.size(), out.begin());
        return out;
    }
};
Node climb(const Hashes &h, Address addr, Node current, unsigned index,
           const Byte *siblings, unsigned levels) {
    for (unsigned level = 0; level < levels; ++level) {
        Byte pair[32];
        const unsigned side = index & 1;
        std::memcpy(pair + side * 16, current.data(), 16);
        std::memcpy(pair + (1 - side) * 16, siblings + level * 16, 16);
        index >>= 1;
        addr.position(level + 1, index);
        current = h.hash(addr, pair, sizeof(pair));
    }
    return current;
}
Node fors(const Hashes &h, const Byte *digest, uint64_t tree, unsigned leaf,
          const Byte *sig) {
    Byte roots[14 * 16];
    Address a(0, tree, 3, leaf);
    for (unsigned i = 0; i < 14; ++i) {
        unsigned index = 0;
        for (unsigned b = 12*i; b < 12*(i+1); ++b)
            index = 2*index + ((digest[b/8] >> (7 - b%8)) & 1);
        index += i << 12;
        a.position(0, index);
        Node node = h.hash(a, sig, 16);
        node = climb(h, a, node, index, sig + 16, 12);
        std::memcpy(roots + i*16, node.data(), 16);
        sig += 13*16;
    }
    return h.hash(Address(0, tree, 4, leaf), roots, sizeof(roots));
}
Node xmss(const Hashes &h, const Node &message, unsigned layer, uint64_t tree,
          unsigned leaf, const Byte *sig) {
    unsigned digits[chains], checksum = 0;
    for (unsigned i = 0; i < 32; ++i) {
        digits[i] = (message[i/2] >> ((i%2) ? 0 : 4)) & 15;
        checksum += 15 - digits[i];
    }
    digits[32] = checksum >> 8;
    digits[33] = (checksum >> 4) & 15;
    digits[34] = checksum & 15;
    Byte endpoints[chains * 16];
    Address a(layer, tree, 0, leaf);
    for (unsigned i = 0; i < chains; ++i) {
        Node x;
        std::copy_n(sig + i*16, 16, x.begin());
        for (unsigned j = digits[i]; j < 15; ++j) {
            a.position(i, j);
            x = h.hash(a, x.data(), x.size());
        }
        std::memcpy(endpoints + i*16, x.data(), 16);
    }
    Node pk = h.hash(Address(layer, tree, 1, leaf), endpoints, sizeof(endpoints));
    return climb(h, Address(layer, tree, 2, 0), pk, leaf, sig + chains*16, height);
}
struct Slot {
    bool live = false;
    Byte pk[32]{};
    Node input{};
    Byte proof[layer_bytes]{};
    bool matches(const Byte *key, const Node &node, const Byte *suffix) const {
        return live && std::memcmp(pk, key, sizeof(pk)) == 0 && input == node
               && std::memcmp(proof, suffix, sizeof(proof)) == 0;
    }
    void remember(const Byte *key, const Node &node, const Byte *suffix) {
        std::memcpy(pk, key, sizeof(pk));
        input = node;
        std::memcpy(proof, suffix, sizeof(proof));
        live = true;
    }
};
// Fixed-size records contain pk[32], application message[32], signature[7856].
bool verify(const Byte *record, std::vector<Slot> &slots, unsigned &hits) {
    const Byte *pk = record, *msg = record + 32, *sig = record + 64;
    Byte preimage[16 + 32 + 2 + 32]{};
    std::memcpy(preimage, sig, 16);
    std::memcpy(preimage + 16, pk, 32);
    // Pure SLH-DSA with empty context prefixes the application message with 00 00.
    std::memcpy(preimage + 50, msg, 32);
    Byte mgf[16 + 16 + 32 + 4]{};
    std::memcpy(mgf, sig, 16);
    std::memcpy(mgf + 16, pk, 16);
    SHA256(preimage, sizeof(preimage), mgf + 32);
    Byte digest[32];
    SHA256(mgf, sizeof(mgf), digest);
    uint64_t tree = read_be(digest + 21, 7) & ((uint64_t(1) << 54) - 1);
    unsigned leaf = read_be(digest + 28, 2) & 511;
    Hashes hashes(pk);
    Node node = fors(hashes, digest, tree, leaf, sig + 16);
    const Byte *proof = sig + 16 + 14*13*16;
    for (unsigned layer = 0; layer < 6; ++layer) {
        node = xmss(hashes, node, layer, tree, leaf, proof);
        leaf = tree & 511;
        tree >>= 9;
        proof += layer_bytes;
    }
    // For this parameter set the final tree is always zero. Its leaf selects
    // the slot. The key, input node and complete final proof must match exactly.
    Slot *slot = slots.empty() ? nullptr : &slots[leaf];
    if (slot && slot->matches(pk, node, proof)) {
        ++hits;
        return true;
    }
    Node root = xmss(hashes, node, 6, tree, leaf, proof);
    bool valid = std::memcmp(root.data(), pk + 16, 16) == 0;
    if (slot && valid) slot->remember(pk, node, proof);
    return valid;
}
extern "C" unsigned run_panel(const Byte *records, unsigned n, int cache,
                              unsigned *hits) {
    std::vector<Slot> slots(cache ? 512 : 0);
    *hits = 0;
    unsigned accepted = 0;
    for (unsigned i = 0; i < n; ++i)
        accepted += verify(records + size_t(i)*(64 + signature_bytes), slots, *hits);
    return accepted;
}
extern "C" unsigned slot_bytes() { return sizeof(Slot); }
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sign_chunk(task):
    alg, secret, pk, messages = task
    with oqs.Signature(alg, secret_key=secret) as signer:
        return [pk + msg + signer.sign(msg) for msg in messages]


def fixtures(alg):
    tasks = []
    for group, key_count in enumerate((1, 8)):
        keys = []
        for _ in range(key_count):
            with oqs.Signature(alg) as signer:
                pk = signer.generate_keypair()
                keys.append((signer.export_secret_key(), pk))
        for start in range(0, PANEL_SIZE, 8):
            # Interleave keys on the many-key panel after signing in small batches.
            indices = range(start, start + 8) if group == 0 else None
            if indices is None:
                continue
            messages = [payment_digest(group, i) for i in indices]
            tasks.append((alg, *keys[0], messages))
        if group == 1:
            for key_index, key in enumerate(keys):
                messages = [payment_digest(group, i) for i in range(key_index, PANEL_SIZE, key_count)]
                tasks.append((alg, *key, messages))
    workers = min(8, len(os.sched_getaffinity(0)))
    with ProcessPoolExecutor(max_workers=workers) as pool:
        records = [record for chunk in pool.map(sign_chunk, tasks) for record in chunk]
    by_msg = {r[32:64]: r for r in records}
    require(len(by_msg) == 2 * PANEL_SIZE, 'duplicate message')
    panels = [[by_msg[payment_digest(g, i)] for i in range(PANEL_SIZE)] for g in range(2)]
    for rows, expected in zip(panels, (1, 8)):
        require(len({r[:32] for r in rows}) == expected, 'key distribution')
        require(all(len(r) == 7920 for r in rows), 'unexpected signature or key size')
    return panels


def payment_digest(group, index):
    return hashlib.sha256(b'Sitoshi/SLH/top-layer/fixture/v1' + bytes([group]) + index.to_bytes(4, 'big')).digest()


def native_api(library):
    native = ctypes.CDLL(str(library))
    native.run_panel.argtypes = [ctypes.c_char_p, ctypes.c_uint, ctypes.c_int, ctypes.POINTER(ctypes.c_uint)]
    native.run_panel.restype = ctypes.c_uint
    native.slot_bytes.argtypes = []
    native.slot_bytes.restype = ctypes.c_uint

    def run(blob, cached):
        require(blob and len(blob) % 7920 == 0, 'partial record')
        hits = ctypes.c_uint()
        start = time.thread_time_ns()
        valid = native.run_panel(blob, len(blob) // 7920, cached, ctypes.byref(hits))
        elapsed = time.thread_time_ns() - start
        return valid, hits.value, elapsed

    return run, native.slot_bytes()


def controls(alg, run, panels):
    with oqs.Signature(alg) as oracle:
        for rows in panels:
            for record in rows:
                require(oracle.verify(record[32:64], record[64:], record[:32]), 'liboqs fixture rejection')
        good = panels[0][0]
        require(run(good * 2, True)[:2] == (2, 1), 'positive cache control')
        offsets = {'public_root': 31, 'message': 32, 'randomizer': 64, 'fors_secret': 80,
                   'top_wots': len(good) - 704, 'top_auth_path': len(good) - 1}
        for name, offset in offsets.items():
            bad = bytearray(good)
            bad[offset] ^= 1
            bad = bytes(bad)
            require(not oracle.verify(bad[32:64], bad[64:], bad[:32]), 'oracle accepted ' + name)
            require(run(bad, False)[:2] == (0, 0), 'native accepted ' + name)
            require(run(good + bad, True)[:2] == (1, 0), 'populated cache accepted ' + name)
            require(run(good + bad + good, True)[:2] == (2, 1), 'cache state changed after ' + name)
    return list(offsets)


def measure(run, panels):
    samples = []
    for trial in range(ROUNDS):
        for group in ((0, 1) if trial % 2 == 0 else (1, 0)):
            rows = panels[group].copy()
            random.Random(41000 + trial).shuffle(rows)
            blob = b''.join(rows)
            cached_first = (group + trial) % 2 == 1
            results = {}
            for enabled in (cached_first, not cached_first):
                accepted, hits, ns = run(blob, enabled)
                require(accepted == len(rows) and ns > 0, 'timed verification failed')
                require(enabled or hits == 0, 'unexpected baseline hit')
                results[enabled] = (hits, ns)
            hits, cached_ns = results[True]
            plain_ns = results[False][1]
            samples.append(dict(trial=trial, keys=(1, 8)[group], cached_first=cached_first,
                                hits=hits, payments=len(rows), baseline_cpu_ns=plain_ns,
                                cached_cpu_ns=cached_ns, paired_ns_saved=plain_ns-cached_ns))
    return samples


def main():
    names = [a for a in oqs.get_enabled_sig_mechanisms() if ''.join(c for c in a.lower() if c.isalnum()) in
             ('slhdsapuresha2128s', 'slhdsasha2128s')]
    require(len(names) == 1, 'expected a unique pure SHA2-128s liboqs implementation')
    alg = names[0]
    with tempfile.TemporaryDirectory() as work:
        source, library = Path(work) / 'panel.cpp', Path(work) / 'panel.so'
        source.write_text(NATIVE)
        flags = ['-std=c++17', '-O3', '-fPIC', '-shared', '-Wno-deprecated-declarations']
        subprocess.run(['g++', *flags, str(source), '-lcrypto', '-o', str(library)], check=True)
        run, slot_size = native_api(library)
        panels = fixtures(alg)
        affinity = os.sched_getaffinity(0)
        cpu = min(affinity)
        try:
            os.sched_setaffinity(0, {cpu})
            negatives = controls(alg, run, panels)
            for rows in panels:
                for enabled in (False, True):
                    require(run(b''.join(rows), enabled)[0] == PANEL_SIZE, 'warm-up failed')
            samples = measure(run, panels)
        finally:
            os.sched_setaffinity(0, affinity)
        compiler = subprocess.check_output(['g++', '--version'], text=True).splitlines()[0]
        deps = subprocess.check_output(['ldd', str(library)], text=True)
        libcrypto = next(line.split('=>')[1].strip().split()[0] for line in deps.splitlines() if 'libcrypto.so' in line and '=>' in line)
    summary = []
    for keys in (1, 8):
        rows = [s for s in samples if s['keys'] == keys]
        summary.append(dict(keys=keys, hits_range=[min(s['hits'] for s in rows), max(s['hits'] for s in rows)],
                            median_paired_ns_saved_per_payment=statistics.median(s['paired_ns_saved']/PANEL_SIZE for s in rows),
                            median_paired_cpu_ratio=statistics.median(s['cached_cpu_ns']/s['baseline_cpu_ns'] for s in rows),
                            pairs_with_lower_cpu=sum(s['paired_ns_saved'] > 0 for s in rows)))
    dataset = dict(schema=1, algorithm=alg, rows_per_panel=PANEL_SIZE, rounds=ROUNDS,
                   cpu=cpu, machine=platform.machine(), kernel=platform.release(), compiler=compiler, flags=flags,
                   liboqs_version=oqs.oqs_version(), openssl_crypto_sha256=hashlib.sha256(Path(libcrypto).read_bytes()).hexdigest(),
                   source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                   fixture_sha256=hashlib.sha256(b''.join(r for panel in panels for r in panel)).hexdigest(),
                   cache_slots=512, slot_bytes=slot_size, cache_payload_bytes=512*slot_size,
                   negative_controls=negatives, samples=samples, summary=summary,
                   scope='Distinct synthetic 32-byte messages. Fresh signatures each invocation. Each timed pass starts cold and includes cache allocation and teardown. The nine orderings reuse the same corpus. CPU ratios compare this native verifier with itself on one logical CPU. No Bitcoin Core block or consensus charge is measured.')
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=OUTPUT.parent, delete=False) as f:
        tmp = Path(f.name)
        try:
            json.dump(dataset, f, indent=2, allow_nan=False)
            f.write('\n')
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(tmp.read_text()) == dataset, 'dataset readback failed')
        os.replace(tmp, OUTPUT)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps(dict(status='PASS', dataset=str(OUTPUT.relative_to(ROOT)),
                          sha256=hashlib.sha256(OUTPUT.read_bytes()).hexdigest(), summary=summary)))


if __name__ == '__main__':
    main()
