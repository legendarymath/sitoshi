"""Measure transaction-local BIP341 midstate reuse on one Linux CPU.

Both native paths start with the TapSighash tag already hashed. Inputs are
serialized before timing, as are the transaction component hashes. This times
message hashing only. Fixtures cover every legal hash type, both spend paths,
and annex presence. No signature, script or block validation is timed.
"""
import hashlib
import json
import os
import platform
import shutil
import statistics
import subprocess
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DEST = ROOT / 'benchmarks/pq_mixed_tapsighash_midstate_cpu.json'
TYPES = (0, 1, 2, 3, 129, 130, 131)
CLASSES = [(h, script, annex) for h in TYPES for script in (0, 1) for annex in (0, 1)]
PAIRS = 12
REPEATS = 64
TX_COUNT = 4


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    tag_hash = sha(tag)
    return sha(tag_hash + tag_hash + data)


def u32(n):
    return n.to_bytes(4, 'little')


def u64(n):
    return n.to_bytes(8, 'little')


def short_string(data):
    if len(data) >= 253:
        raise ValueError('fixture requires a one-byte CompactSize')
    return bytes([len(data)]) + data


def fixture(tx_id, classes):
    def field(label, i):
        return sha(label + u32(tx_id) + u32(i))

    n = len(classes)
    prevouts = [field(b'prev', i) + u32(i) for i in range(n)]
    amounts = [u64(100000 + i + tx_id) for i in range(n)]
    scripts = [short_string(b'\x51\x20' + field(b'input-script', i)) for i in range(n)]
    sequences = [u32(0xfffffffd - i) for i in range(n)]
    outputs = [u64(90000 + i) + short_string(b'\x51\x20' + field(b'output-script', i)) for i in range(n)]
    common = b''.join(sha(b''.join(items)) for items in (prevouts, amounts, scripts, sequences))
    all_outputs = sha(b''.join(outputs))
    leaf = tagged(b'TapLeaf', b'\xc0' + short_string(b'\x51'))
    prefixes = {}
    rows = []
    for i, (ht, script, annex) in enumerate(classes):
        msg = bytes([0, ht]) + u32(2) + u32(tx_id)
        if not ht & 128:
            msg += common
        if ht & 3 in (0, 1):
            msg += all_outputs
        msg += bytes([2 * script + annex])
        if ht & 128:
            msg += prevouts[i] + amounts[i] + scripts[i] + sequences[i]
        else:
            msg += u32(i)
        if annex:
            msg += sha(short_string(b'\x50' + field(b'annex', i)))
        if ht & 3 == 3:
            msg += sha(outputs[i])
        if script:
            msg += leaf + b'\x00' + u32(0xffffffff)
        if ht < 128:
            if len(msg) < 128 or prefixes.setdefault(ht, msg[:128]) != msg[:128]:
                raise ValueError('nonconstant transaction prefix')
        rows.append((ht, msg, tagged(b'TapSighash', msg)))
    return rows


NATIVE = r'''
#include <openssl/crypto.h>
#include <openssl/sha.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Bytes = std::vector<unsigned char>;
using Digest = std::array<unsigned char, SHA256_DIGEST_LENGTH>;
struct Input { unsigned type; Bytes message; Digest expected; Digest result; };
using Transaction = std::vector<Input>;
using Corpus = std::vector<Transaction>;

int nibble(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    throw std::runtime_error("bad hex");
}
Bytes decode(const std::string& s) {
    if (s.size() % 2) throw std::runtime_error("odd hex");
    Bytes bytes;
    for (size_t i = 0; i < s.size(); i += 2)
        bytes.push_back((nibble(s[i]) << 4) | nibble(s[i+1]));
    return bytes;
}
SHA256_CTX tag_state() {
    const std::string name = "TapSighash";
    Digest tag;
    SHA256(reinterpret_cast<const unsigned char*>(name.data()), name.size(), tag.data());
    SHA256_CTX ctx;
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, tag.data(), tag.size());
    SHA256_Update(&ctx, tag.data(), tag.size());
    return ctx;
}

template<bool Cached>
unsigned run(Corpus& corpus, const SHA256_CTX& tag) {
    unsigned hits = 0;
    for (auto& tx : corpus) {
        std::array<SHA256_CTX, 4> saved;
        std::array<bool, 4> ready{};
        for (auto& input : tx) {
            SHA256_CTX ctx;
            size_t offset = 0;
            if (Cached && input.type < 4) {
                const unsigned slot = input.type;
                if (!ready[slot]) {
                    saved[slot] = tag;
                    SHA256_Update(&saved[slot], input.message.data(), 128);
                    ready[slot] = true;
                } else {
                    ++hits;
                }
                ctx = saved[slot];
                offset = 128;
            } else {
                ctx = tag;
            }
            SHA256_Update(&ctx, input.message.data() + offset, input.message.size() - offset);
            SHA256_Final(input.result.data(), &ctx);
        }
    }
    return hits;
}
void check(const Corpus& corpus) {
    for (const auto& tx : corpus)
        for (const auto& input : tx)
            if (input.result != input.expected) throw std::runtime_error("digest mismatch");
}
uint64_t cpu_ns() {
    timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) throw std::runtime_error("thread CPU clock");
    return uint64_t(t.tv_sec) * 1000000000 + t.tv_nsec;
}
int main() {
    unsigned tx_count, pairs, repeats;
    if (!(std::cin >> tx_count >> pairs >> repeats)) return 2;
    Corpus corpus(tx_count);
    for (auto& tx : corpus) {
        unsigned n;
        if (!(std::cin >> n)) return 2;
        for (unsigned i = 0; i < n; ++i) {
            unsigned ht;
            std::string msg, expected;
            if (!(std::cin >> ht >> msg >> expected)) return 2;
            Input input{ht, decode(msg), {}, {}};
            Bytes digest = decode(expected);
            if (digest.size() != 32 || input.message.size() < 2 || input.message[0] != 0 ||
                input.message[1] != ht || (ht < 4 && input.message.size() < 128)) return 3;
            std::copy(digest.begin(), digest.end(), input.expected.begin());
            tx.push_back(input);
        }
    }
    const auto tag = tag_state();
    run<false>(corpus, tag);
    check(corpus);
    const unsigned expected_hits = run<true>(corpus, tag);
    check(corpus);
    std::cout << OpenSSL_version(OPENSSL_VERSION) << '\n' << expected_hits << '\n';
    for (unsigned p = 0; p < pairs; ++p) {
        for (unsigned k = 0; k < 2; ++k) {
            const bool cached = (p + k) % 2;
            unsigned total_hits = 0;
            const auto start = cpu_ns();
            if (cached) {
                for (unsigned r = 0; r < repeats; ++r) total_hits += run<true>(corpus, tag);
            } else {
                for (unsigned r = 0; r < repeats; ++r) run<false>(corpus, tag);
            }
            const auto elapsed = cpu_ns() - start;
            check(corpus);
            if (!elapsed || total_hits != (cached ? expected_hits * repeats : 0)) return 4;
            std::cout << p << ' ' << cached << ' ' << elapsed << '\n';
        }
    }
}
'''


def measure(exe, classes):
    corpus = []
    for tx_id in range(TX_COUNT):
        # Rotate the first class as well as changing all transaction fields.
        shift = tx_id % len(classes)
        corpus.append(fixture(tx_id + 1, classes[shift:] + classes[:shift]))
    body = [f'{TX_COUNT} {PAIRS} {REPEATS}']
    for rows in corpus:
        body.append(str(len(rows)))
        body.extend(f'{ht} {msg.hex()} {digest.hex()}' for ht, msg, digest in rows)
    wire = '\n'.join(body) + '\n'
    lines = subprocess.check_output([str(exe)], input=wire, text=True).splitlines()
    eligible = [h for h, _, _ in classes if h < 128]
    hits = len(eligible) - len(set(eligible))
    if len(lines) != 2 + 2 * PAIRS or int(lines[1]) != hits * TX_COUNT:
        raise RuntimeError('native timing or cache-hit count disagrees with fixture')
    samples = []
    ratios = []
    for p in range(PAIRS):
        times = {}
        order = []
        for k in range(2):
            pair, mode, ns = map(int, lines[2 + 2*p + k].split())
            if pair != p or mode != (p+k) % 2 or ns <= 0:
                raise RuntimeError('incomplete timing pair')
            name = ('full', 'four_states')[mode]
            order.append(name)
            times[name] = ns
        ratios.append(times['four_states'] / times['full'])
        samples.append({'pair': p, 'order': order, 'thread_cpu_ns': times})
    txs = TX_COUNT * REPEATS
    return {'openssl': lines[0], 'inputs_per_tx': len(classes),
            'fixture_stream_sha256': sha(wire.encode()).hex(),
            'hashlib_digests_checked': TX_COUNT * len(classes),
            'prefix_hits_per_tx': hits, 'compression_calls_saved_per_tx': 2 * hits,
            'transactions_per_sample': txs, 'samples': samples,
            'median_cpu_ns_per_tx': {name: statistics.median(s['thread_cpu_ns'][name] for s in samples) / txs
                                     for name in ('full', 'four_states')},
            'median_paired_cpu_ratio': statistics.median(ratios),
            'pairs_faster_with_four_states': sum(x < 1 for x in ratios)}


def main():
    compiler = shutil.which('g++')
    if not compiler:
        raise RuntimeError('g++ required')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    panels = {'single_default': [(0, 1, 0)], 'default_28': [(0, 1, 0)] * 28,
              'anyonecanpay_12': [c for c in CLASSES if c[0] & 128],
              'mixed_28': CLASSES, 'mixed_112': CLASSES * 4}
    with tempfile.TemporaryDirectory() as tmp:
        src, exe = Path(tmp) / 'measure.cpp', Path(tmp) / 'measure'
        src.write_text(NATIVE)
        flags = ['-std=c++17', '-O3', '-Wno-deprecated-declarations']
        subprocess.run([compiler, *flags, str(src), '-lcrypto', '-o', str(exe)], check=True)
        rows = {name: measure(exe, classes) for name, classes in panels.items()}
    expected = {'single_default': 0, 'default_28': 54, 'anyonecanpay_12': 0,
                'mixed_28': 24, 'mixed_112': 120}
    if {k: v['compression_calls_saved_per_tx'] for k, v in rows.items()} != expected:
        raise RuntimeError('compression accounting failed')
    data = {'status': 'PASS', 'scope': 'Pre-serialized synthetic BIP341/342 messages, warm memory, one pinned host thread. Both paths reuse the tag state. Excludes transaction component hashing and signature verification.',
            'cpu': cpu, 'machine': platform.machine(), 'kernel': platform.release(),
            'compiler': subprocess.check_output([compiler, '--version'], text=True).splitlines()[0],
            'compiler_flags': flags, 'script_sha256': sha(Path(__file__).read_bytes()).hex(),
            'transactions_per_fixture': TX_COUNT, 'paired_rounds': PAIRS, 'repetitions': REPEATS,
            'panels': rows}
    with tempfile.NamedTemporaryFile(mode='w', dir=DEST.parent, delete=False) as f:
        pending = Path(f.name)
        json.dump(data, f, indent=2, allow_nan=False)
        f.write('\n')
    try:
        if json.loads(pending.read_text()) != data:
            raise RuntimeError('dataset round-trip failed')
        os.replace(pending, DEST)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DEST.relative_to(ROOT)),
                      'sha256': sha(DEST.read_bytes()).hex(),
                      'median_paired_cpu_ratios': {k: v['median_paired_cpu_ratio'] for k, v in rows.items()}}))


if __name__ == '__main__':
    main()
