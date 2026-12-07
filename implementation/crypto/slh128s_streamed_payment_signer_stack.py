"""Measure output buffering in a complete native FIPS 205 SHA2-128s signer.

Only fresh test keys are used. The parent holds tentative output in a private pipe
and accepts it only after the child succeeds and independent verification passes.
"""
import hashlib
import json
import os
import platform
import secrets
import statistics
import subprocess
import tempfile
from pathlib import Path

import oqs


NATIVE = r'''
#include <openssl/sha.h>
#include <openssl/hmac.h>
#include <pthread.h>
#include <sys/mman.h>
#include <unistd.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cerrno>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>

using Byte = unsigned char;
using Node = std::array<Byte, 16>;
using Digest = std::array<Byte, 32>;
using Address = std::array<Byte, 22>;
using Message = std::array<Byte, 34>;
constexpr size_t signature_bytes = 7856;
constexpr size_t stack_bytes = 64 * 1024;

void check(bool condition) {
    if (!condition) std::abort();
}

void put32(Byte* dest, uint32_t value) {
    for (int i = 3; i >= 0; --i) {
        dest[i] = Byte(value);
        value >>= 8;
    }
}

enum Domain : Byte { WotsHash, WotsPk, Tree, ForsTree, ForsRoots, WotsPrf, ForsPrf };

Address address(unsigned layer, uint64_t tree, Domain type, unsigned keypair,
                unsigned height_or_chain = 0, unsigned index_or_step = 0) {
    Address a{};
    a[0] = Byte(layer);
    for (int i = 8; i >= 1; --i) {
        a[i] = Byte(tree);
        tree >>= 8;
    }
    a[9] = type;
    put32(a.data() + 10, keypair);
    put32(a.data() + 14, height_or_chain);
    put32(a.data() + 18, index_or_step);
    return a;
}

Node finish(SHA256_CTX& ctx) {
    Digest full;
    SHA256_Final(full.data(), &ctx);
    Node out;
    std::copy_n(full.begin(), out.size(), out.begin());
    return out;
}

struct Hashes {
    SHA256_CTX prefix;
    explicit Hashes(const Node& public_seed) {
        std::array<Byte, 64> block{};
        std::copy(public_seed.begin(), public_seed.end(), block.begin());
        SHA256_Init(&prefix);
        SHA256_Update(&prefix, block.data(), block.size());
    }
    SHA256_CTX start(const Address& a) const {
        SHA256_CTX ctx = prefix;
        SHA256_Update(&ctx, a.data(), a.size());
        return ctx;
    }
    Node one(const Address& a, const Node& x) const {
        auto ctx = start(a);
        SHA256_Update(&ctx, x.data(), x.size());
        return finish(ctx);
    }
    Node pair(const Address& a, const Node& x, const Node& y) const {
        auto ctx = start(a);
        SHA256_Update(&ctx, x.data(), x.size());
        SHA256_Update(&ctx, y.data(), y.size());
        return finish(ctx);
    }
};

template<size_t Capacity> struct Sink {
    std::array<Byte, Capacity> buffer;
    size_t used = 0, total = 0, flushes = 0;
    void flush() {
        size_t sent = 0;
        while (sent < used) {
            ssize_t n = write(STDOUT_FILENO, buffer.data() + sent, used - sent);
            if (n < 0 && errno == EINTR) continue;
            check(n > 0);
            sent += size_t(n);
        }
        if (used) ++flushes;
        used = 0;
    }
    void emit(const Node& node) {
        static_assert(Capacity % 16 == 0, "whole hash nodes");
        std::copy(node.begin(), node.end(), buffer.begin() + used);
        used += node.size();
        total += node.size();
        if (used == Capacity) flush();
    }
};

// index is the absolute node index at the given height, including FORS offsets.
template<class Leaf, class Branch>
Node subtree(unsigned height, unsigned index, const Leaf& leaf, const Branch& branch) {
    if (!height) return leaf(index);
    Node left = subtree(height - 1, 2 * index, leaf, branch);
    Node right = subtree(height - 1, 2 * index + 1, leaf, branch);
    return branch(height, index, left, right);
}

template<class Output, class Leaf, class Branch>
Node emit_path(Output& output, unsigned levels, unsigned index, Node current,
               const Leaf& leaf, const Branch& branch) {
    for (unsigned h = 0; h < levels; ++h) {
        Node sibling = subtree(h, index ^ 1u, leaf, branch);
        output.emit(sibling);
        current = (index & 1) ? branch(h + 1, index / 2, sibling, current)
                              : branch(h + 1, index / 2, current, sibling);
        index >>= 1;
    }
    return current;
}

struct Key { Node seed, prf, public_seed, root; };
static_assert(sizeof(Key) == 64, "FIPS 205 private key layout");

Node randomizer(const Key& key, const Node& opt_rand, const Message& msg) {
    std::array<Byte, 50> input;
    std::copy(opt_rand.begin(), opt_rand.end(), input.begin());
    std::copy(msg.begin(), msg.end(), input.begin() + 16);
    Digest full;
    unsigned len = 0;
    check(HMAC(EVP_sha256(), key.prf.data(), 16, input.data(), input.size(),
               full.data(), &len) != nullptr && len == full.size());
    Node r;
    std::copy_n(full.begin(), r.size(), r.begin());
    return r;
}

Digest message_hash(const Key& key, const Node& r, const Message& msg) {
    SHA256_CTX ctx;
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, r.data(), 16);
    SHA256_Update(&ctx, key.public_seed.data(), 16);
    SHA256_Update(&ctx, key.root.data(), 16);
    SHA256_Update(&ctx, msg.data(), msg.size());
    Digest inner, out;
    SHA256_Final(inner.data(), &ctx);
    // SHA2-128s consumes 30 bytes, all from MGF1 counter zero.
    const Byte counter[4]{};
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, r.data(), 16);
    SHA256_Update(&ctx, key.public_seed.data(), 16);
    SHA256_Update(&ctx, inner.data(), inner.size());
    SHA256_Update(&ctx, counter, sizeof(counter));
    SHA256_Final(out.data(), &ctx);
    return out;
}

using Digits = std::array<Byte, 35>;
Digits wots_digits(const Node& root) {
    Digits digits{};
    unsigned checksum = 0;
    for (size_t i = 0; i < root.size(); ++i) {
        digits[2*i] = root[i] >> 4;
        digits[2*i+1] = root[i] & 15;
        checksum += 30 - digits[2*i] - digits[2*i+1];
    }
    digits[32] = checksum >> 8;
    digits[33] = (checksum >> 4) & 15;
    digits[34] = checksum & 15;
    return digits;
}

template<class Output>
Node wots_leaf(const Key& key, const Hashes& hashes, unsigned layer, uint64_t tree,
               unsigned leaf, const Digits& digits, Output* output) {
    auto pk = hashes.start(address(layer, tree, WotsPk, leaf));
    for (unsigned i = 0; i < digits.size(); ++i) {
        Node x = hashes.one(address(layer, tree, WotsPrf, leaf, i), key.seed);
        Address chain = address(layer, tree, WotsHash, leaf, i);
        for (unsigned step = 0; step <= 15; ++step) {
            if (output && step == digits[i]) output->emit(x);
            if (step < 15) {
                chain[21] = Byte(step);
                x = hashes.one(chain, x);
            }
        }
        SHA256_Update(&pk, x.data(), x.size());
    }
    return finish(pk);
}

struct Job {
    Key key;
    Node opt_rand;
    Message msg{}; // pure signature, empty context: 00 00 || payment digest
    bool streamed, ok;
    Byte* stack;
    size_t stack_touched, flushes;
    int64_t ns;
};

template<size_t Capacity> __attribute__((noinline)) bool sign_payment(Job& job) {
    Sink<Capacity> output;
    const auto& key = job.key;
    Hashes hashes(key.public_seed);
    Node r = randomizer(key, job.opt_rand, job.msg);
    Digest digest = message_hash(key, r, job.msg);
    output.emit(r);
    uint64_t tree = 0;
    for (unsigned i = 21; i < 28; ++i) tree = (tree << 8) | digest[i];
    tree &= (uint64_t(1) << 54) - 1;
    unsigned leaf = ((unsigned(digest[28]) << 8) | digest[29]) & 511u;
    auto roots = hashes.start(address(0, tree, ForsRoots, leaf));
    auto secret = [&](unsigned index) {
        return hashes.one(address(0, tree, ForsPrf, leaf, 0, index), key.seed);
    };
    auto fors_leaf = [&](unsigned index) {
        return hashes.one(address(0, tree, ForsTree, leaf, 0, index), secret(index));
    };
    auto fors_branch = [&](unsigned h, unsigned index, const Node& x, const Node& y) {
        return hashes.pair(address(0, tree, ForsTree, leaf, h, index), x, y);
    };
    for (unsigned t = 0; t < 14; ++t) {
        unsigned local = 0;
        for (unsigned j = 0; j < 12; ++j) {
            unsigned bit = 12*t + j;
            local = 2*local + ((digest[bit / 8] >> (7 - bit % 8)) & 1);
        }
        unsigned index = (t << 12) + local;
        Node sk = secret(index);
        output.emit(sk);
        Node value = hashes.one(address(0, tree, ForsTree, leaf, 0, index), sk);
        Node root = emit_path(output, 12, index, value, fors_leaf, fors_branch);
        SHA256_Update(&roots, root.data(), root.size());
    }
    Node root = finish(roots);
    for (unsigned layer = 0; layer < 7; ++layer) {
        Digits digits = wots_digits(root);
        auto other_leaf = [&](unsigned index) {
            return wots_leaf<Sink<Capacity>>(key, hashes, layer, tree, index, digits, nullptr);
        };
        auto branch = [&](unsigned h, unsigned index, const Node& x, const Node& y) {
            return hashes.pair(address(layer, tree, Tree, 0, h, index), x, y);
        };
        Node own = wots_leaf(key, hashes, layer, tree, leaf, digits, &output);
        root = emit_path(output, 9, leaf, own, other_leaf, branch);
        leaf = unsigned(tree & 511);
        tree >>= 9;
    }
    output.flush();
    job.flushes = output.flushes;
    return root == key.root && output.total == signature_bytes;
}

int64_t thread_ns() {
    timespec t;
    check(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0);
    return int64_t(t.tv_sec) * 1000000000 + t.tv_nsec;
}

void* worker(void* ptr) {
    auto& job = *static_cast<Job*>(ptr);
    auto start = thread_ns();
    job.ok = job.streamed ? sign_payment<256>(job) : sign_payment<signature_bytes>(job);
    job.ns = thread_ns() - start;
    // Inspect before pthread teardown. Includes thread entry and native callees.
    size_t first = 0;
    while (first < stack_bytes && job.stack[first] == 0xA5) ++first;
    job.stack_touched = stack_bytes - first;
    return nullptr;
}

int main(int argc, char** argv) {
    check(argc == 2);
    Job job{};
    job.streamed = std::strcmp(argv[1], "stream") == 0;
    check(job.streamed || std::strcmp(argv[1], "full") == 0);
    check(std::fread(&job.key, 1, sizeof(Key), stdin) == sizeof(Key));
    check(std::fread(job.opt_rand.data(), 1, 16, stdin) == 16);
    check(std::fread(job.msg.data() + 2, 1, 32, stdin) == 32);
    // Warm OpenSSL's process-level algorithm selection equally in both modes.
    (void)randomizer(job.key, job.opt_rand, job.msg);
    long page = sysconf(_SC_PAGESIZE);
    check(page > 0 && stack_bytes % size_t(page) == 0);
    size_t length = stack_bytes + 2 * size_t(page);
    void* mapping = mmap(nullptr, length, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    check(mapping != MAP_FAILED);
    job.stack = static_cast<Byte*>(mapping) + page;
    check(mprotect(job.stack, stack_bytes, PROT_READ | PROT_WRITE) == 0);
    std::memset(job.stack, 0xA5, stack_bytes);
    pthread_attr_t attr;
    pthread_t thread;
    check(pthread_attr_init(&attr) == 0);
    check(pthread_attr_setstack(&attr, job.stack, stack_bytes) == 0);
    check(pthread_create(&thread, &attr, worker, &job) == 0);
    check(pthread_join(thread, nullptr) == 0);
    check(pthread_attr_destroy(&attr) == 0);
    check(munmap(mapping, length) == 0);
    check(job.ok);
    std::fprintf(stderr, "%zu %lld %zu\n", job.stack_touched,
                 static_cast<long long>(job.ns), job.flushes);
    return 0;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def run_mode(binary, mode, request):
    proc = subprocess.run([str(binary), mode], input=request, capture_output=True, timeout=90)
    require(proc.returncode == 0, f'{mode} child exited {proc.returncode}: {proc.stderr[-500:]!r}')
    stack, cpu_ns, flushes = map(int, proc.stderr.split())
    require(0 < stack <= 65536 and cpu_ns > 0, 'invalid thread measurements')
    require(len(proc.stdout) == 7856, 'wrong signature length')
    require(flushes == (31 if mode == 'stream' else 1), 'wrong output flush count')
    return proc.stdout, {'stack_touched_B': stack, 'thread_ns': cpu_ns, 'flushes': flushes}


def benchmark(binary, algorithm):
    rows = []
    for key_id in range(2):
        with oqs.Signature(algorithm) as stock:
            pk = stock.generate_keypair()
            sk = stock.export_secret_key()
            require(len(sk) == 64 and len(pk) == 32 and sk[32:] == pk, 'unexpected key layout')
            for sample in range(2):
                payment = secrets.token_bytes(32)
                request = sk + secrets.token_bytes(16) + payment
                order = ('stream', 'full') if (key_id + sample) % 2 else ('full', 'stream')
                signatures, timings = {}, {}
                for mode in order:
                    signatures[mode], timings[mode] = run_mode(binary, mode, request)
                require(signatures['stream'] == signatures['full'], 'output modes disagree')
                sig = signatures['stream']
                require(stock.verify(payment, sig, pk), 'stock verifier rejected payment')
                changed = bytes([payment[0] ^ 1]) + payment[1:]
                require(not stock.verify(changed, sig, pk), 'changed payment accepted')
                altered = sig[:-1] + bytes([sig[-1] ^ 1])
                require(not stock.verify(payment, altered, pk), 'changed authentication path accepted')
                rows.append({'key': key_id, 'sample': sample, 'order': order, 'modes': timings,
                             'stack_saved_B': timings['full']['stack_touched_B'] - timings['stream']['stack_touched_B'],
                             'signature_sha256': hashlib.sha256(sig).hexdigest()})
    return rows


def main():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    names = {'slhdsapuresha2128s', 'slhdsasha2128s'}
    algorithm = next(a for a in oqs.get_enabled_sig_mechanisms()
                     if ''.join(c.lower() for c in a if c.isalnum()) in names)
    with tempfile.TemporaryDirectory(prefix='slh-payment-stack-') as tmp:
        src = Path(tmp) / 'signer.cpp'
        binary = Path(tmp) / 'signer'
        src.write_text(NATIVE, encoding='utf-8')
        subprocess.run(['c++', '-std=c++17', '-O2', '-Wno-deprecated-declarations', '-pthread',
                        str(src), '-lcrypto', '-o', str(binary)], check=True)
        rows = benchmark(binary, algorithm)
    summary = {}
    for mode in ('full', 'stream'):
        panel = [r['modes'][mode] for r in rows]
        summary[mode] = {'max_observed_stack_touched_B': max(p['stack_touched_B'] for p in panel),
                         'median_thread_ms': statistics.median(p['thread_ns'] for p in panel) / 1e6}
    print(json.dumps({'status': 'passed', 'algorithm': algorithm, 'liboqs': oqs.oqs_version(),
                      'host_arch': platform.machine(), 'cpu': core, 'guarded_stack_B': 65536,
                      'payments': len(rows), 'rows': rows, 'summary': summary,
                      'median_paired_stack_saved_B': statistics.median(r['stack_saved_B'] for r in rows),
                      'scope': 'Native Linux signing thread on synthetic payment digests. Stack painting measures observed stack touches, including pthread and OpenSSL calls. Heap, receiving process memory, device I/O, and physical-wallet timing are outside the measurement.'}, sort_keys=True))


if __name__ == '__main__':
    main()
