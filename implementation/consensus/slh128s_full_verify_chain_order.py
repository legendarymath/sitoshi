"""Measure chain ordering inside complete FIPS 205 SHA2-128s verification.

Run from any directory. On repeat runs reuse the public fixtures in the receipt.
Requires Linux x86 with AVX2, g++, OpenSSL development headers and liboqs-python.
"""
import base64
import ctypes
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/slh128s_full_verify_chain_order.json'
NKEYS = 16
NATIVE = r'''
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <openssl/sha.h>

using B = unsigned char;
using Node = std::array<B, 16>;
using Address = std::array<B, 22>;
typedef uint32_t V __attribute__((vector_size(32)));

static uint32_t read32(const B* p) {
    return (uint32_t(p[0]) << 24) | (uint32_t(p[1]) << 16) | (uint32_t(p[2]) << 8) | p[3];
}
static void put32(B* p, uint32_t x) {
    for (int i = 3; i >= 0; --i) { p[i] = B(x); x >>= 8; }
}
static Address address(unsigned layer, uint64_t tree, unsigned type, unsigned keypair) {
    Address a{};
    a[0] = B(layer);
    for (int i = 8; i >= 1; --i) { a[i] = B(tree); tree >>= 8; }
    a[9] = B(type);
    put32(a.data() + 10, keypair);
    return a;
}
static Node addressed(const SHA256_CTX& prefix, const Address& a, const B* data, size_t len) {
    SHA256_CTX c = prefix;
    B h[32];
    SHA256_Update(&c, a.data(), a.size());
    SHA256_Update(&c, data, len);
    SHA256_Final(h, &c);
    Node n;
    std::memcpy(n.data(), h, 16);
    return n;
}
static V rot(V x, unsigned n) { return (x >> n) | (x << (32-n)); }
static const uint32_t K[64] = {
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
};
// Each row is the single final padded block after SHA256(PK.seed || zero padding)'s midstate.
static void eight_f(const SHA256_CTX& prefix, const B blocks[8][64], Node out[8]) {
    V w[64], initial[8];
    for (int j = 0; j < 16; ++j)
        for (int i = 0; i < 8; ++i) w[j][i] = read32(blocks[i] + 4*j);
    for (int j = 16; j < 64; ++j) {
        V x = w[j-15], y = w[j-2];
        w[j] = w[j-16] + (rot(x,7)^rot(x,18)^(x>>3)) + w[j-7] + (rot(y,17)^rot(y,19)^(y>>10));
    }
    for (int j = 0; j < 8; ++j)
        for (int i = 0; i < 8; ++i) initial[j][i] = prefix.h[j];
    V a=initial[0], b=initial[1], c=initial[2], d=initial[3];
    V e=initial[4], f=initial[5], g=initial[6], h=initial[7];
    for (int j = 0; j < 64; ++j) {
        V t1 = h + (rot(e,6)^rot(e,11)^rot(e,25)) + ((e&f)^(~e&g)) + K[j] + w[j];
        V t2 = (rot(a,2)^rot(a,13)^rot(a,22)) + ((a&b)^(a&c)^(b&c));
        h=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
    }
    V result[4] = {a+initial[0], b+initial[1], c+initial[2], d+initial[3]};
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 4; ++j) put32(out[i].data()+4*j, result[j][i]);
}
static Node wots(const SHA256_CTX& prefix, unsigned layer, uint64_t tree, unsigned leaf,
                 const Node& msg, const B* sig, bool sorted, uint32_t& calls) {
    unsigned digit[35], order[35], checksum = 0;
    for (int j = 0; j < 32; ++j) {
        digit[j] = (msg[j/2] >> (j%2 ? 0 : 4)) & 15;
        checksum += 15-digit[j];
    }
    digit[32] = checksum >> 8; digit[33] = (checksum >> 4) & 15; digit[34] = checksum & 15;
    for (unsigned j = 0; j < 35; ++j) order[j] = j;
    if (sorted) std::sort(order, order+35, [&](unsigned x, unsigned y) {
        return digit[x] == digit[y] ? x < y : digit[x] < digit[y];
    });
    B endpoints[35*16];
    for (int first = 0; first < 35; first += 8) {
        const int count = std::min(8, 35-first);
        B block[8][64] = {};
        unsigned rounds = 0;
        for (int i = 0; i < count; ++i) {
            unsigned j = order[first+i];
            Address a = address(layer, tree, 0, leaf);
            put32(a.data()+14, j);
            std::memcpy(block[i], a.data(), 22);
            std::memcpy(block[i]+22, sig+16*j, 16);
            block[i][38] = 0x80;
            put32(block[i]+60, (64+38)*8);
            rounds = std::max(rounds, 15-digit[j]);
        }
        calls += rounds;
        for (unsigned step = 0; step < rounds; ++step) {
            for (int i = 0; i < count; ++i) block[i][21] = B(digit[order[first+i]]+step);
            Node out[8];
            eight_f(prefix, block, out);
            for (int i = 0; i < count; ++i)
                if (step < 15-digit[order[first+i]]) std::memcpy(block[i]+22, out[i].data(), 16);
        }
        for (int i = 0; i < count; ++i) std::memcpy(endpoints+16*order[first+i], block[i]+22, 16);
    }
    return addressed(prefix, address(layer,tree,1,leaf), endpoints, sizeof(endpoints));
}
static Node climb(const SHA256_CTX& prefix, Address a, Node node, unsigned index,
                  const B* path, unsigned height) {
    for (unsigned h = 1; h <= height; ++h, path += 16) {
        B pair[32];
        unsigned offset = (index & 1)*16;
        std::memcpy(pair+offset, node.data(), 16);
        std::memcpy(pair+16-offset, path, 16);
        index >>= 1;
        put32(a.data()+14, h); put32(a.data()+18, index);
        node = addressed(prefix, a, pair, 32);
    }
    return node;
}
extern "C" int check(const B* pk, size_t pk_len, const B* sig, size_t sig_len,
                     const B* msg, size_t msg_len, int sorted, uint32_t* calls) {
    *calls = 0;
    if (pk_len != 32 || sig_len != 7856) return 0;
    SHA256_CTX c, prefix;
    B seedblock[64] = {}, inner[32], digest[32], domain[2] = {}, counter[4] = {};
    std::memcpy(seedblock, pk, 16);
    SHA256_Init(&prefix); SHA256_Update(&prefix, seedblock, 64);
    SHA256_Init(&c); SHA256_Update(&c, sig, 16); SHA256_Update(&c, pk, 32);
    SHA256_Update(&c, domain, 2); SHA256_Update(&c, msg, msg_len); SHA256_Final(inner, &c);
    SHA256_Init(&c); SHA256_Update(&c, sig, 16); SHA256_Update(&c, pk, 16);
    SHA256_Update(&c, inner, 32); SHA256_Update(&c, counter, 4); SHA256_Final(digest, &c);
    uint64_t tree = digest[21] & 63;
    for (int j = 22; j < 28; ++j) tree = (tree << 8) | digest[j];
    unsigned leaf = ((unsigned(digest[28]) << 8) | digest[29]) & 511;
    B roots[14*16];
    const B* p = sig+16;
    for (unsigned j = 0; j < 14; ++j) {
        unsigned pos = 3*(j/2);
        unsigned local = j%2 ? ((digest[pos+1]&15)*256 + digest[pos+2]) : (digest[pos]*16 + (digest[pos+1]>>4));
        unsigned idx = j*4096 + local;
        Address a = address(0,tree,3,leaf);
        put32(a.data()+18, idx);
        Node n = addressed(prefix, a, p, 16);
        n = climb(prefix, a, n, idx, p+16, 12);
        std::memcpy(roots+16*j, n.data(), 16);
        p += 13*16;
    }
    Node node = addressed(prefix, address(0,tree,4,leaf), roots, sizeof(roots));
    for (unsigned layer = 0; layer < 7; ++layer) {
        node = wots(prefix, layer, tree, leaf, node, p, sorted != 0, *calls);
        p += 35*16;
        node = climb(prefix, address(layer,tree,2,0), node, leaf, p, 9);
        p += 9*16;
        leaf = unsigned(tree & 511); tree >>= 9;
    }
    return p == sig+sig_len && std::memcmp(node.data(), pk+16, 16) == 0;
}
'''


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def load_oqs():
    # Some builds write a startup notice to stdout. Keep stdout machine-readable.
    sys.stdout.flush()
    saved = os.dup(1)
    try:
        os.dup2(2, 1)
        import oqs
        sys.stdout.flush()
    finally:
        os.dup2(saved, 1)
        os.close(saved)
    return oqs


def normal(name):
    return ''.join(c for c in name.lower() if c.isalnum())


def fixtures(oqs, alg):
    if DATA.exists():
        previous = json.loads(DATA.read_text())
        require(previous['algorithm'] == alg, 'stored mechanism differs')
        rows = [tuple(base64.b64decode(row[k], validate=True) for k in ('pk', 'msg', 'sig'))
                for row in previous['fixtures']]
    else:
        rows = []
        for i in range(NKEYS):
            msg = hashlib.sha256(b'Sitoshi/full-SLH-verifier/payment/' + i.to_bytes(4, 'big')).digest()
            with oqs.Signature(alg) as signer:
                pk = signer.generate_keypair()
                rows.append((pk, msg, signer.sign(msg)))
    require(len(rows) == NKEYS and len({p for p, _, _ in rows}) == NKEYS, 'distinct key count')
    require(len({m for _, m, _ in rows}) == NKEYS, 'distinct message count')
    require(all((len(p), len(m), len(s)) == (32, 32, 7856) for p, m, s in rows), 'fixture lengths')
    return rows


def native_verifier(tmp):
    compiler = shutil.which('g++')
    require(compiler, 'g++ required')
    src, so = tmp/'check.cpp', tmp/'check.so'
    src.write_text(NATIVE)
    flags = ['-std=c++11', '-O3', '-mavx2', '-fPIC', '-shared', '-Wno-deprecated-declarations']
    subprocess.run([compiler, *flags, str(src), '-o', str(so), '-lcrypto'], check=True)
    lib = ctypes.CDLL(str(so))
    ptr, size = ctypes.c_char_p, ctypes.c_size_t
    lib.check.argtypes = [ptr, size, ptr, size, ptr, size, ctypes.c_int, ctypes.POINTER(ctypes.c_uint32)]
    lib.check.restype = ctypes.c_int
    calls = ctypes.c_uint32()
    call_ptr = ctypes.pointer(calls)

    def verify(pk, msg, sig, sorted_order):
        ok = lib.check(pk, len(pk), sig, len(sig), msg, len(msg), sorted_order, call_ptr)
        return bool(ok), calls.value

    version = subprocess.check_output([compiler, '--version'], text=True).splitlines()[0]
    return verify, version, flags


def flip(data, pos):
    return data[:pos] + bytes([data[pos] ^ 1]) + data[pos+1:]


def run(oqs, alg, rows, tmp):
    verify, compiler, flags = native_verifier(tmp)
    counts = {'ordinary': [], 'sorted': []}
    controls = {}
    timings = []
    with oqs.Signature(alg) as reference:
        for pk, msg, sig in rows:
            require(reference.verify(msg, sig, pk), 'liboqs rejected fixture')
            for mode, name in enumerate(counts):
                ok, calls = verify(pk, msg, sig, mode)
                require(ok, name+' root mismatch')
                counts[name].append(calls)
            require(counts['sorted'][-1] <= counts['ordinary'][-1], 'chain grouping regression')
            cases = {'randomizer': (pk, msg, flip(sig, 0)), 'fors_secret': (pk, msg, flip(sig, 16)),
                     'fors_path': (pk, msg, flip(sig, 32)), 'wots': (pk, msg, flip(sig, 2928)),
                     'top_path': (pk, msg, flip(sig, 7855)), 'message': (pk, flip(msg, 0), sig),
                     'public_seed': (flip(pk, 0), msg, sig), 'public_root': (flip(pk, 31), msg, sig)}
            for label, (p, m, s) in cases.items():
                require(not reference.verify(m, s, p), 'reference control '+label)
                require(all(not verify(p, m, s, mode)[0] for mode in (0, 1)), 'native control '+label)
                controls[label] = controls.get(label, 0)+1
            for p, s in ((pk[:-1], sig), (pk+b'x', sig), (pk, sig[:-1]), (pk, sig+b'x')):
                require(all(verify(p, msg, s, mode) == (False, 0) for mode in (0, 1)), 'native length gate')

        def batch(name):
            if name == 'liboqs':
                return sum(reference.verify(m, s, p) for p, m, s in rows)
            mode = int(name == 'sorted')
            return sum(verify(p, m, s, mode)[0] for p, m, s in rows)

        names = ('ordinary', 'sorted', 'liboqs')
        for name in names:
            require(batch(name) == NKEYS, 'warmup '+name)
        orders = list(itertools.permutations(names))
        for order in orders + orders[::-1]:
            samples = {}
            for name in order:
                start = time.thread_time_ns()
                accepted = batch(name)
                elapsed = time.thread_time_ns()-start
                require(accepted == NKEYS and elapsed > 0, 'timed batch '+name)
                samples[name] = elapsed
            timings.append({'order': order, 'batch_thread_cpu_ns': samples})
    raw = [t['batch_thread_cpu_ns'] for t in timings]
    return {'compiler': compiler, 'flags': flags, 'eight_lane_wots_calls_per_fixture': counts,
            'controls_rejected_by_all_three': controls, 'timing_passes': timings,
            'median_us_per_signature': {k: statistics.median(r[k] for r in raw)/(1000*NKEYS) for k in names},
            'median_paired_ordinary_over_sorted': statistics.median(r['ordinary']/r['sorted'] for r in raw)}


def main():
    cpuinfo = Path('/proc/cpuinfo').read_text()
    flags_line = next((x for x in cpuinfo.splitlines() if x.startswith('flags') and ':' in x), '')
    require('avx2' in flags_line.split(), 'AVX2 required')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    oqs = load_oqs()
    algorithms = [a for a in oqs.get_enabled_sig_mechanisms()
                  if normal(a) in ('slhdsapuresha2128s', 'slhdsasha2128s')]
    require(algorithms, 'pure FIPS 205 SHA2-128s mechanism required')
    alg = algorithms[0]
    rows = fixtures(oqs, alg)
    with tempfile.TemporaryDirectory() as tmp:
        result = run(oqs, alg, rows, Path(tmp))
    document = dict(result, status='PASS', algorithm=alg, affinity_cpu=cpu, platform=platform.platform(),
                    cpu_model=next((s.split(':', 1)[1].strip() for s in cpuinfo.splitlines() if s.startswith('model name')), 'unknown'),
                    liboqs_version=oqs.oqs_version(), python_version=platform.python_version(),
                    source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                    scope='Valid distinct-key signatures on synthetic 32-byte payment digests, pure mode, empty context. Complete signature checks include Python wrapper calls. Ordinary and sorted share a native backend. The liboqs timing includes its own Python wrapper. Bitcoin script execution, transaction hashing, and IBD are outside the timed region.',
                    fixtures=[{k: base64.b64encode(v).decode('ascii') for k, v in zip(('pk', 'msg', 'sig'), row)} for row in rows])
    payload = (json.dumps(document, sort_keys=True, indent=2)+'\n').encode()
    DATA.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATA.parent, delete=False) as out:
        out.write(payload)
        name = out.name
    try:
        os.replace(name, DATA)
    finally:
        if os.path.exists(name):
            os.unlink(name)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATA.relative_to(ROOT)), 'sha256': hashlib.sha256(payload).hexdigest(),
                      'verified_distinct_keys': len(rows), 'median_us_per_signature': result['median_us_per_signature'],
                      'median_paired_ordinary_over_sorted': result['median_paired_ordinary_over_sorted'],
                      'eight_lane_wots_calls': {k: sum(v) for k, v in result['eight_lane_wots_calls_per_fixture'].items()}}))


if __name__ == '__main__':
    main()
