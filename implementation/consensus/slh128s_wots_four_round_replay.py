"""Measure reuse of the first four SHA-256 rounds within an SLH-DSA WOTS+ layer.

Run from any directory. The default run creates a public, replayable dataset.
Pass --replay to verify the archived signatures and both native kernels again.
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
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/slh128s_wots_four_round_replay.json'
PAYMENTS = 16
LAYERS = 7
CHAINS = 35
N = 16
ROUNDS = 12
REPEATS = 8
FLAGS = ['-std=c++17', '-O3', '-fPIC', '-shared', '-msha', '-mssse3', '-msse4.1']

NATIVE = r'''
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <immintrin.h>
#include <openssl/sha.h>

using Vec = __m128i;
using Byte = unsigned char;
struct State { Vec abef, cdgh; };
static constexpr uint32_t K[64] = {
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
};
static inline Vec load(const void *p) {
  return _mm_loadu_si128(reinterpret_cast<const Vec *>(p));
}
static inline Vec swap_bytes(Vec x) {
  return _mm_shuffle_epi8(x, _mm_setr_epi8(3,2,1,0,7,6,5,4,11,10,9,8,15,14,13,12));
}
static inline State pack(const Byte *p) {
  Vec a = _mm_shuffle_epi32(load(p), 0xb1);
  Vec b = _mm_shuffle_epi32(load(p+16), 0x1b);
  return {_mm_alignr_epi8(a,b,8), _mm_blend_epi16(b,a,0xf0)};
}
static inline State four(State s, Vec words, int group) {
  Vec wk = _mm_add_epi32(words, load(K + 4*group));
  s.cdgh = _mm_sha256rnds2_epu32(s.cdgh, s.abef, wk);
  s.abef = _mm_sha256rnds2_epu32(s.abef, s.cdgh, _mm_shuffle_epi32(wk,0x0e));
  return s;
}
// Both paths have one identical call boundary per chain step. The full path
// executes group zero inside that boundary. The shared path receives its state.
template<bool shared>
__attribute__((noinline)) static Vec compress(State iv, State start, Vec first, const Byte *block) {
  Vec words[4] = {first, swap_bytes(load(block+16)), swap_bytes(load(block+32)), swap_bytes(load(block+48))};
  State s = start;
  if constexpr (!shared) s = four(iv, first, 0);
  for (int group=1; group<4; ++group) s = four(s, words[group], group);
  #pragma GCC unroll 12
  for (int group=4; group<16; ++group) {
    int i = group & 3;
    Vec a = _mm_sha256msg1_epu32(words[i], words[(i+1)&3]);
    Vec d = words[(i+3)&3];
    a = _mm_add_epi32(a, _mm_alignr_epi8(d, words[(i+2)&3], 4));
    words[i] = _mm_sha256msg2_epu32(a, d);
    s = four(s, words[i], group);
  }
  Vec a = _mm_shuffle_epi32(_mm_add_epi32(s.abef, iv.abef), 0x1b);
  Vec b = _mm_shuffle_epi32(_mm_add_epi32(s.cdgh, iv.cdgh), 0xb1);
  return swap_bytes(_mm_blend_epi16(a,b,0xf0));
}
extern "C" int seed_state(const Byte *seed, Byte *out) {
  Byte padded[64] = {};
  std::memcpy(padded, seed, 16);
  SHA256_CTX ctx;
  if (!SHA256_Init(&ctx) || !SHA256_Update(&ctx, padded, sizeof(padded))) return 0;
  static_assert(sizeof(ctx.h)==32, "unexpected SHA256_CTX state");
  std::memcpy(out, ctx.h, 32);
  return 1;
}
// A row carries 32 midstate bytes, 22 address bytes, 35 digits and 35 openings.
// The host supplies the fixed-size rows after independent signature validation.
template<bool shared>
static void layers(const Byte *p, size_t count, Byte *out) {
  constexpr size_t stride = 32+22+35+35*16;
  for (size_t row=0; row<count; ++row, p+=stride) {
    State iv = pack(p);
    Byte block[64] = {};
    std::memcpy(block, p+32, 22);
    block[38] = 0x80;
    block[62] = 3;
    block[63] = 0x30;  // 816 bits including the padded seed block
    Vec first = swap_bytes(load(block));
    State start = iv;
    if constexpr (shared) start = four(iv, first, 0);
    for (int chain=0; chain<35; ++chain, out+=16) {
      block[17] = static_cast<Byte>(chain);
      Vec value = load(p+89+16*chain);
      for (int step=p[54+chain]; step<15; ++step) {
        block[21] = static_cast<Byte>(step);
        _mm_storeu_si128(reinterpret_cast<Vec *>(block+22), value);
        value = compress<shared>(iv, start, first, block);
      }
      _mm_storeu_si128(reinterpret_cast<Vec *>(out), value);
    }
  }
}
extern "C" void full(const Byte *p, size_t n, Byte *out) { layers<false>(p,n,out); }
extern "C" void shared_four(const Byte *p, size_t n, Byte *out) { layers<true>(p,n,out); }
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def be(value, size):
    return value.to_bytes(size, 'big')


def address(layer, tree, kind, keypair, field1=0, field2=0):
    return bytes([layer]) + be(tree, 8) + bytes([kind]) + be(keypair, 4) + be(field1, 4) + be(field2, 4)


def auth_root(node, auth, index, combine):
    for height, sibling in enumerate(auth, 1):
        pair = sibling + node if index & 1 else node + sibling
        index >>= 1
        node = combine(height, index, pair)
    return node


def reference(pk, msg, sig, midstate):
    require(len(pk) == 32 and len(sig) == 7856, 'unexpected SLH-DSA dimensions')
    seed, public_root = pk[:N], pk[N:]
    prefix = seed + bytes(48)
    def thash(adr, value):
        return sha(prefix + adr + value)[:N]

    randomizer = sig[:N]
    inner = sha(randomizer + pk + b'\x00\x00' + msg)
    digest = sha(randomizer + seed + inner + bytes(4))[:30]
    fors_bits = int.from_bytes(digest[:21], 'big')
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(digest[28:], 'big') & 511
    parts = iter(sig[j:j+N] for j in range(N, len(sig), N))
    roots = []
    for i in range(14):
        local_index = (fors_bits >> (12 * (13-i))) & 4095
        index = (i << 12) + local_index
        node = thash(address(0, tree, 3, leaf, 0, index), next(parts))
        roots.append(auth_root(node, [next(parts) for _ in range(12)], index,
                               lambda h, j, pair: thash(address(0, tree, 3, leaf, h, j), pair)))
    node = thash(address(0, tree, 4, leaf), b''.join(roots))
    rows, ends = [], []
    steps = 0
    for layer in range(LAYERS):
        digits = [nibble for byte in node for nibble in (byte >> 4, byte & 15)]
        checksum = sum(15 - digit for digit in digits)
        digits.extend([(checksum >> 8) & 15, (checksum >> 4) & 15, checksum & 15])
        openings = [next(parts) for _ in range(CHAINS)]
        rows.append(midstate + address(layer, tree, 0, leaf) + bytes(digits) + b''.join(openings))
        tips = []
        for chain, (value, digit) in enumerate(zip(openings, digits)):
            for step in range(digit, 15):
                value = thash(address(layer, tree, 0, leaf, chain, step), value)
            tips.append(value)
            steps += 15 - digit
        joined = b''.join(tips)
        ends.append(joined)
        node = thash(address(layer, tree, 1, leaf), joined)
        node = auth_root(node, [next(parts) for _ in range(9)], leaf,
                         lambda h, j, pair: thash(address(layer, tree, 2, 0, h, j), pair))
        leaf, tree = tree & 511, tree >> 9
    require(next(parts, None) is None and node == public_root, 'hashlib public root mismatch')
    return b''.join(rows), b''.join(ends), steps


def mechanism():
    for name in oqs.get_enabled_sig_mechanisms():
        normalized = ''.join(c for c in name.lower() if c.isalnum())
        if normalized in {'slhdsasha2128s', 'slhdsapuresha2128s'}:
            return name
    raise RuntimeError('pure FIPS 205 SHA2-128s mechanism unavailable')


def fresh(name):
    records = []
    for i in range(PAYMENTS):
        msg = sha(b'Sitoshi WOTS four-round payment digest v1' + be(i, 4))
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
        records.append({'public_key': pk.hex(), 'digest': msg.hex(), 'signature': sig.hex()})
    return records


def compile_kernels(directory):
    src, obj = directory / 'wots.cpp', directory / 'wots.so'
    src.write_text(NATIVE, encoding='utf-8')
    subprocess.run(['g++', *FLAGS, str(src), '-lcrypto', '-o', str(obj)], check=True)
    lib = ctypes.CDLL(str(obj))
    lib.seed_state.argtypes = [ctypes.c_char_p, ctypes.c_void_p]
    lib.seed_state.restype = ctypes.c_int
    for fn in (lib.full, lib.shared_four):
        fn.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_void_p]
        fn.restype = None
    return lib


def prepare(records, name, lib):
    require(len(records) == PAYMENTS, 'payment count')
    for field in ('public_key', 'digest'):
        require(len({r[field] for r in records}) == PAYMENTS, 'repeated ' + field)
    inputs, outputs, steps = [], [], []
    with oqs.Signature(name) as verifier:
        for record in records:
            pk, msg, sig = (bytes.fromhex(record[k]) for k in ('public_key', 'digest', 'signature'))
            require(len(msg) == 32 and len(pk) == 32 and len(sig) == 7856, 'record length')
            require(verifier.verify(msg, sig, pk), 'stock signature verification')
            require(not verifier.verify(bytes([msg[0] ^ 1]) + msg[1:], sig, pk), 'changed digest accepted')
            mid = ctypes.create_string_buffer(32)
            require(lib.seed_state(pk[:N], mid) == 1, 'seed midstate')
            rows, ends, count = reference(pk, msg, sig, mid.raw)
            inputs.append(rows)
            outputs.append(ends)
            steps.append(count)
    packed, expected = b''.join(inputs), b''.join(outputs)
    require(len(packed) == PAYMENTS * LAYERS * 649, 'native input size')
    require(len(expected) == PAYMENTS * LAYERS * CHAINS * N, 'native output size')
    return packed, expected, steps


def check_kernels(lib, packed, expected):
    out = ctypes.create_string_buffer(len(expected))
    for fn in (lib.full, lib.shared_four):
        ctypes.memset(out, 0xa5, len(expected))
        fn(packed, PAYMENTS * LAYERS, out)
        require(out.raw == expected, fn.__name__ + ' endpoint mismatch')
    return out


def measure(lib, packed, expected, out):
    kernels = {'full': lib.full, 'shared_four': lib.shared_four}
    pairs = []
    for i in range(ROUNDS):
        order = list(kernels) if i % 2 == 0 else list(reversed(kernels))
        trial = {}
        for key in order:
            fn = kernels[key]
            start = time.thread_time_ns()
            for _ in range(REPEATS):
                fn(packed, PAYMENTS * LAYERS, out)
            elapsed = time.thread_time_ns() - start
            require(out.raw == expected and elapsed > 0, 'timed kernel verification')
            trial[key] = elapsed
        pairs.append(trial)
    norm = REPEATS * PAYMENTS
    return {'batch_thread_ns': pairs, 'payments_per_timed_batch': norm,
            'median_ns_per_payment': {k: statistics.median(p[k] for p in pairs) / norm for k in kernels},
            'paired_median_ns_saved_per_payment': statistics.median(p['full'] - p['shared_four'] for p in pairs) / norm,
            'shared_path_wins': sum(p['shared_four'] < p['full'] for p in pairs)}


def corpus_hash(records):
    return sha(json.dumps(records, sort_keys=True, separators=(',', ':')).encode()).hex()


def replay(path, name, lib):
    saved = json.loads(path.read_text(encoding='utf-8'))
    require(saved['mechanism'] == name and corpus_hash(saved['records']) == saved['corpus_sha256'], 'corpus identity')
    require(saved['native_source_sha256'] == sha(NATIVE.encode()).hex(), 'native source identity')
    packed, expected, steps = prepare(saved['records'], name, lib)
    check_kernels(lib, packed, expected)
    require(saved['chain_steps_per_payment'] == steps and saved['endpoints_sha256'] == sha(expected).hex(), 'archived endpoints or step counts')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    cpuinfo = Path('/proc/cpuinfo').read_text()
    flags = next(line.split(':', 1)[1].split() for line in cpuinfo.splitlines() if line.startswith('flags'))
    require({'sse4_1', 'ssse3'} <= set(flags) and bool({'sha_ni', 'sha'} & set(flags)), 'requires native x86 SHA instructions')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'one-core affinity')
    name = mechanism()
    with tempfile.TemporaryDirectory() as directory:
        lib = compile_kernels(Path(directory))
        if args.replay:
            replay(DATA, name, lib)
            print(json.dumps({'status': 'PASS', 'replayed': str(DATA.relative_to(ROOT))}))
            return
        records = fresh(name)
        packed, expected, steps = prepare(records, name, lib)
        out = check_kernels(lib, packed, expected)
        timing = measure(lib, packed, expected, out)
        result = {'schema': 1, 'mechanism': name, 'records': records, 'corpus_sha256': corpus_hash(records),
                  'native_source_sha256': sha(NATIVE.encode()).hex(), 'endpoints_sha256': sha(expected).hex(),
                  'chain_steps_per_payment': steps, 'checked_endpoints_per_kernel': len(expected) // N,
                  'cpu': cpu, 'machine': platform.machine(), 'cpu_model': next((line.split(':', 1)[1].strip() for line in cpuinfo.splitlines() if line.startswith('model name')), None),
                  'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
                  'flags': FLAGS, 'python': platform.python_version(), 'liboqs': str(oqs.oqs_version()),
                  'clock': 'CLOCK_THREAD_CPUTIME_ID via time.thread_time_ns', 'timing': timing,
                  'scope': 'Warm WOTS+ chain verification over seven layers, including input reads, partial-state preparation and endpoint writes. Seed midstates, digits, FORS, authentication paths, signing and stock verification are outside the timed interval.'}
        with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, suffix='.tmp', delete=False, encoding='utf-8') as handle:
            temp = Path(handle.name)
            try:
                json.dump(result, handle, separators=(',', ':'), allow_nan=False)
                handle.write('\n')
                handle.flush()
                os.fsync(handle.fileno())
            except BaseException:
                handle.close()
                temp.unlink(missing_ok=True)
                raise
        try:
            replay(temp, name, lib)
            os.replace(temp, DATA)
        finally:
            temp.unlink(missing_ok=True)
        print(json.dumps({'status': 'PASS', 'dataset': str(DATA.relative_to(ROOT)), 'corpus_sha256': result['corpus_sha256'],
                          'checked_endpoints_per_kernel': result['checked_endpoints_per_kernel'], 'signed_payments': len(records),
                          'median_ns_per_payment': timing['median_ns_per_payment'], 'paired_median_ns_saved_per_payment': timing['paired_median_ns_saved_per_payment'],
                          'shared_path_wins': timing['shared_path_wins'], 'paired_rounds': ROUNDS}))


if __name__ == '__main__':
    main()
