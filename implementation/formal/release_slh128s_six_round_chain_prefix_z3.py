"""Prove and measure a six-round WOTS+ chain prefix. Run from the repository root."""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
FREEZE = ROOT / 'specs/drafts/sit_bip_0002_r6_5_z4_z2df_fee_envelope_freeze.py'
OLD_REPLAY = ROOT / 'implementation/consensus/slh128s_wots_four_round_replay.py'
OLD_DATA = ROOT / 'benchmarks/slh128s_wots_four_round_replay.json'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
MARK = '// release-slh128s-six-round-prefix-v1'
ROW_BYTES = 625


def require(value, message):
    if not value:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def prove():
    results = {}

    def exclude(name, *conditions):
        solver = z3.Solver()
        solver.set(timeout=15000)
        solver.add(*conditions)
        result = solver.check()
        require(result == z3.unsat, f'{name}: {result}')
        results[name] = str(result)

    def step(state, word, constant):
        a, b, c, d, e, f, g, h = state
        rot = z3.RotateRight
        sigma_e = rot(e, 6) ^ rot(e, 11) ^ rot(e, 25)
        sigma_a = rot(a, 2) ^ rot(a, 13) ^ rot(a, 22)
        t1 = h + sigma_e + ((e & f) ^ (~e & g)) + constant + word
        t2 = sigma_a + ((a & b) ^ (a & c) ^ (b & c))
        return [t1 + t2, a, b, c, d + t1, e, f, g]

    state = [z3.BitVec(name, 32) for name in 'abcdefgh']
    w4, w5 = z3.BitVecs('w4 w5', 32)
    after_five = step(state, w4, 0x3956c25b)
    cached = step(after_five, 0, 0x59f111f1)
    restored = list(cached)
    for index in (0, 4):
        restored[index] = restored[index] + w5
    ordinary = step(after_five, w5, 0x59f111f1)
    exclude('all_eight_registers_after_round_six', z3.Or(*(a != b for a, b in zip(restored, ordinary))))
    chain, offset = z3.BitVecs('chain offset', 32)
    body = z3.BitVec('first_two_value_bytes', 16)
    exclude('address_and_value_word_split', z3.ULT(chain, 35), z3.ULT(offset, 15), z3.Or(
        z3.Concat(z3.Extract(15, 0, chain), z3.Extract(31, 16, offset)) != chain << 16,
        z3.Concat(z3.Extract(15, 0, offset), body) != (offset << 16) + z3.ZeroExt(16, body)))
    steps = z3.Int('steps')
    exclude('one_prefix_pair_per_active_chain', steps >= 0, steps <= 15,
            steps - z3.If(steps > 0, 1, 0) < 0)
    # Independent arithmetic check of the Sitoshi Z4 envelope at maximum depth.
    charge = z3.Int('charge')
    exclude('z4_maximum_charge_for_enumerated_envelope', charge + 4547 + 172 + 272 <= 400000, charge > 395009)
    require(395009 + 4547 + 172 + 272 == 400000, 'Z4 equality witness')
    return results


NATIVE = r'''
#include <immintrin.h>
#include <openssl/sha.h>
#include <cstdint>
#include <cstring>
using V = __m128i;
static constexpr uint32_t K[64] = {
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
static inline V load(const void* p) { return _mm_loadu_si128((const V*)p); }
static inline V reverse_bytes(V x) {
  return _mm_shuffle_epi8(x,_mm_setr_epi8(3,2,1,0,7,6,5,4,11,10,9,8,15,14,13,12));
}
static inline void four(V& abef,V& cdgh,V words,int group) {
  V wk = _mm_add_epi32(words,load(K+4*group));
  cdgh = _mm_sha256rnds2_epu32(cdgh,abef,wk);
  abef = _mm_sha256rnds2_epu32(abef,cdgh,_mm_shuffle_epi32(wk,0x0e));
}
template<bool Six> static void layer(const uint8_t* row,uint8_t* output) {
  uint8_t seed_block[64]={}, block[64]={};
  std::memcpy(seed_block,row,16);
  SHA256_CTX ctx;
  SHA256_Init(&ctx);
  SHA256_Update(&ctx,seed_block,64);
  const auto* h=ctx.h;
  const V iv0=_mm_set_epi32(h[0],h[1],h[4],h[5]);
  const V iv1=_mm_set_epi32(h[2],h[3],h[6],h[7]);
  std::memcpy(block,row+16,14);
  block[38]=0x80;
  block[62]=3;
  block[63]=0x30; // (64 seed bytes + 22 address bytes + 16 value bytes) * 8
  const V words0=reverse_bytes(load(block));
  const V words3=reverse_bytes(load(block+48));
  V common0=iv0, common1=iv1;
  four(common0,common1,words0,0);
  for (int chain=0;chain<35;++chain) {
    uint8_t* value=output+chain*16;
    std::memcpy(value,row+65+16*chain,16);
    int start=row[30+chain];
    if (start==15) continue;
    block[17]=uint8_t(chain);
    V six_state=common1;
    if constexpr(Six) {
      V initial=_mm_add_epi32(load(K+4),_mm_set_epi32(0,0,0,chain<<16));
      six_state=_mm_sha256rnds2_epu32(common1,common0,initial);
    }
    for(int step=start;step<15;++step) {
      block[21]=uint8_t(step);
      std::memcpy(block+22,value,16);
      V words[4]={words0,reverse_bytes(load(block+16)),reverse_bytes(load(block+32)),words3};
      V abef=common0, cdgh=common1;
      if constexpr(Six) {
        V word5=_mm_shuffle_epi32(words[1],0x55);
        cdgh=_mm_add_epi32(six_state,_mm_and_si128(word5,_mm_set_epi32(-1,0,-1,0)));
        V wk=_mm_add_epi32(words[1],load(K+4));
        abef=_mm_sha256rnds2_epu32(abef,cdgh,_mm_shuffle_epi32(wk,0x0e));
      } else { four(abef,cdgh,words[1],1); }
      for(int group=2;group<16;++group) {
        int i=group&3;
        if(group>=4) {
          V next=_mm_sha256msg1_epu32(words[i],words[(i+1)&3]);
          V part=_mm_alignr_epi8(words[(i+3)&3],words[(i+2)&3],4);
          words[i]=_mm_sha256msg2_epu32(_mm_add_epi32(next,part),words[(i+3)&3]);
        }
        four(abef,cdgh,words[i],group);
      }
      abef=_mm_shuffle_epi32(_mm_add_epi32(abef,iv0),0x1b);
      cdgh=_mm_shuffle_epi32(_mm_add_epi32(cdgh,iv1),0xb1);
      V abcd=_mm_blend_epi16(abef,cdgh,0xf0);
      _mm_storeu_si128((V*)value,reverse_bytes(abcd));
    }
  }
}
extern "C" void run(int six,const uint8_t* rows,int count,uint8_t* output) {
  for(int i=0;i<count;++i) {
    if(six) layer<true>(rows+625*i,output+560*i);
    else layer<false>(rows+625*i,output+560*i);
  }
}
'''


def u32(x):
    return x.to_bytes(4, 'big')


def prefix(layer, tree, kind, keypair):
    return bytes([layer]) + tree.to_bytes(8, 'big') + bytes([kind]) + u32(keypair)


def thash(seed, address, value):
    require(len(address) == 22, 'compressed address width')
    return digest(seed + bytes(48) + address + value)[:16]


def climb(seed, address, index, node, path):
    for height, sibling in enumerate(path, 1):
        pair = sibling + node if index & 1 else node + sibling
        index >>= 1
        node = thash(seed, address + u32(height) + u32(index), pair)
    return node


def layers(pk, message, sig, legacy):
    require(len(pk) == 32 and len(sig) == 7856, 'unexpected signature parameters')
    seed, randomizer = pk[:16], sig[:16]
    msg = message if legacy else b'\x00\x00' + message
    expanded = digest(randomizer + seed + digest(randomizer + pk + msg) + bytes(4))
    md = expanded[:21]
    tree = int.from_bytes(expanded[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(expanded[28:30], 'big') & 511
    parts = iter(sig[i:i+16] for i in range(16, len(sig), 16))
    roots = []
    bits = int.from_bytes(md, 'little' if legacy else 'big')
    for i in range(14):
        shift = 12*i if legacy else 12*(13-i)
        index = (i << 12) + ((bits >> shift) & 4095)
        addr = prefix(0, tree, 3, leaf)
        node = thash(seed, addr + bytes(4) + u32(index), next(parts))
        roots.append(climb(seed, addr, index, node, [next(parts) for _ in range(12)]))
    node = thash(seed, prefix(0, tree, 4, leaf) + bytes(8), b''.join(roots))
    rows, expected = [], []
    for layer in range(7):
        addr = prefix(layer, tree, 0, leaf)
        digits = [int(c, 16) for c in node.hex()]
        checksum = sum(15 - d for d in digits)
        digits.extend([checksum >> 8, (checksum >> 4) & 15, checksum & 15])
        openings = [next(parts) for _ in digits]
        rows.append(seed + addr + bytes(digits) + b''.join(openings))
        endpoints = []
        for chain, (digit, value) in enumerate(zip(digits, openings)):
            for step in range(digit, 15):
                value = thash(seed, addr + u32(chain) + u32(step), value)
            endpoints.append(value)
        expected.append(b''.join(endpoints))
        node = thash(seed, prefix(layer, tree, 1, leaf) + bytes(8), expected[-1])
        node = climb(seed, prefix(layer, tree, 2, 0), leaf, node, [next(parts) for _ in range(9)])
        leaf, tree = tree & 511, tree >> 9
    require(next(parts, None) is None and node == pk[16:], 'independent full public root')
    return rows, expected


def signed_panel():
    enabled = {re.sub('[^a-z0-9]', '', s.lower()): s for s in oqs.get_enabled_sig_mechanisms()}
    names = ['slhdsapuresha2128s', 'slhdsasha2128s', 'sphincssha2128ssimple']
    name = next((enabled[k] for k in names if k in enabled), None)
    require(name, 'SHA2-128s simple or pure signer unavailable')
    legacy = name.lower().startswith('sphincs')
    rows, expected = [], []
    for i in range(8):
        message = digest(b'Sitoshi six-round prefix payment v1' + u32(i))
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(message)
            require(signer.verify(message, sig, pk), 'stock signature check')
            require(not signer.verify(digest(message), sig, pk), 'wrong-message control')
        signed_rows, endpoints = layers(pk, message, sig, legacy)
        rows.extend(signed_rows)
        expected.extend(endpoints)
    require(len(rows) == 56 and all(len(row) == ROW_BYTES for row in rows), 'signed rows')
    return name, rows, b''.join(expected)


def measure(tmp, rows, expected):
    source, library = tmp / 'prefix.cpp', tmp / 'prefix.so'
    source.write_text(NATIVE, encoding='utf-8')
    subprocess.run(['g++', '-std=c++17', '-O3', '-msha', '-mssse3', '-msse4.1', '-shared', '-fPIC', str(source), '-lcrypto', '-o', str(library)], check=True)
    module = ctypes.CDLL(str(library))
    run = module.run
    run.argtypes = [ctypes.c_int, ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p]
    run.restype = None
    corpus = b''.join(rows)
    data = ctypes.create_string_buffer(corpus)
    output = ctypes.create_string_buffer(len(expected))
    for mode in (0, 1):
        run(mode, data, len(rows), output)
        require(output.raw == expected, f'native endpoint mismatch for mode {mode}')
    samples = [[], []]
    prior = os.sched_getaffinity(0)
    cpu = min(prior)
    try:
        os.sched_setaffinity(0, {cpu})
        for mode in (0, 1):
            run(mode, data, len(rows), output)
        for pair in range(12):
            for mode in ((0, 1) if pair % 2 == 0 else (1, 0)):
                start = time.thread_time_ns()
                for _ in range(8):
                    run(mode, data, len(rows), output)
                samples[mode].append((time.thread_time_ns() - start) / (8 * 8))
                require(output.raw == expected, 'timed endpoint mismatch')
    finally:
        os.sched_setaffinity(0, prior)
    differences = [a-b for a, b in zip(*samples)]
    steps = [15-d for row in rows for d in row[30:65]]
    return {'cpu': cpu, 'corpus_sha256': digest(corpus).hex(), 'endpoints_per_kernel': len(steps),
            'chain_steps': sum(steps), 'active_chains': sum(s > 0 for s in steps),
            'round_pair_intrinsics_eliminated_in_source': sum(max(s-1, 0) for s in steps),
            'raw_thread_ns_per_payment': samples, 'median_thread_ns_per_payment': list(map(statistics.median, samples)),
            'paired_median_ns_saved': statistics.median(differences), 'six_round_wins': sum(x > 0 for x in differences)}


def replay(path, *args):
    result = subprocess.run([sys.executable, str(path), *args], cwd=ROOT, capture_output=True, text=True)
    require(result.returncode == 0, f'{path.name}: {result.stderr[-1800:]} {result.stdout[-800:]}')
    return result.stdout.strip()


def verify_public():
    release = ROOT / 'specs/releases'
    manifest = {}
    for line in (release / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        stated, filename = line.split(maxsplit=1)
        filename = Path(filename.lstrip('*')).name
        require(filename not in manifest and re.fullmatch(r'[a-fA-F0-9]{64}', stated), 'malformed or duplicate digest')
        actual = digest((release / filename).read_bytes()).hex()
        require(actual == stated.lower(), f'public checksum {filename}')
        manifest[filename] = actual
    require(set(manifest) == {p.name for p in release.glob('*.pdf')}, 'manifest coverage')
    require(manifest.get('Sitoshi-PQ-BTC-v1.3.pdf') == V13, 'public v1.3 digest')
    return len(manifest)


def archive(tmp, name, timing):
    old = DRAFT.read_bytes()
    if MARK.encode() in old:
        return 'existing measurement retained'
    a, b = timing['median_thread_ns_per_payment']
    text = f'''\n\n{MARK}
== Reusing six SHA-256 rounds in WOTS+ verification

Turn 2444 measured a paired median saving of 2.746 microseconds per payment's WOTS+ chains when the verifier shared four rounds across each layer. A second implementation tested whether two further rounds could be shared within each chain. The fifth round reads a word fixed by the chain address. The sixth reads a word containing the step and the first two value bytes. Z3 verified that adding this word to registers A and E restores all eight registers exactly under 32-bit modular arithmetic.

The RunPod trial used {name}, eight independently signed message digests and 56 WOTS+ layers. Both native paths reproduced all {timing['endpoints_per_kernel']:,} reference endpoints. The reference reconstructed every signed public root. Median times per payment were {a/1000:.3f} microseconds for four rounds and {b/1000:.3f} for six. The paired median saving was {timing['paired_median_ns_saved']/1000:.3f} microseconds, with a lower time for six rounds in {timing['six_round_wins']} of 12 pairs. These timings cover the WOTS+ chains, prefix setup and endpoint writes on one x86 core. Full signature verification and other processor families require separate measurements.

The ML-DSA-44 experiments have separate scopes. At T2441 the R7 Elias–Fano relay codec passed 12 of 12 checks with a maximum of 2,393 bytes. At T2445 the experimental self-delimiting stream reached 2,386 bytes including record framing and reconstructed 96 stock-verified signatures from 228,408 bytes. That experiment supplied no native decode-cost qualification for adoption under R7.

For SIT-BIP-0002, T2438 froze the 395,009 WU OV-Ip first-spend ceiling for the enumerated fee-input and change envelope. T2443 independently matched the rule over 720 epochs and closed the shape objection. The open Red-Team veto requires qualifying physical CPU measurements, independently corroborated report provenance, and reporter scoring bound to Z4. Software timing on this host supplies no additional CPU class.
'''
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        stage = Path(f.name)
        f.write(old + text.encode())
    try:
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(tmp / 'draft-check.pdf')], check=True)
        require(DRAFT.read_bytes() == old, 'archival source changed during verification')
        stage.chmod(DRAFT.stat().st_mode & 0o777)
        os.replace(stage, DRAFT)
    finally:
        stage.unlink(missing_ok=True)
    return 'updated'


def main():
    require('sha_ni' in Path('/proc/cpuinfo').read_text().split(), 'x86 SHA-NI required for this timing comparison')
    proofs = prove()
    name, rows, expected = signed_panel()
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        timing = measure(tmp, rows, expected)
        freeze = replay(FREEZE).splitlines()[-1]
        require(all(token in freeze for token in ('PASS', 'cap=395009', 'mismatches=0', '535d800c00b75bd4', '35/35')), 'original Z4 replay')
        previous = 'archived corpus unavailable in checkout'
        if OLD_DATA.is_file():
            previous = replay(OLD_REPLAY, '--replay').splitlines()[-1]
            require('PASS' in previous and 'replayed' in previous, 'T2444 archive replay')
        public = verify_public()
        draft = archive(tmp, name, timing)
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'proofs': proofs, 'algorithm': name,
                      'stock_verified': 8, 'wrong_message_rejected': 8, 'independent_public_roots': 8,
                      'timing': timing, 'original_z4': freeze, 't2444_archive': previous,
                      'public_pdfs_verified': public, 'v13_sha256': V13, 'draft': draft,
                      'scope': 'Warm native WOTS+ chain work with per-layer and per-chain setup. A negative paired saving is retained. No full-verifier timing or release vote follows from this trial.'}, indent=2))


if __name__ == '__main__':
    main()
