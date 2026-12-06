"""Restore the ML-DSA-44 hint tail from its global colex rank on the Core pod.

The test uses a normalized 51-byte little-endian integer at the decoder boundary.
It tests rank arithmetic independently of any relay protocol's outer framing.
"""
import ctypes
import hashlib
import json
import math
import os
from pathlib import Path
import random
import statistics
import subprocess
import sys
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
V09 = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': ('2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c', 'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': ('058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb', '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}
C = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>

enum { LIMBS = 13, POSITIONS = 1024, MAX_HINTS = 80 };
typedef struct { uint32_t v[LIMBS]; } Number;

static int compare(const Number *a, const Number *b) {
    for (int i = LIMBS - 1; i >= 0; --i) {
        if (a->v[i] != b->v[i]) return a->v[i] > b->v[i] ? 1 : -1;
    }
    return 0;
}

static void subtract(Number *a, const Number *b) {
    uint64_t borrow = 0;
    for (int i = 0; i < LIMBS; ++i) {
        uint64_t old = a->v[i];
        uint64_t sub = (uint64_t)b->v[i] + borrow;
        a->v[i] = (uint32_t)(old - sub);
        borrow = old < sub;
    }
}

/* Every call represents an exact binomial recurrence. Check both endpoints. */
static int scale_exact(Number *a, unsigned mul, unsigned div) {
    uint64_t carry = 0;
    for (int i = 0; i < LIMBS; ++i) {
        uint64_t product = (uint64_t)a->v[i] * mul + carry;
        a->v[i] = (uint32_t)product;
        carry = product >> 32;
    }
    if (carry || !div) return 0;
    uint64_t rem = 0;
    for (int i = LIMBS - 1; i >= 0; --i) {
        uint64_t word = (rem << 32) | a->v[i];
        a->v[i] = (uint32_t)(word / div);
        rem = word % div;
    }
    return rem == 0;
}

int restore(const uint8_t in[51], uint8_t out[84]) {
    Number rank = {{0}}, term = {{1}}, zero = {{0}};
    for (int i = 0; i < 51; ++i)
        rank.v[i / 4] |= (uint32_t)in[i] << (8 * (i % 4));
    unsigned h = 0;
    while (compare(&rank, &term) >= 0) {
        if (h == MAX_HINTS) return 0;
        subtract(&rank, &term);
        if (!scale_exact(&term, POSITIONS - h, h + 1)) return 0;
        ++h;
    }
    memset(out, 0, 84);
    unsigned k = h;
    if (!scale_exact(&term, POSITIONS - h, POSITIONS)) return 0;
    for (int n = POSITIONS - 1; k && n >= 0; --n) {
        /* term = C(n,k), including the forced suffix where n = k-1. */
        if (compare(&rank, &term) >= 0) {
            subtract(&rank, &term);
            unsigned previous_k = k--;
            out[k] = (uint8_t)(n % 256);
            ++out[80 + n / 256];
            if (k && !scale_exact(&term, previous_k, (unsigned)n)) return 0;
        } else if (!scale_exact(&term, (unsigned)n - k, (unsigned)n)) {
            return 0;
        }
    }
    for (int row = 1; row < 4; ++row) out[80 + row] += out[79 + row];
    return !k && compare(&rank, &zero) == 0;
}

int restore_batch(const uint8_t *ranks, uint8_t *tails, size_t count) {
    for (size_t i = 0; i < count; ++i)
        if (!restore(ranks + 51*i, tails + 84*i)) return 0;
    return 1;
}
'''


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def replays():
    results = {}
    for name, (source, output) in REPLAYS.items():
        path = FORMAL / name
        require(sha(path.read_bytes()) == source, f'source mismatch in {name}')
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, check=True, timeout=90)
        require(sha(run.stdout) == output, f'output mismatch in {name}')
        results[name] = {'source_sha256': source, 'stdout_sha256': output}
    return results


SIZES = [math.comb(1024, h) for h in range(81)]
OFFSETS = [sum(SIZES[:h]) for h in range(81)]
DOMAIN = sum(SIZES)


def arithmetic_bounds():
    # C(n,k) <= C(1024,80) on the whole decoder domain. Every multiplier is <=1024.
    term, factor, rem, low, divisor = z3.Ints('term factor rem low divisor')
    cases = {
        'binomial_product_overflows_416_bits': [term >= 0, term <= max(SIZES), factor >= 0, factor <= 1024, term * factor >= 2**416],
        'division_word_overflows_uint64': [divisor >= 1, divisor <= 1024, rem >= 0, rem < divisor, low >= 0, low < 2**32, rem * 2**32 + low >= 2**64],
        'division_quotient_overflows_limb': [divisor >= 1, divisor <= 1024, rem >= 0, rem < divisor, low >= 0, low < 2**32, rem * 2**32 + low >= divisor * 2**32],
    }
    out = {}
    for key, clauses in cases.items():
        solver = z3.Solver()
        solver.set(timeout=10000)
        solver.add(*clauses)
        result = solver.check()
        require(result == z3.unsat, f'{key} returned {result}')
        out[key] = str(result)
    require(DOMAIN <= 2**408, 'rank field too short')
    return out


def rank_of(pos):
    return OFFSETS[len(pos)] + sum(math.comb(n, k) for k, n in enumerate(pos, 1))


def tail_of(pos):
    ends = [sum(n < bound for n in pos) for bound in (256, 512, 768, 1024)]
    return bytes(n % 256 for n in pos) + bytes(80 - len(pos)) + bytes(ends)


def positions(tail):
    pos = []
    start = 0
    for row, end in enumerate(tail[80:]):
        require(start <= end <= 80, 'invalid stock hint row delimiter')
        pos.extend(256 * row + n for n in tail[start:end])
        start = end
    require(pos == sorted(set(pos)) and tail_of(pos) == tail, 'noncanonical stock tail')
    return pos


def build(tmp):
    src = tmp / 'restore.c'
    lib = tmp / 'restore.so'
    src.write_text(C)
    subprocess.run(['gcc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-Wvla', '-fPIC', '-shared', str(src), '-o', str(lib)], check=True)
    native = ctypes.CDLL(str(lib))
    native.restore.argtypes = [ctypes.c_char_p, ctypes.c_void_p]
    native.restore.restype = ctypes.c_int
    native.restore_batch.argtypes = [ctypes.c_char_p, ctypes.c_void_p, ctypes.c_size_t]
    native.restore_batch.restype = ctypes.c_int
    return native


def boundary_cases(lib):
    rng = random.Random(1794)
    checked = 0
    dest = ctypes.create_string_buffer(84)
    for h in range(81):
        panels = [list(range(h)), list(range(1024-h, 1024)), sorted(rng.sample(range(1024), h))]
        for pos in panels:
            wire = rank_of(pos).to_bytes(51, 'little')
            require(lib.restore(wire, dest) == 1 and dest.raw == tail_of(pos), f'colex boundary at h={h}')
            checked += 1
    for rank in (DOMAIN, 2**408 - 1):
        require(lib.restore(rank.to_bytes(51, 'little'), dest) == 0, 'out-of-domain rank accepted')
    return checked


def signed_panel(lib):
    ranks = bytearray()
    tails = bytearray()
    corpus = hashlib.sha256()
    for key_index in range(8):
        with oqs.Signature('ML-DSA-44') as signer:
            pk = signer.generate_keypair()
            for payment in range(8):
                msg = f'Sitoshi colex release fixture/{key_index}/{payment}'.encode()
                sig = signer.sign(msg)
                require(len(sig) == 2420, 'unexpected ML-DSA parameter set')
                wire = rank_of(positions(sig[-84:])).to_bytes(51, 'little')
                dest = ctypes.create_string_buffer(84)
                require(lib.restore(wire, dest) == 1, 'rank restoration failed')
                restored = sig[:-84] + dest.raw
                require(restored == sig and signer.verify(msg, restored, pk), 'stock verification failed')
                ranks.extend(wire)
                tails.extend(dest.raw)
                corpus.update(pk + sig)
    batch = bytes(ranks)
    expected = bytes(tails)
    dest = ctypes.create_string_buffer(len(expected))
    ns = []
    for trial in range(12):
        start = time.thread_time_ns()
        ok = lib.restore_batch(batch, dest, 64)
        elapsed = time.thread_time_ns() - start
        require(ok == 1 and dest.raw == expected, 'batch output mismatch')
        if trial:
            ns.append(elapsed / 64)
    return {'verified_signatures': 64, 'keys': 8, 'fresh_corpus_sha256': corpus.hexdigest(), 'decode_ns_per_signature_by_batch': ns, 'median_decode_ns': statistics.median(ns)}


def archive(tmp, panel):
    marker = b'== Table-free reconstruction of ML-DSA-44 hint positions'
    original = DRAFT.read_bytes()
    require(original.count(marker) <= 1, 'duplicate archive section')
    if marker in original:
        return 'existing verified section retained'
    body = '\n\n' + marker.decode() + '\n\n'
    body += (f'A native decoder reconstructed the original 84-byte hint tail for 64 signatures from eight fresh ML-DSA-44 keys. Stock liboqs verified all 64 restored 2,420-byte signatures. The decoder accepts a 51-byte global rank, uses 32-bit limbs and allocates no rank table or heap storage. Its median decoding cost was {panel["median_decode_ns"]/1000:.3f} microseconds per signature across 11 warm, single-core batches. The measurement includes writing the tail. Signature verification was timed separately from this measurement boundary only in the earlier Turn 1784 benchmark. That benchmark reported 4,653,992 bytes of shared rank tables. The two runs used different corpora. Whole-device RAM and signing latency remain unmeasured by this test.\n\n')
    body += ('For SIT-BIP-0501, Turn 1793 measured the default Core 28 mempool boundary for the funded, annex-free, signed carrier layout. Core admitted 390,940 payload bytes at 400,000 WU and rejected 390,941 bytes at 400,001 WU. The R9.15 payload of 397,425 bytes weighed 406,606 WU in that layout. R9.16 specifies a separate upgraded carrier policy and a 453,891-byte envelope. Its 27.7651 ms estimate and provisional 480,000 WU charge await an independent native verifier timed end to end.\n')
    candidate = original + body.encode()
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='colex_release_', suffix='.typ', delete=False) as f:
        path = Path(f.name)
    try:
        path.write_bytes(candidate)
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(tmp / 'private.pdf')], cwd=ROOT, check=True, timeout=120)
        require(DRAFT.read_bytes() == original, 'draft changed during private compile')
        path.chmod(DRAFT.stat().st_mode)
        os.replace(path, DRAFT)
    finally:
        path.unlink(missing_ok=True)
    return 'recorded after private compile'


def main():
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
    require(sha(public.read_bytes()) == V09, 'public v0.9 digest mismatch')
    pinned = replays()
    bounds = arithmetic_bounds()
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        lib = build(tmp)
        synthetic = boundary_cases(lib)
        panel = signed_panel(lib)
        record = archive(tmp, panel)
    print(json.dumps({'status': 'PASS', 'vote': 'WORKING', 'archive': record, 'cpu': core, 'z3_version': z3.get_version_string(), 'z3': bounds, 'synthetic_valid_vectors': synthetic, 'invalid_rank_vectors': 2, 'native_source_sha256': sha(C.encode()), 'rank_table_bytes': 0, 'panel': panel, 'replays': pinned, 'public_v09_sha256': V09, 'scope': 'Normalized integer rank to stock hint tail. Timing excludes signing, outer framing and liboqs verification. No same-corpus timing comparison to the dense decoder or device RAM measurement.'}, sort_keys=True))


if __name__ == '__main__':
    main()
