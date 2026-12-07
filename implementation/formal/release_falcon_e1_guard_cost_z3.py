"""Measure an explicit E1 encoding check on the stock Falcon-padded-512 path."""
import argparse
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
ALG = 'Falcon-padded-512'
N = 256
SIG = 666
PK = 897
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
O1 = ROOT / 'specs/drafts/sit_bip_0002_r6_6_o1_output_fanout_work_closure.py'
MARK = '// release-falcon-e1-explicit-guard-cost-v1'

NATIVE = r'''
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
_Static_assert(CHAR_BIT == 8 && UINT_MAX == UINT32_MAX, "32-bit unsigned required");

int canonical(const unsigned char *s, size_t size) {
    if (size != 666 || s[0] != 0x39) return 0;
    unsigned pos = 41 * 8;
    for (unsigned k = 0; k < 512; ++k) {
        unsigned i = pos / 8;
        uint32_t word = 0;
        if (i + 4 <= size) {
            word = ((uint32_t)s[i] << 24) | ((uint32_t)s[i+1] << 16)
                 | ((uint32_t)s[i+2] << 8) | s[i+3];
        } else {
            for (unsigned j = 0; j < 4 && i+j < size; ++j)
                word |= (uint32_t)s[i+j] << (24 - 8*j);
        }
        word <<= pos % 8;
        unsigned low = word >> 24;
        unsigned high = __builtin_clz((word << 8) | 1u);
        if (high >= 16 || (low == 128 && high == 0)) return 0;
        pos += 9 + high;
        if (pos > size * 8) return 0;
    }
    unsigned i = pos / 8;
    if (pos % 8) {
        if (s[i] & ((1u << (8 - pos % 8)) - 1u)) return 0;
        ++i;
    }
    for (; i < size; ++i) if (s[i]) return 0;
    return 1;
}

typedef struct OQS_SIG OQS_SIG;
typedef int (*verify_fn)(const OQS_SIG *, const unsigned char *, size_t,
                         const unsigned char *, size_t, const unsigned char *);

unsigned panel(verify_fn verify, const OQS_SIG *alg, const unsigned char *keys,
               const unsigned char *msgs, const unsigned char *sigs,
               unsigned count, unsigned start, int guarded) {
    unsigned accepted = 0;
    for (unsigned j = 0; j < count; ++j) {
        unsigned i = (start + j) % count;
        const unsigned char *sig = sigs + 666*i;
        if (guarded && !canonical(sig, 666)) continue;
        accepted += verify(alg, msgs + 32*i, 32, sig, 666, keys + 897*i) == 0;
    }
    return accepted;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def leading_zeros(word, width):
    count = z3.IntVal(width)
    for i in range(width):
        count = z3.If(z3.Extract(i, i, word) == 1, width - 1 - i, count)
    return count


def formal():
    word = z3.BitVec('lookahead', 32)
    for offset in range(8):
        aligned = word << offset
        fast_low = z3.Extract(31, 24, aligned)
        fast_high = leading_zeros((aligned << 8) | 1, 32)
        ref_low = z3.Extract(31-offset, 24-offset, word)
        ref_high = leading_zeros(z3.Extract(23-offset, 8-offset, word), 16)
        solver = z3.Solver()
        solver.add(z3.Or(fast_low != ref_low,
                         (fast_high < 16) != (ref_high < 16),
                         z3.And(ref_high < 16, fast_high != ref_high)))
        require(solver.check() == z3.unsat, f'coefficient lookahead at offset {offset}')
    extra = z3.Int('unary_zero_bits')
    used = 41 + (512 * 9 + extra + 7) / 8
    solver = z3.Solver()
    solver.add(extra >= 0, (used <= SIG) != (extra <= 392))
    require(solver.check() == z3.unsat, 'Falcon padded body capacity')
    return {'lookahead_offsets_unsat': 8, 'total_unary_zero_bits_cap': 392}


def scalar(sig):
    if len(sig) != SIG or sig[0] != 0x39:
        return False
    bits = ''.join(f'{b:08b}' for b in sig[41:])
    pos = 0
    for _ in range(512):
        if pos + 9 > len(bits):
            return False
        low = int(bits[pos:pos+8], 2)
        end = bits.find('1', pos + 8, pos + 24)
        if end < 0 or (low == 128 and end == pos + 8):
            return False
        pos = end + 1
    return '1' not in bits[pos:]


def fixtures():
    keys, msgs, sigs = [], [], []
    for slot in range(64):
        with oqs.Signature(ALG) as signer:
            pk = signer.generate_keypair()
            require(len(pk) == PK, 'public key size')
            for seq in range(4):
                msg = hashlib.sha256(b'Sitoshi/E1/guard-cost/v1' + pk + bytes([slot, seq])).digest()
                sig = signer.sign(msg)
                require(scalar(sig), 'independent padded signature parse')
                keys.append(pk)
                msgs.append(msg)
                sigs.append(sig)
    require((len(set(keys)), len(set(msgs)), len(set(sigs))) == (64, N, N), 'distinct fixture bank')
    return b''.join(keys), b''.join(msgs), b''.join(sigs)


def loaded_oqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and Path(fields[5]).name.split('.so')[0] == 'liboqs':
            paths.add(fields[5])
    require(len(paths) == 1, f'expected one loaded liboqs, found {sorted(paths)}')
    return ct.CDLL(paths.pop())


def benchmark(folder):
    allowed = os.sched_getaffinity(0)
    cpu = min(allowed)
    os.sched_setaffinity(0, {cpu})
    try:
        src, so = folder / 'guard.c', folder / 'guard.so'
        src.write_text(NATIVE)
        subprocess.run(['cc', '-O3', '-std=c11', '-shared', '-fPIC', str(src), '-o', str(so)], check=True)
        native = ct.CDLL(str(so))
        native.canonical.argtypes = [ct.c_char_p, ct.c_size_t]
        native.canonical.restype = ct.c_int
        native.panel.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_char_p, ct.c_char_p, ct.c_char_p,
                                 ct.c_uint, ct.c_uint, ct.c_int]
        native.panel.restype = ct.c_uint
        keys, msgs, sigs = fixtures()
        for i in range(N):
            sig = sigs[i*SIG:(i+1)*SIG]
            require(native.canonical(sig, SIG) == 1, 'native parser rejected stock signature')
            controls = (sig[:-1], sig + b'\x00', bytes([0]) + sig[1:], sig[:41] + bytes(SIG-41))
            for value in controls:
                require(not scalar(value) and native.canonical(value, len(value)) == 0, 'framing control')
        lib = loaded_oqs()
        lib.OQS_SIG_new.argtypes = [ct.c_char_p]
        lib.OQS_SIG_new.restype = ct.c_void_p
        lib.OQS_SIG_free.argtypes = [ct.c_void_p]
        lib.OQS_SIG_free.restype = None
        alg = lib.OQS_SIG_new(ALG.encode())
        require(alg, 'stock algorithm handle')
        verify = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
        try:
            def run(mode, start, messages):
                return native.panel(verify, alg, keys, messages, sigs, N, start, mode)
            wrong = msgs[32:] + msgs[:32]
            for mode in (0, 1):
                require(run(mode, 0, wrong) == 0 and run(mode, 0, msgs) == N, 'signature controls')
            samples = []
            for r in range(12):
                order = (r % 2, 1 - r % 2)
                ns = [0, 0]
                start = 37*r % N
                for mode in order:
                    tick = time.perf_counter_ns()
                    accepted = run(mode, start, msgs)
                    ns[mode] = time.perf_counter_ns() - tick
                    require(accepted == N, 'timed verify count')
                samples.append({'first': order[0], 'start': start, 'stock_ns': ns[0], 'e1_ns': ns[1]})
        finally:
            lib.OQS_SIG_free(alg)
        deltas = [(s['e1_ns']-s['stock_ns']) / N for s in samples]
        ratios = [s['e1_ns']/s['stock_ns'] for s in samples]
        return {'cpu': cpu, 'keys': 64, 'digests': N, 'checks_per_arm_per_round': N,
                'changed_digest_rejections_per_arm': N, 'guard_controls': 4*N,
                'bank_sha256': hashlib.sha256(keys+msgs+sigs).hexdigest(),
                'stock_median_ns': statistics.median(s['stock_ns']/N for s in samples),
                'e1_median_ns': statistics.median(s['e1_ns']/N for s in samples),
                'paired_delta_median_ns': statistics.median(deltas),
                'paired_ratio_median': statistics.median(ratios), 'paired_rounds': samples}
    finally:
        os.sched_setaffinity(0, allowed)


def archive(panel):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    if MARK.encode() in original:
        return 'first passing panel already archived'
    addition = f'''\n\n{MARK}
== Falcon witness validation cost

The E1 research rule selects a canonical 666-byte Falcon-padded-512 signature. A pinned RunPod core checked 256 distinct signed digests from 64 fresh keys in each arm of 12 paired rounds. Both arms called the same stock padded verifier. One arm first scanned all 512 encoded coefficients and checked the unused bits and trailing bytes. Each arm rejected all 256 changed digests.

Median time per signature was {panel['stock_median_ns']/1000:.3f} µs for stock verification and {panel['e1_median_ns']/1000:.3f} µs with the explicit scan. The median within-round difference was {panel['paired_delta_median_ns']:+.1f} ns per signature. These measurements cover warm verification on prepared digests. They quantify the separate scan in this implementation. Direct FE-1 verification and physical cross-architecture calibration remain open.

The O1 reproduction passed all 11 checks. Its modeled charges are 1,628 WU for Falcon, 1,817 WU provisionally for FE-1, 3,920 WU for ML-DSA-44 and 28,108 WU for SLH-DSA-128s. The R6.5 veto remains open.
'''
    fd, name = tempfile.mkstemp(prefix='.falcon-e1-cost-', suffix='.typ', dir=draft.parent)
    candidate = Path(name)
    try:
        with os.fdopen(fd, 'wb') as out:
            out.write(original + addition.encode())
        candidate.chmod(draft.stat().st_mode & 0o777)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp)/'preview.pdf')], check=True)
        require(draft.read_bytes() == original, 'draft changed during compilation')
        os.replace(candidate, draft)
    finally:
        candidate.unlink(missing_ok=True)
    return 'first passing panel archived'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
    require(hashlib.sha256(public.read_bytes()).hexdigest() == PUBLIC_HASH, 'public v1.3 digest')
    proof = formal()
    replay = subprocess.run([sys.executable, str(O1)], cwd=ROOT, text=True, capture_output=True)
    if replay.returncode:
        raise RuntimeError((replay.stdout + replay.stderr)[-3000:])
    lines = [line for line in replay.stdout.splitlines() if line.startswith('PASS:') and 'O1_OUTPUT_FANOUT_COVERED_ROWS_UNCHANGED' in line]
    require(len(lines) == 1 and all(token in lines[0] for token in ('FA=1628', 'FE=1817', 'ML=3920', 'SLH=28108', '11/11')), 'O1 receipt')
    with tempfile.TemporaryDirectory() as tmp:
        panel = benchmark(Path(tmp))
    print(json.dumps({'formal': proof, 'o1': lines[0], 'public_v13_sha256': PUBLIC_HASH, 'panel': panel,
                      'archive': archive(panel) if args.archive else 'measurement only',
                      'scope': 'Warm stock verification on prepared digests. FE-1 recovery, Taproot script execution and cold-block timing are outside this panel.'}), flush=True)


if __name__ == '__main__':
    main()
