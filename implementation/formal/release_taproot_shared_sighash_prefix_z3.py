"""Verify transaction-local TapSighash prefix reuse. Run with --archive to update the draft."""
import argparse
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
C2 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_c2_falcon_seal_k1_anchor.py'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
START = '// BEGIN release-taproot-shared-sighash-prefix-v1'
END = '// END release-taproot-shared-sighash-prefix-v1'
SCHEMES = ('Falcon-padded-512', 'ML-DSA-44')
WIDTHS = (1, 16, 64)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def le(value, size):
    return value.to_bytes(size, 'little')


def tagged(tag, data):
    domain = sha(tag)
    return sha(domain + domain + data)


def fixtures(width):
    # BIP341 script-path SIGHASH_DEFAULT, no annex. Prevouts and scripts are synthetic.
    rows = []
    for tx in range(128 // width):
        seed = b'Sitoshi/shared-prefix/v1' + le(width, 2) + le(tx, 4)
        outpoints, amounts, scripts, sequences, leaves = [], [], [], [], []
        for i in range(width):
            key = sha(seed + le(i, 4))
            outpoints.append(sha(b'prev' + key) + le(i, 4))
            amounts.append(le(100000 + i, 8))
            scripts.append(b'\x22\x51\x20' + sha(b'program' + key))
            sequences.append(le(0xfffffffd - i, 4))
            script = b'\x20' + key + b'\xac'
            leaves.append(tagged(b'TapLeaf', b'\xc0' + bytes([len(script)]) + script))
        outputs = b''.join(le(40000 + j, 8) + b'\x22\x51\x20' + sha(seed + bytes([j])) for j in (0, 1))
        # epoch, hash type, version, lock time, five component hashes, spend_type=2
        head = b'\x00\x00' + le(2, 4) + le(tx, 4)
        fields = [b''.join(outpoints), b''.join(amounts), b''.join(scripts), b''.join(sequences), outputs]
        prefix = head + b''.join(sha(field) for field in fields) + b'\x02'
        require(len(prefix) == 171, 'prefix length')
        for i, leaf in enumerate(leaves):
            tail = le(i, 4) + leaf + b'\x00' + le(0xffffffff, 4)
            require(len(tail) == 41, 'suffix length')
            rows.append(prefix + tail)
    return rows


def formal():
    # The compression function is arbitrary. Both paths must feed it the same blocks
    # from the same state, including the buffered prefix tail and total bit length.
    prefix = z3.BitVec('prefix', 171 * 8)
    suffix = z3.BitVec('suffix', 41 * 8)
    state = z3.BitVec('state_after_tag_block', 256)
    compress = z3.Function('compress', z3.BitVecSort(256), z3.BitVecSort(512), z3.BitVecSort(256))

    def pad(byte_count):
        raw = b'\x80' + bytes((55 - byte_count) % 64) + (byte_count * 8).to_bytes(8, 'big')
        return z3.BitVecVal(int.from_bytes(raw, 'big'), len(raw) * 8)

    def consume(s, blocks):
        require(blocks.size() % 512 == 0, 'partial compression block')
        for high in range(blocks.size() - 1, 0, -512):
            s = compress(s, z3.Extract(high, high - 511, blocks))
        return s

    direct = consume(state, z3.Concat(prefix, suffix, pad(64 + 212)))
    buffered_bits = (171 % 64) * 8
    prior = consume(state, z3.Extract(prefix.size() - 1, buffered_bits, prefix))
    tail = z3.Extract(buffered_bits - 1, 0, prefix)
    reused = consume(prior, z3.Concat(tail, suffix, pad(64 + 128 + 43 + 41)))
    solver = z3.Solver()
    solver.add(direct != reused)
    require(solver.check() == z3.unsat, 'symbolic digest equivalence')
    n = z3.Int('inputs')
    before = n * ((212 + 9 + 63) // 64)
    after = 171 // 64 + n * (((171 % 64) + 41 + 9 + 63) // 64)
    solver = z3.Solver()
    solver.add(n >= 1, z3.Or(before - after != 2 * (n - 1), after > before))
    require(solver.check() == z3.unsat, 'compression-count identity')


NATIVE = r'''
#include <openssl/sha.h>
#include <stddef.h>
#include <string.h>

/* Every group is one transaction. The caller guarantees identical prefixes within it. */
int digest_panel(const unsigned char *records, const unsigned char *domain,
                 unsigned char *out, size_t count, size_t width, int reuse, size_t passes) {
    SHA256_CTX tag;
    if (!width || count % width || !passes) return 0;
    if (!SHA256_Init(&tag) || !SHA256_Update(&tag, domain, 64)) return 0;
    for (size_t pass = 0; pass < passes; ++pass) {
        for (size_t first = 0; first < count; first += width) {
            SHA256_CTX prefix = tag;
            if (reuse && !SHA256_Update(&prefix, records + 212 * first, 171)) return 0;
            for (size_t i = first; i < first + width; ++i) {
                SHA256_CTX current = reuse ? prefix : tag;
                size_t offset = reuse ? 171 : 0;
                if (!SHA256_Update(&current, records + 212 * i + offset, 212 - offset)) return 0;
                if (!SHA256_Final(out + 32 * i, &current)) return 0;
            }
        }
    }
    return 1;
}
'''


def native_api(tmp):
    src, lib = tmp / 'digest.c', tmp / 'digest.so'
    src.write_text(NATIVE)
    subprocess.run(['cc', '-std=c99', '-O2', '-shared', '-fPIC', '-Wno-deprecated-declarations', str(src), '-o', str(lib), '-lcrypto'], check=True)
    fn = ct.CDLL(str(lib)).digest_panel
    fn.argtypes = [ct.c_void_p] * 3 + [ct.c_size_t, ct.c_size_t, ct.c_int, ct.c_size_t]
    fn.restype = ct.c_int
    return fn


def run_layout(fn, width):
    rows = fixtures(width)
    require(len(rows) == 128, 'panel size')
    for first in range(0, len(rows), width):
        require(len({r[:171] for r in rows[first:first + width]}) == 1, 'transaction-local prefix')
    raw = ct.create_string_buffer(b''.join(rows))
    domain = ct.create_string_buffer(sha(b'TapSighash') * 2)
    out = ct.create_string_buffer(len(rows) * 32)
    reference = [tagged(b'TapSighash', row) for row in rows]
    expected = b''.join(reference)
    require(len(set(reference)) == len(rows), 'duplicate digest')

    def visit(mode, passes):
        ct.memset(out, 0, len(out))
        start = time.perf_counter_ns()
        ok = fn(raw, domain, out, len(rows), width, mode, passes)
        elapsed = time.perf_counter_ns() - start
        require(ok and out.raw == expected, 'native digest mismatch')
        return elapsed

    visit(0, 8)
    visit(1, 8)
    timings = []
    passes = 128
    for round_no in range(12):
        elapsed = [0, 0]
        order = [round_no % 2, 1 - round_no % 2]
        for mode in order:
            elapsed[mode] = visit(mode, passes)
        timings.append({'order': order, 'ns': elapsed})
    # Exercise transaction boundaries and finalization with the cached native path.
    # Change the serialized output amount, then recompute its SHA256 component.
    changed_rows = list(rows)
    for tx, first in enumerate(range(0, len(rows), width)):
        seed = b'Sitoshi/shared-prefix/v1' + le(width, 2) + le(tx, 4)
        outputs = b''.join(le(40000 + j + int(j == 0), 8) + b'\x22\x51\x20' + sha(seed + bytes([j])) for j in (0, 1))
        for i in range(first, first + width):
            changed_rows[i] = rows[i][:138] + sha(outputs) + rows[i][170:]
    changed_raw = ct.create_string_buffer(b''.join(changed_rows))
    require(fn(changed_raw, domain, out, len(rows), width, 1, 1) == 1, 'changed payment')
    changed = [out.raw[32*i:32*i+32] for i in range(len(rows))]
    require(changed == [tagged(b'TapSighash', row) for row in changed_rows], 'changed reference')
    counts = {}
    for scheme in SCHEMES:
        good = rejected = 0
        with oqs.Signature(scheme) as signer:
            pk = signer.generate_keypair()
            for msg, other in zip(reference, changed):
                sig = signer.sign(msg)
                good += bool(signer.verify(msg, sig, pk))
                rejected += not signer.verify(other, sig, pk)
        require(good == rejected == len(rows), scheme + ' payment controls')
        counts[scheme] = {'verified': good, 'changed_output_rejected': rejected}
    return {'width': width, 'transactions': len(rows) // width, 'fixture_sha256': sha(raw.raw[:-1]).hex(), 'stock_controls': counts, 'direct_calls_per_tx': 4 * width, 'shared_calls_per_tx': 2 + 2 * width, 'native_passes_per_visit': passes, 'timings': timings, 'median_paired_shared_over_direct': statistics.median(r['ns'][1] / r['ns'][0] for r in timings)}


def archive(tmp, layouts):
    original = DRAFT.read_bytes()
    old = original.decode('utf-8')
    section = '''
== Sharing the final Taproot sighash prefix

For a script-path payment using SIGHASH_DEFAULT without an annex, the epoch and signature message have a 171-byte transaction-wide prefix ending at the spend-type byte. The input index and tapscript extension occupy the final 41 bytes. A verifier can copy the SHA-256 state after the prefix, including its 43 buffered bytes and byte count, then finish each input separately. The cache belongs to one immutable transaction and its spent-output data.

Starting from the precomputed TapSighash tag state, direct hashing takes four compression calls per input. Sharing takes two calls per transaction plus two per input. At 1, 16 and 64 inputs, the direct and shared counts are respectively 4 and 4, 64 and 34, and 256 and 130. These counts cover final digest construction after the five transaction component hashes are available.

Z3 checked equality of the compression inputs for arbitrary prefix and suffix bytes. On each layout, the two native paths matched all 128 Python reference digests. Falcon-padded-512 and ML-DSA-44 each verified all 128 synthetic digest signatures and rejected all 128 altered outputs. The exercise covers digest binding. Script execution, block pricing and physical cross-architecture calibration have separate gates.
'''
    ratios = ', '.join(format(r['median_paired_shared_over_direct'], '.4f') for r in layouts)
    sample = '\nOn the archival RunPod run, median paired shared/direct time ratios were ' + ratios + ' at 1, 16 and 64 inputs. Each of 12 balanced rounds timed native final hashing over preassembled messages on one pinned logical CPU. Signature verification and transaction component hashing were outside this timer.\n'
    if START in old or END in old:
        require(old.count(START) == old.count(END) == 1 and START + '\n' + section in old and old.index(START) < old.index(END), 'existing draft section differs')
        return 'already archived'
    candidate = original + ('\n' + START + '\n' + section + sample + END + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.taproot-prefix-', suffix='.typ', delete=False) as f:
        path = Path(f.name)
    try:
        path.write_bytes(candidate)
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(tmp / 'draft-check.pdf')], cwd=ROOT, check=True, timeout=120)
        require(DRAFT.read_bytes() == original, 'draft changed during compile')
        shutil.copymode(DRAFT, path)
        os.replace(path, DRAFT)
    finally:
        path.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(sha(PDF.read_bytes()).hex() == PUBLIC_SHA, 'public v1.3 digest')
    formal()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        fn = native_api(tmp)
        layouts = [run_layout(fn, width) for width in WIDTHS]
        import sys
        replay = subprocess.run([sys.executable, str(C2)], cwd=ROOT, capture_output=True, text=True, timeout=120)
        lines = [line for line in replay.stdout.splitlines() if line.startswith('PASS:') and 'C2_FALCON_ROWS_SEALED_K1_ANCHOR_NORMALIZED' in line and 'FA=1613 FE=1800' in line and '23/23 checks' in line]
        require(replay.returncode == 0 and len(lines) == 1, 'C2 replay: ' + (replay.stdout + replay.stderr)[-1200:])
        status = archive(tmp, layouts) if args.archive else 'verification only'
        print(json.dumps({'status': 'PASS', 'cpu': cpu, 'z3': z3.get_version_string(), 'z3_negated_claims': ['digest equivalence: unsat', 'compression saving: unsat'], 'layouts': layouts, 'public_v13_sha256': PUBLIC_SHA, 'c2': lines[0], 'draft': status, 'scope': 'Final-hash CPU on synthetic preassembled messages. One fresh signing key per scheme per layout. No consensus price inferred.'}))


if __name__ == '__main__':
    main()
