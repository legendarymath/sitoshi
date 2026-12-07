import ctypes as ct
import fcntl
import hashlib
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

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
O1 = ROOT / 'specs/drafts/sit_bip_0002_r6_6_o1_output_fanout_work_closure.py'
MARKER = '// release_taproot_single_output_hash_reuse_z3'
ALL = (0, 1, 129)
NONE = (2, 130)
SINGLE = (3, 131)
NATIVE = r'''
#include <openssl/sha.h>
#include <openssl/crypto.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>

const char *backend(void) { return OpenSSL_version(OPENSSL_VERSION); }

static int digest(const unsigned char *p, size_t n, unsigned char out[32]) {
    SHA256_CTX ctx;
    return SHA256_Init(&ctx) && SHA256_Update(&ctx, p, n) && SHA256_Final(out, &ctx);
}

/* Offsets refer to the harness's immutable, independently serialized outputs.
   Each 33-byte observation records presence and digest for the test oracle. */
int select_outputs(const unsigned char *wire, const size_t *offset, size_t outputs,
                   const unsigned char *types, size_t inputs, size_t per_input,
                   int reuse, unsigned char *observed, size_t calls[2]) {
    unsigned char all[32], single[32];
    int have_all = 0;
    calls[0] = calls[1] = 0;
    for (size_t i = 0; i < inputs; ++i) {
        int have_single = 0;
        for (size_t j = 0; j < per_input; ++j, observed += 33) {
            unsigned int t = types[i * per_input + j];
            switch (t) {
            case 0: case 1: case 129:
                if (!have_all) {
                    if (!digest(wire, offset[outputs], all)) return -1;
                    ++calls[0];
                    have_all = 1;
                }
                observed[0] = 1;
                memcpy(observed + 1, all, 32);
                break;
            case 2: case 130:
                memset(observed, 0, 33);
                break;
            case 3: case 131:
                if (i >= outputs) return -2;
                if (!reuse || !have_single) {
                    if (!digest(wire + offset[i], offset[i + 1] - offset[i], single)) return -1;
                    ++calls[1];
                    have_single = 1;
                }
                observed[0] = 1;
                memcpy(observed + 1, single, 32);
                break;
            default: return -3;
            }
        }
    }
    return 0;
}
'''


def formal():
    length, prior, calls = z3.Ints('length prior calls')
    def blocks(n):
        return (n + 72) / 64
    def exclude(label, *conditions):
        solver = z3.Solver()
        solver.add(*conditions)
        if solver.check() != z3.unsat:
            raise ValueError(label)
        return label
    # A CTxOut includes 8 value bytes and at least one script-length byte.
    # Calls here count SHA-256 compression blocks, including final padding.
    proofs = [exclude('one output of length L needs at most floor(L/9) blocks',
                      length >= 9, 9 * blocks(length) > length),
              exclude('adding the next distinct output preserves the summed bound',
                      length >= 9, prior >= 0, calls >= 0, 9 * calls <= prior,
                      9 * (calls + blocks(length)) > prior + length)]
    # A transaction-wide hash adds blocks(total). Empty scripts attain the
    # individual-hash term exactly for any positive number of outputs.
    for n in (1, 64, 253, 1024):
        assert n * ((9 + 72) // 64) == (9 * n) // 9
    return proofs


def output_bytes(index, script_len):
    if script_len < 253:
        prefix = bytes([script_len])
    else:
        prefix = b'\xfd' + script_len.to_bytes(2, 'little')
    script = hashlib.shake_256(index.to_bytes(4, 'little')).digest(script_len)
    return (1000 + index).to_bytes(8, 'little') + prefix + script


def load_native(directory):
    src = directory / 'selector.c'
    so = directory / 'selector.so'
    src.write_text(NATIVE, encoding='utf-8')
    subprocess.run(['cc', '-O2', '-std=c11', '-Wno-deprecated-declarations', '-shared',
                    '-fPIC', str(src), '-o', str(so), '-lcrypto'], check=True)
    lib = ct.CDLL(str(so))
    lib.backend.restype = ct.c_char_p
    size_ptr = ct.POINTER(ct.c_size_t)
    lib.select_outputs.argtypes = [ct.c_char_p, size_ptr, ct.c_size_t, ct.c_char_p,
                                   ct.c_size_t, ct.c_size_t, ct.c_int, ct.c_void_p, size_ptr]
    lib.select_outputs.restype = ct.c_int
    return lib


def reference(outputs, types, per_input):
    full = hashlib.sha256(b''.join(outputs)).digest()
    individual = [hashlib.sha256(item).digest() for item in outputs]
    records = []
    for k, t in enumerate(types):
        if t in ALL:
            records.append(b'\x01' + full)
        elif t in SINGLE:
            records.append(b'\x01' + individual[k // per_input])
        elif t in NONE:
            records.append(bytes(33))
        else:
            raise ValueError(t)
    return b''.join(records)


def measure(lib, n, lengths, modes):
    outputs = [output_bytes(i, lengths[i % len(lengths)]) for i in range(n)]
    wire = b''.join(outputs)
    starts = [0]
    for item in outputs:
        starts.append(starts[-1] + len(item))
    offsets = (ct.c_size_t * len(starts))(*starts)
    k = len(modes)
    types = bytes(modes[(j + i) % k] for i in range(n) for j in range(k))
    expected = reference(outputs, types, k)
    observed = ct.create_string_buffer(len(expected))
    calls = (ct.c_size_t * 2)()
    selector = lib.select_outputs
    args = [(wire, offsets, n, types, n, k, arm, observed, calls) for arm in (0, 1)]
    counts = []
    for arm in (0, 1):
        assert selector(*args[arm]) == 0 and observed.raw == expected
        expected_all = int(any(t in ALL for t in modes))
        expected_single = n * (1 if arm else sum(t in SINGLE for t in modes))
        assert list(calls) == [expected_all, expected_single]
        counts.append(list(calls))
    # At single-output layouts batch calls to amortize clock reads. Both arms
    # include the same ctypes crossing and writes to the observation buffer.
    repeat = max(1, 512 // n)
    rounds = []
    for r in range(12):
        row = [0, 0]
        for arm in (r % 2, 1 - r % 2):
            start = time.thread_time_ns()
            for _ in range(repeat):
                rc = selector(*args[arm])
                if rc:
                    raise RuntimeError(rc)
            row[arm] = time.thread_time_ns() - start
        rounds.append(row)
    blocks = lambda size: (size + 72) // 64
    selected_blocks = sum(blocks(len(item)) for item in outputs)
    shared_blocks = counts[1][0] * blocks(len(wire))
    assert selected_blocks <= len(wire) // 9
    if lengths == (0,):
        assert selected_blocks == len(wire) // 9
    return {'outputs': n, 'script_lengths_B': lengths, 'modes': modes, 'output_wire_B': len(wire),
            'wire_sha256': hashlib.sha256(wire).hexdigest(), 'checked_selections_per_arm': n * k,
            'sha256_calls_all_single_by_arm': counts, 'cached_compression_blocks': shared_blocks + selected_blocks,
            'timed_transactions_per_round_per_arm': repeat, 'round_ns_uncached_cached': rounds,
            'median_ns_per_tx': [statistics.median(row[a] / repeat for row in rounds) for a in (0, 1)],
            'paired_median_ns_saved_per_tx': statistics.median((a-b) / repeat for a, b in rounds)}


def boundary_controls(lib):
    output = output_bytes(0, 34)
    offsets = (ct.c_size_t * 2)(0, len(output))
    observed = ct.create_string_buffer(66)
    calls = (ct.c_size_t * 2)()
    for reuse in (0, 1):
        for t in SINGLE:
            assert lib.select_outputs(output, offsets, 1, bytes([3, t]), 2, 1,
                                      reuse, observed, calls) == -2
        for t in ALL + NONE:
            types = bytes([3, t])
            assert lib.select_outputs(output, offsets, 1, types, 2, 1, reuse, observed, calls) == 0
            assert observed.raw == reference([output], types, 1)
        assert lib.select_outputs(output, offsets, 1, bytes([128]), 1, 1,
                                  reuse, observed, calls) == -3


def archive(rows):
    summary = ['\n' + MARKER, '== Taproot output commitments across hash types',
               'For SIGHASH_SINGLE, the input index selects one serialized output. Both SINGLE variants select the same output on that input. A verifier processing each input once can keep its 32-byte output digest until it advances to the next input. DEFAULT and ALL can share one transaction-wide output digest. NONE omits the output commitment.',
               'For L serialized output bytes, Z3 bounded the compression blocks for distinct SINGLE selections by floor(L/9), including SHA-256 padding on each selection. An empty script gives a nine-byte output and attains this bound. Computing the transaction-wide digest adds floor((L+72)/64) compression blocks when requested.',
               'The native selector and the independent Python reference agreed on every recorded selection. The table gives warm thread CPU time for a transaction with 1,024 inputs and outputs. Each input used all seven hash types. Both arms cached the transaction-wide digest.',
               '#table(columns: 3, [Output scripts], [Rehash SINGLE], [Reuse on input],']
    for row in rows:
        if row['outputs'] == 1024 and len(row['modes']) == 7:
            label = 'Empty' if row['script_lengths_B'] == (0,) else 'Mixed sizes'
            a, b = row['median_ns_per_tx']
            summary.append(f'[{label}], [{a/1000:.2f} µs], [{b/1000:.2f} µs],')
    summary.extend([')', 'The timed paths used precomputed output offsets and wrote one observation per check. These measurements cover output digest selection on one host. Complete Taproot payment timing, FE-1 pricing and cross-CPU calibration remain separate release gates.', ''])
    fd = os.open(DRAFT.parent, os.O_RDONLY)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        old = DRAFT.read_bytes()
        if MARKER.encode() in old:
            return 'first passing panel already archived'
        with tempfile.TemporaryDirectory(dir=DRAFT.parent) as scratch:
            # Keep the candidate beside the source to preserve relative includes.
            with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
                candidate = Path(f.name)
            try:
                candidate.write_bytes(old + ('\n'.join(summary) + '\n').encode())
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                                str(Path(scratch) / 'check.pdf')], check=True)
                shutil.copymode(DRAFT, candidate)
                if old != DRAFT.read_bytes():
                    raise RuntimeError('draft changed during compilation')
                os.replace(candidate, DRAFT)
            finally:
                candidate.unlink(missing_ok=True)
        return 'first passing panel archived'
    finally:
        os.close(fd)


def main():
    if not __debug__:
        raise RuntimeError('verification requires assertions enabled')
    assert hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_HASH
    proofs = formal()
    result = subprocess.run([sys.executable, str(O1)], cwd=ROOT, capture_output=True, text=True)
    matches = [s for s in result.stdout.splitlines() if s.startswith('PASS:') and
               'O1_OUTPUT_FANOUT_COVERED_ROWS_UNCHANGED' in s and '11/11' in s]
    if result.returncode or not matches:
        raise RuntimeError('O1 replay failed\n' + (result.stdout + result.stderr)[-2500:])
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as scratch:
        lib = load_native(Path(scratch))
        boundary_controls(lib)
        # Scripts of 46/47 bytes straddle SHA-256's one-block padding boundary.
        # Scripts of 252/253 bytes straddle the CompactSize length boundary.
        rows = [measure(lib, n, lengths, modes) for n in (1, 64, 253, 1024)
                for lengths in ((0,), (0, 22, 34, 46, 47, 252, 253))
                for modes in ((3,), (0, 1, 2, 3, 129, 130, 131))]
        backend = lib.backend().decode()
    receipt = {'public_v13_sha256': PUBLIC_HASH, 'sitoshi_O1_replay': matches[-1],
               'formal_unsat': proofs, 'cpu': cpu, 'machine': platform.machine(),
               'openssl': backend, 'native_source_sha256': hashlib.sha256(NATIVE.encode()).hexdigest(),
               'rows': rows, 'archive': archive(rows)}
    print(json.dumps(receipt))


if __name__ == '__main__':
    main()
