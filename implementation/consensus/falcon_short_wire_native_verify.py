"""Measure zero-tail transport for the padded Falcon row of SIT-BIP-0002.

Run from any directory with python3. Requires Linux, cc and liboqs. The wire
fixture carries a signature and public key per input. It exercises Bitcoin
serialization and witness identity. Digests are synthetic and independent of
that envelope. Consensus script execution and peer negotiation are outside scope.
"""
import ctypes as ct
import hashlib
import io
import itertools
import json
import os
from pathlib import Path
import platform
import random
import shutil
import statistics
import subprocess
import tempfile


N = 256
PAD = 666
KEY = 897
NAMES = ('padded_native', 'short_restore_padded_native', 'short_direct_falcon_native')
DEST = Path(__file__).resolve().parents[2] / 'benchmarks' / 'falcon_short_wire_native_verify.json'


class Row(ct.Structure):
    _fields_ = [('pk', ct.c_ubyte * KEY), ('msg', ct.c_ubyte * 32),
                ('padded', ct.c_ubyte * PAD), ('shortsig', ct.c_ubyte * PAD),
                ('length', ct.c_size_t)]


NATIVE = r'''
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <time.h>
#include <dlfcn.h>

typedef struct {
    uint8_t pk[897], msg[32], padded[666], shortsig[666];
    size_t length;
} Row;
size_t row_size(void) { return sizeof(Row); }
const char *oqs_version_used(void) { return OQS_version(); }
const char *oqs_path_used(void) {
    Dl_info info;
    return dladdr((void *)OQS_SIG_verify, &info) ? info.dli_fname : NULL;
}
int prepare(Row *rows, size_t n) {
    OQS_SIG *s = OQS_SIG_new("Falcon-padded-512");
    if (!s) return 0;
    int ok = 0;
    uint8_t pk[897], *sk = NULL;
    if (s->length_public_key != sizeof(pk) || s->length_signature != 666) goto done;
    sk = malloc(s->length_secret_key);
    if (!sk) goto done;
    for (size_t i = 0; i < n; ++i) {
        if (i % 16 == 0 && OQS_SIG_keypair(s, pk, sk) != OQS_SUCCESS) goto done;
        memcpy(rows[i].pk, pk, sizeof(pk));
        size_t size = 0;
        if (OQS_SIG_sign(s, rows[i].padded, &size, rows[i].msg, 32, sk) != OQS_SUCCESS || size != 666) goto done;
    }
    ok = 1;
done:
    if (sk) OQS_MEM_secure_free(sk, s->length_secret_key);
    OQS_SIG_free(s);
    return ok;
}
static int thread_ns(uint64_t *out) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) return 0;
    *out = (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec;
    return 1;
}
int run_panel(const Row *rows, const uint32_t *order, size_t n, int mode, uint64_t *elapsed) {
    if (mode < 0 || mode > 2) return -1;
    OQS_SIG *s = OQS_SIG_new(mode == 2 ? "Falcon-512" : "Falcon-padded-512");
    if (!s) return -1;
    uint64_t start, end;
    int accepted = 0;
    uint8_t restored[666];
    if (!thread_ns(&start)) { OQS_SIG_free(s); return -1; }
    for (size_t i = 0; i < n; ++i) {
        const Row *r = rows + order[i];
        const uint8_t *sig = r->padded;
        size_t size = sizeof(r->padded);
        if (mode != 0) {
            size = r->length;
            if (size <= 41 || size > sizeof(restored) || !r->shortsig[size - 1]) continue;
            sig = r->shortsig;
            if (mode == 1) {
                memcpy(restored, sig, size);
                memset(restored + size, 0, sizeof(restored) - size);
                sig = restored;
                size = sizeof(restored);
            }
        }
        accepted += OQS_SIG_verify(s, r->msg, sizeof(r->msg), sig, size, r->pk) == OQS_SUCCESS;
    }
    int clock_ok = thread_ns(&end);
    OQS_SIG_free(s);
    if (!clock_ok || end <= start) return -1;
    *elapsed = end - start;
    return accepted;
}
'''


def check(condition, description):
    if not condition:
        raise ValueError(description)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    raise ValueError('outside fixture CompactSize range')


def item(data):
    return compact(len(data)) + data


def take(stream, n):
    data = stream.read(n)
    check(len(data) == n, 'truncated transaction fixture')
    return data


def count(stream):
    prefix = take(stream, 1)[0]
    if prefix < 253:
        return prefix
    check(prefix == 253, 'unsupported fixture length')
    n = int.from_bytes(take(stream, 2), 'little')
    check(n >= 253, 'nonminimal CompactSize')
    return n


def witness_id(tx):
    return hashlib.sha256(hashlib.sha256(tx).digest()).digest()[::-1].hex()


def transaction(rows, short):
    version = (2).to_bytes(4, 'little')
    inputs = bytearray(compact(len(rows)))
    witness = bytearray()
    for i, row in enumerate(rows):
        prev = hashlib.sha256(b'outpoint/' + i.to_bytes(4, 'little')).digest()
        inputs.extend(prev + bytes(4) + b'\x00' + bytes.fromhex('ffffffff'))
        signature = bytes(row.shortsig[:row.length]) if short else bytes(row.padded)
        witness.extend(b'\x02' + item(signature) + item(bytes(row.pk)))
    payout = b'\x51\x20' + hashlib.sha256(b'fixture payout').digest()
    body = bytes(inputs) + b'\x01' + (1000).to_bytes(8, 'little') + item(payout)
    return version + b'\x00\x01' + body + witness + bytes(4), version + body + bytes(4)


def restore_fixture(wire):
    stream = io.BytesIO(wire)
    take(stream, 4)
    check(take(stream, 2) == b'\x00\x01', 'missing witness marker')
    n = count(stream)
    check(n in (16, 64, 256), 'unexpected input count')
    for _ in range(n):
        take(stream, 36)
        take(stream, count(stream))
        take(stream, 4)
    check(count(stream) == 1, 'unexpected output count')
    take(stream, 8)
    take(stream, count(stream))
    out = bytearray(wire[:stream.tell()])
    for _ in range(n):
        check(count(stream) == 2, 'unexpected witness count')
        sig = take(stream, count(stream))
        pk = take(stream, count(stream))
        check(41 < len(sig) <= PAD and sig[-1] != 0 and len(pk) == KEY, 'invalid short frame')
        out.extend(b'\x02' + item(sig.ljust(PAD, b'\x00')) + item(pk))
    out.extend(take(stream, 4))
    check(not stream.read(1), 'trailing transaction bytes')
    return bytes(out)


def core_crosscheck(binary, tx, stripped):
    decoded = json.loads(subprocess.run([binary, '-regtest', '-json', '-'], input=tx.hex(),
                         text=True, capture_output=True, check=True).stdout)
    check(decoded['hash'] == witness_id(tx) and decoded['txid'] == witness_id(stripped), 'Core hash disagreement')
    check(decoded['weight'] == 3 * len(stripped) + len(tx), 'Core weight disagreement')


def benchmark(lib):
    lib.row_size.restype = ct.c_size_t
    lib.oqs_version_used.restype = lib.oqs_path_used.restype = ct.c_char_p
    lib.prepare.argtypes = [ct.POINTER(Row), ct.c_size_t]
    lib.run_panel.argtypes = [ct.POINTER(Row), ct.POINTER(ct.c_uint32), ct.c_size_t,
                              ct.c_int, ct.POINTER(ct.c_uint64)]
    check(lib.row_size() == ct.sizeof(Row), 'native struct layout mismatch')
    rows = (Row * N)()
    for i, row in enumerate(rows):
        row.msg[:] = hashlib.sha256(b'Sitoshi/Falcon/short-wire/v1/' + i.to_bytes(4, 'little')).digest()
    check(lib.prepare(rows, N) == 1, 'padded Falcon signing failed')
    check(len({bytes(r.pk) for r in rows}) == 16, 'key panel mismatch')
    check(len({bytes(r.msg) for r in rows}) == N, 'digest panel mismatch')
    lengths = []
    fingerprint = hashlib.sha256()
    for row in rows:
        sig = bytes(row.padded)
        short = sig.rstrip(b'\x00')
        check(len(short) > 41 and short.ljust(PAD, b'\x00') == sig, 'padding round trip')
        row.length = len(short)
        row.shortsig[:len(short)] = short
        lengths.append(len(short))
        fingerprint.update(bytes(row.pk) + bytes(row.msg) + sig)

    def run(mode, order):
        indices = (ct.c_uint32 * N)(*order)
        elapsed = ct.c_uint64()
        accepted = lib.run_panel(rows, indices, N, mode, ct.byref(elapsed))
        check(accepted >= 0, 'native verifier unavailable or timing failed: ' + NAMES[mode])
        return accepted, elapsed.value

    order = list(range(N))
    positive = [run(m, order)[0] for m in range(3)]
    check(positive[:2] == [N, N], 'ordinary or restored signature failed')
    for r in rows:
        r.msg[0] ^= 1
    negative = [run(m, order)[0] for m in range(3)]
    check(negative == [0, 0, 0], 'changed digest accepted')
    for r in rows:
        r.msg[0] ^= 1
    modes = [m for m in range(3) if positive[m] == N]
    rng = random.Random(1368)
    orders = list(itertools.permutations(modes))
    timings = []
    for _ in range(18 // len(orders)):
        rng.shuffle(orders)
        for perm in orders:
            rng.shuffle(order)
            sample = {}
            for m in perm:
                accepted, ns = run(m, order)
                check(accepted == N, 'timed verification disagreement')
                sample[NAMES[m]] = ns
            timings.append({'mode_order': [NAMES[m] for m in perm], 'thread_cpu_ns_per_panel': sample})
    medians = {NAMES[m]: statistics.median(s['thread_cpu_ns_per_panel'][NAMES[m]] for s in timings) for m in modes}
    ratios = {NAMES[m]: statistics.median(s['thread_cpu_ns_per_panel'][NAMES[m]] /
              s['thread_cpu_ns_per_panel'][NAMES[0]] for s in timings) for m in modes}

    envelopes = []
    core = shutil.which('bitcoin-tx')
    for n in (16, 64, 256):
        original, stripped = transaction(rows[:n], False)
        wire, short_stripped = transaction(rows[:n], True)
        restored = restore_fixture(wire)
        check(stripped == short_stripped and original == restored, 'transaction reconstruction failed')
        check((witness_id(wire) == witness_id(original)) == (wire == original), 'witness hash control failed')
        saved = sum(len(item(bytes(r.padded))) - len(item(bytes(r.shortsig[:r.length]))) for r in rows[:n])
        check(len(original) - len(wire) == saved, 'framing disagreement')
        if core:
            core_crosscheck(core, original, stripped)
            core_crosscheck(core, wire, stripped)
        envelopes.append({'inputs': n, 'original_bytes': len(original), 'short_bytes': len(wire),
                          'saved_bytes': saved, 'original_weight_WU': len(stripped) * 3 + len(original),
                          'original_wtxid': witness_id(original), 'restored_wtxid': witness_id(restored),
                          'short_envelope_hash': witness_id(wire), 'txid': witness_id(stripped)})
    path = Path(os.fsdecode(lib.oqs_path_used())).resolve(strict=True)
    return {'status': 'PASS', 'schema_version': 1, 'keys': 16, 'signatures': N,
            'fixture_sha256': fingerprint.hexdigest(), 'liboqs': lib.oqs_version_used().decode(),
            'library_path': str(path), 'library_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
            'kernel': platform.release(), 'arch': platform.machine(), 'cpu_affinity': sorted(os.sched_getaffinity(0)),
            'bitcoin_tx_decoder': core, 'accepted_original_digest': dict(zip(NAMES, positive)),
            'accepted_changed_digest': dict(zip(NAMES, negative)),
            'direct_support_on_entire_panel': positive[2] == N,
            'short_signature_length_histogram': {str(k): lengths.count(k) for k in sorted(set(lengths))},
            'ordinary_signature_item_total_B': N * len(item(bytes(PAD))),
            'short_signature_item_total_B': sum(len(compact(k)) + k for k in lengths),
            'paired_rounds': timings, 'median_thread_cpu_ns_per_panel': medians,
            'median_paired_ratio_to_padded': ratios, 'transaction_fixtures': envelopes,
            'scope': 'Native signature paths and two-item synthetic witness envelopes. Fresh random funded-key analogues each run. Thread CPU includes short-frame checks and any repadding; excludes transaction parsing, hashing and key generation. Positive corpus compatibility only. Fixed signature positions are known to the fixture decoder. Transport negotiation, consensus validation, relay admission and ARM hardware are unmeasured.'}


def main():
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / 'verify.c'
        binary = Path(temp) / 'verify.so'
        source.write_text(NATIVE)
        compiler = os.environ.get('CC', 'cc')
        subprocess.run([compiler, '-std=c11', '-O3', '-shared', '-fPIC', '-I/usr/local/include', str(source),
                        '-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib', '-Wl,--no-as-needed',
                        '-loqs', '-pthread', '-ldl', '-o', str(binary)], check=True)
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
        data = benchmark(ct.CDLL(str(binary)))
    DEST.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DEST.parent, delete=False) as f:
        json.dump(data, f, sort_keys=True, indent=2, allow_nan=False)
        f.write('\n')
        pending = Path(f.name)
    try:
        check(json.loads(pending.read_text()) == data, 'dataset serialization mismatch')
        os.replace(pending, DEST)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps({k: data[k] for k in ('status', 'liboqs', 'ordinary_signature_item_total_B',
          'short_signature_item_total_B', 'accepted_original_digest', 'accepted_changed_digest',
          'median_thread_cpu_ns_per_panel', 'median_paired_ratio_to_padded', 'bitcoin_tx_decoder')}))
    print('Dataset:', DEST.name)


if __name__ == '__main__':
    main()
