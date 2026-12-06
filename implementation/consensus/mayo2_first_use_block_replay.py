"""Replay first-use MAYO-2 and ML-DSA-44 payment mixes under frozen input prices.

Each transaction has one fresh key, one input and one P2TR-sized output. The
35-byte experimental leaf and 33-byte control stand-in are framing fixtures.
The payment digest is benchmark-specific. Timings cover SHA256(pk), commitment
comparison and stock liboqs verification over precomputed digests. They exclude
parsing, sighash construction, script execution, UTXO lookup and block I/O.
"""
import ctypes as ct
import hashlib
import json
import os
import platform
import statistics
import struct
import subprocess
import tempfile
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
NAMES = ('ML-DSA-44', 'MAYO-2')
FLOORS = (3256, 3937)
LIMIT = 4_000_000
RESERVE = 4_000
ROUNDS = 12
DOMAIN = b'Sitoshi/first-use-block-replay/v1\x00'

NATIVE = r'''
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef struct {
    unsigned int alg;
    const unsigned char *pk, *commitment, *msg, *sig;
    size_t pklen, siglen;
} Row;

const char *bench_version(void) { return OQS_version(); }

static int thread_ns(uint64_t *value) {
    struct timespec ts;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts)) return 0;
    *value = (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
    return 1;
}

int replay(const Row *rows, size_t count, uint64_t *elapsed) {
    OQS_SIG *methods[2] = {OQS_SIG_new("ML-DSA-44"), OQS_SIG_new("MAYO-2")};
    int result = -1;
    uint64_t start, finish;
    if (!methods[0] || !methods[1] || !thread_ns(&start)) goto done;
    for (size_t i = 0; i < count; ++i) {
        const Row *r = rows + i;
        unsigned char h[SHA256_DIGEST_LENGTH];
        if (r->alg > 1 || r->pklen != methods[r->alg]->length_public_key) goto done;
        if (!SHA256(r->pk, r->pklen, h)) goto done;
        if (memcmp(h, r->commitment, sizeof h) != 0 ||
            OQS_SIG_verify(methods[r->alg], r->msg, 32, r->sig, r->siglen, r->pk) != OQS_SUCCESS) {
            result = 0;
            goto done;
        }
    }
    if (!thread_ns(&finish) || finish <= start) goto done;
    *elapsed = finish - start;
    result = 1;
done:
    OQS_SIG_free(methods[0]);
    OQS_SIG_free(methods[1]);
    return result;
}
'''


class Row(ct.Structure):
    _fields_ = [('alg', ct.c_uint), ('pk', ct.c_char_p), ('commitment', ct.c_char_p),
                ('msg', ct.c_char_p), ('sig', ct.c_char_p), ('pklen', ct.c_size_t),
                ('siglen', ct.c_size_t)]


def sha(data):
    return hashlib.sha256(data).digest()


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 0xffffffff:
        return b'\xfe' + struct.pack('<I', n)
    return b'\xff' + struct.pack('<Q', n)


def item(data):
    return compact(len(data)) + data


def payment(alg, index):
    label = DOMAIN + struct.pack('<BI', alg, index)
    version = struct.pack('<I', 2)
    lock = bytes(4)
    txin = sha(label + b'outpoint') + bytes(4) + b'\x00' + b'\xfd\xff\xff\xff'
    txout = struct.pack('<Q', 98000) + item(b'\x51\x20' + sha(label + b'payee'))
    body = compact(1) + txin + compact(1) + txout
    stripped = version + body + lock
    with oqs.Signature(NAMES[alg]) as signer:
        pk = bytes(signer.generate_keypair())
        commitment = sha(pk)
        leaf = b'\x20' + commitment + bytes([0x51 + alg, 0xac])
        msg = sha(DOMAIN + stripped + item(leaf) + struct.pack('<Q', 100000))
        sig = bytes(signer.sign(msg))
    control = b'\xc0' + sha(label + b'control')
    witness = compact(4) + b''.join(item(x) for x in (sig, pk, leaf, control))
    wire = version + b'\x00\x01' + body + witness + lock
    raw = 3 * len(stripped) + len(wire)
    input_wu = 4 * len(txin) + len(witness)
    outside_input = 4 * (len(stripped) - len(txin)) + 2
    assert len(txin) == 41 and len(leaf) == 35 and len(control) == 33
    assert outside_input == 214 and raw == outside_input + input_wu
    if alg == 0:
        assert (len(pk), len(sig), input_wu) == (1312, 2420, 3973)
    return {'row': Row(alg, pk, commitment, msg, sig, len(pk), len(sig)),
            'raw': raw, 'charged': outside_input + max(input_wu, FLOORS[alg]),
            'sizes': (len(pk), len(sig)), 'commitment': commitment,
            'wtxid_digest': sha(sha(wire))}


def make_panel(mayo_quarters, pools):
    counts = [0, 0]
    used = []
    raw = charged = RESERVE
    schedule = [(i + 1) * mayo_quarters // 4 - i * mayo_quarters // 4 for i in range(4)]
    while True:
        alg = schedule[len(used) % 4]
        i = counts[alg]
        if i == len(pools[alg]):
            pools[alg].append(payment(alg, i))
        p = pools[alg][i]
        if charged + p['charged'] > LIMIT:
            break
        used.append(p)
        counts[alg] += 1
        raw += p['raw']
        charged += p['charged']
    assert RESERVE < raw <= charged <= LIMIT < charged + p['charged']
    assert len({x['commitment'] for x in used}) == len(used)
    assert len({x['wtxid_digest'] for x in used}) == len(used)
    metrics = {'target_mayo_quarters': mayo_quarters, 'counts': dict(zip(NAMES, counts)),
               'complete_payments': len(used), 'raw_WU_with_reserve': raw,
               'charged_WU_with_reserve': charged, 'remaining_charged_WU': LIMIT - charged,
               'next_scheduled_payment': NAMES[alg], 'next_payment_charged_WU': p['charged'],
               'ordered_corpus_sha256': sha(b''.join(x['wtxid_digest'] for x in used)).hex()}
    return (Row * len(used))(*(x['row'] for x in used)), metrics


def check_native(lib, rows, expected=1):
    elapsed = ct.c_uint64()
    result = lib.replay(rows, len(rows), ct.byref(elapsed))
    if result != expected:
        raise RuntimeError(f'native verification returned {result}, expected {expected}')
    return elapsed.value


def negative_controls(lib, p):
    # Copy the structure while retaining the source fixture and its binary buffers.
    for field in ('msg', 'commitment'):
        bad = (Row * 1)(p['row'])
        original = ct.string_at(getattr(ct.cast(ct.byref(bad[0], getattr(Row, field).offset),
                                                ct.POINTER(ct.c_void_p)).contents, 'value'), 32)
        replacement = bytes([original[0] ^ 1]) + original[1:]
        setattr(bad[0], field, replacement)
        check_native(lib, bad, expected=0)


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    assert os.sched_getaffinity(0) == {cpu}
    assert compact(252).hex() == 'fc' and compact(253).hex() == 'fdfd00'
    pools = [[], []]
    panels = [make_panel(q, pools) for q in range(5)]
    baseline = panels[0][0]
    with tempfile.TemporaryDirectory(prefix='sitoshi-mayo-block-') as tmp:
        src, so = Path(tmp) / 'replay.c', Path(tmp) / 'replay.so'
        src.write_text(NATIVE, encoding='utf-8')
        flags = ['-O3', '-std=gnu11', '-Wall', '-Wextra', '-shared', '-fPIC']
        subprocess.run(['cc', *flags, str(src), '-I/usr/local/include', '-L/usr/local/lib',
                        '-Wl,-rpath,/usr/local/lib', '-loqs', '-lcrypto', '-o', str(so)], check=True)
        lib = ct.CDLL(str(so))
        lib.replay.argtypes = [ct.POINTER(Row), ct.c_size_t, ct.POINTER(ct.c_uint64)]
        lib.replay.restype = ct.c_int
        lib.bench_version.restype = ct.c_char_p
        for pool in pools:
            negative_controls(lib, pool[0])
        for rows, metrics in panels:
            check_native(lib, baseline)
            check_native(lib, rows)
            pairs = []
            for r in range(ROUNDS):
                if r % 2:
                    sample = check_native(lib, rows)
                    reference = check_native(lib, baseline)
                else:
                    reference = check_native(lib, baseline)
                    sample = check_native(lib, rows)
                pairs.append([reference, sample])
            ratios = [v / b for b, v in pairs]
            metrics.update({'paired_thread_ns_stock_then_mix_columns': pairs,
                            'median_mix_thread_ns': statistics.median(v for _, v in pairs),
                            'median_paired_mix_over_stock': statistics.median(ratios),
                            'maximum_observed_paired_mix_over_stock': max(ratios),
                            'pairs_over_1p2': sum(5 * v > 6 * b for b, v in pairs),
                            'payments_vs_stock': len(rows) - len(baseline)})
        algorithms = {}
        for name, floor, pool in zip(NAMES, FLOORS, pools):
            sizes = sorted({p['sizes'] for p in pool})
            algorithms[name] = {'frozen_input_floor_WU': floor, 'pk_sig_byte_pairs': sizes,
                                'observed_first_use_input_WU': sorted({p['raw'] - 214 for p in pool}),
                                'observed_complete_payment_charged_WU': sorted({p['charged'] for p in pool})}
        cpuinfo = Path('/proc/cpuinfo').read_text()
        dataset = {'status': 'PASS', 'algorithms': algorithms, 'reserve_WU': RESERVE,
                   'limit_WU': LIMIT, 'cpu': cpu, 'architecture': platform.machine(),
                   'cpu_model': next((s.partition(':')[2].strip() for s in cpuinfo.splitlines()
                                      if s.startswith('model name')), platform.processor()),
                   'liboqs': lib.bench_version().decode(), 'cc_flags': flags,
                   'cc': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
                   'source_sha256': sha(Path(__file__).read_bytes()).hex(),
                   'panels': [m for _, m in panels], 'paired_rounds': ROUNDS,
                   'scope': 'Fresh distinct keys per panel, shared fixtures across panels. Longest fitting prefix of each schedule. Synthetic first-use framing and experimental digest. Warm native commitment and signature checks only. The 1.2 ratio uses an honest ML-DSA first-use block on this host. PASS denotes replay and accounting integrity.'}
    target = ROOT / 'benchmarks/mayo2_first_use_block_replay.json'
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=target.parent, delete=False, encoding='utf-8') as f:
        json.dump(dataset, f, indent=2, allow_nan=False)
        f.write('\n')
    os.replace(f.name, target)
    print(json.dumps({'status': 'PASS', 'dataset': str(target.relative_to(ROOT)),
                      'panels': [{k: m[k] for k in ('counts', 'payments_vs_stock',
                                 'median_paired_mix_over_stock', 'pairs_over_1p2')} for _, m in panels]}))


if __name__ == '__main__':
    main()
