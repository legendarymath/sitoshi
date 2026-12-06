"""Measure fresh-key disclosure bytes and native verification time on a common budget.

Use --save corpus.json to archive the public keys, signatures and messages from a run.
Use --replay corpus.json to time the identical corpus. The default runs in memory.
The messages are synthetic 32-byte payment digests. This is a cryptographic-field
comparison. Script, control block, transaction framing and consensus charges are excluded.
"""
import argparse
import ctypes as ct
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import statistics
import struct
import subprocess
import tempfile
import time


NAMES = ('Falcon-padded-512', 'SQIsign-p324-3', 'MAYO-2')
FALCON = NAMES[0]
U8 = ct.c_ubyte
BYTE_PTR = ct.POINTER(U8)


class Row(ct.Structure):
    _fields_ = [('pk', BYTE_PTR), ('msg', BYTE_PTR), ('sig', BYTE_PTR), ('sig_len', ct.c_size_t)]


NATIVE = r'''
#include <stddef.h>
typedef struct OQS_SIG OQS_SIG;
extern int OQS_SIG_verify(const OQS_SIG *, const unsigned char *, size_t,
                          const unsigned char *, size_t, const unsigned char *);
typedef struct {
    const unsigned char *pk, *msg, *sig;
    size_t sig_len;
} row;
int verify_group(const OQS_SIG *algorithm, const row *rows, size_t count, size_t repeats) {
    for (size_t r = 0; r < repeats; ++r) {
        for (size_t i = 0; i < count; ++i) {
            const row *v = &rows[i];
            if (OQS_SIG_verify(algorithm, v->msg, 32, v->sig, v->sig_len, v->pk) != 0) return 0;
        }
    }
    return 1;
}
'''


def require(ok, message):
    if not ok:
        raise ValueError(message)


def compact_size(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 4294967295:
        return b'\xfe' + struct.pack('<I', n)
    return b'\xff' + struct.pack('<Q', n)


def disclosure(row):
    pk, _, sig = row
    return compact_size(len(pk)) + pk + compact_size(len(sig)) + sig


def message(i):
    return hashlib.sha256(b'Sitoshi/fresh-disclosure-panel/v1/' + struct.pack('<I', i)).digest()


def new_row(oqs, scheme, index):
    msg = message(index)
    with oqs.Signature(scheme) as signer:
        pk = signer.generate_keypair()
        sig = signer.sign(msg)
    return pk, msg, sig


def make_corpus(oqs, schemes):
    groups = {}
    for name in NAMES:
        rows = []
        used = 0
        while True:
            row = new_row(oqs, schemes[name], len(rows))
            rows.append(row)
            used += len(disclosure(row))
            if name == FALCON and len(rows) == 5:
                budget = sum(len(disclosure(r)) for r in rows[:4])
                break
            if name != FALCON and used > budget:
                break
        groups[name] = [[part.hex() for part in r] for r in rows]
    return {'format': 1, 'groups': groups}


def loaded_library():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        if len(fields) == 6 and Path(fields[5]).name.startswith('liboqs.so'):
            paths.add(Path(fields[5]).resolve(strict=True))
    require(len(paths) == 1, f'Expected one mapped liboqs shared object, found {paths}')
    return paths.pop()


def compile_loop(directory, library):
    src = directory / 'verify_group.c'
    out = directory / 'verify_group.so'
    src.write_text(NATIVE)
    subprocess.run(['cc', '-O2', '-std=c99', '-fPIC', '-shared', str(src), str(library), '-o', str(out)], check=True)
    driver = ct.CDLL(str(out))
    driver.verify_group.argtypes = [ct.c_void_p, ct.POINTER(Row), ct.c_size_t, ct.c_size_t]
    driver.verify_group.restype = ct.c_int
    return driver


def native_rows(rows):
    buffers = [tuple((U8 * len(x)).from_buffer_copy(x) for x in r) for r in rows]
    array = (Row * len(rows))(*(Row(pk, msg, sig, len(sig)) for pk, msg, sig in buffers))
    return array, buffers


def measure(verify, handle, array, repeats):
    start = time.perf_counter_ns()
    ok = verify(handle, array, len(array), repeats)
    elapsed = time.perf_counter_ns() - start
    require(ok == 1, 'Native verifier rejected a measured signature')
    return elapsed


def run(oqs, corpus, schemes, core):
    require(corpus['format'] == 1 and set(corpus['groups']) == set(NAMES), 'Unexpected corpus format')
    library = loaded_library()
    lib = ct.CDLL(str(library))
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    handles, arrays, keepalive, repeats, result = {}, {}, {}, {}, {}
    try:
        with tempfile.TemporaryDirectory(prefix='disclosure-panel-') as tmp:
            driver = compile_loop(Path(tmp), library)
            for name in NAMES:
                rows = [tuple(bytes.fromhex(x) for x in r) for r in corpus['groups'][name]]
                require(len(rows) >= 2, f'{name} needs a measured row and an overflow row')
                require(len(set(r[0] for r in rows)) == len(rows), f'{name} reused a key')
                handle = lib.OQS_SIG_new(schemes[name].encode('ascii'))
                require(handle, f'Could not open {name}')
                handles[name] = handle
                with oqs.Signature(schemes[name]) as verifier:
                    for i, (pk, msg, sig) in enumerate(rows):
                        require(len(pk) == verifier.details['length_public_key'], 'Wrong public-key length')
                        require(0 < len(sig) <= verifier.details['length_signature'], 'Wrong signature length')
                        require(msg == message(i) and verifier.verify(msg, sig, pk), 'Positive control failed')
                        changed = bytes([msg[0] ^ 1]) + msg[1:]
                        require(not verifier.verify(changed, sig, pk), 'Changed digest accepted')
                        next_key = rows[(i + 1) % len(rows)][0]
                        require(not verifier.verify(msg, sig, next_key), 'Different receiving key accepted')
                sizes = [len(disclosure(r)) for r in rows]
                total = sum(sizes[:-1])
                if name == FALCON:
                    require(len(rows) == 5, 'Falcon reference must have four measured keys')
                    budget = total
                require(total <= budget < total + sizes[-1], f'{name} corpus does not bracket the budget')
                arrays[name], keepalive[name] = native_rows(rows[:-1])
                warm = measure(driver.verify_group, handle, arrays[name], 1)
                repeats[name] = min(256, max(1, (5_000_000 + warm - 1) // max(1, warm)))
                result[name] = {'measured_keys': len(rows) - 1, 'group_field_bytes': total,
                                'unused_bytes': budget - total, 'next_disclosure_bytes': sizes[-1],
                                'public_key_bytes': sorted(set(len(r[0]) for r in rows)),
                                'signature_bytes': sorted(set(len(r[2]) for r in rows)),
                                'repeats_per_timing': repeats[name], 'elapsed_ns': []}
            orders = list(itertools.permutations(NAMES))
            for order in orders:
                for name in order:
                    elapsed = measure(driver.verify_group, handles[name], arrays[name], repeats[name])
                    result[name]['elapsed_ns'].append(elapsed)
            for name in NAMES:
                group_times = [t / repeats[name] for t in result[name]['elapsed_ns']]
                ratios = [t / (f / repeats[FALCON]) for t, f in zip(group_times, result[FALCON]['elapsed_ns'])]
                result[name]['median_group_verify_ms'] = statistics.median(group_times) / 1e6
                result[name]['median_ms_per_disclosure'] = statistics.median(group_times) / (1e6 * result[name]['measured_keys'])
                result[name]['paired_group_time_over_falcon'] = ratios
            canonical = json.dumps(corpus, sort_keys=True, separators=(',', ':')).encode()
            print(json.dumps({'status': 'PASS', 'core': core, 'arch': platform.machine(),
                              'liboqs_sha256': hashlib.sha256(library.read_bytes()).hexdigest(),
                              'public_corpus_sha256': hashlib.sha256(canonical).hexdigest(),
                              'budget_field_bytes': budget, 'schemes': schemes, 'orders': orders, 'results': result,
                              'scope': 'Warm repeated verification of a fixed group of distinct keys on one host core. Largest fitting prefix in corpus order. Field bytes exclude script and transaction framing. No consensus work charge inferred.'}, sort_keys=True))
    finally:
        for handle in handles.values():
            lib.OQS_SIG_free(handle)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    files = parser.add_mutually_exclusive_group()
    files.add_argument('--save', type=Path)
    files.add_argument('--replay', type=Path)
    args = parser.parse_args()
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    os.environ['OMP_NUM_THREADS'] = '1'
    import oqs
    enabled = {name.casefold(): name for name in oqs.get_enabled_sig_mechanisms()}
    missing = [name for name in NAMES if name.casefold() not in enabled]
    require(not missing, f'Required algorithms absent from installed liboqs: {missing}')
    schemes = {name: enabled[name.casefold()] for name in NAMES}
    corpus = json.loads(args.replay.read_text()) if args.replay else make_corpus(oqs, schemes)
    if args.save:
        with args.save.open('x') as out:
            json.dump(corpus, out, separators=(',', ':'))
    run(oqs, corpus, schemes, core)


if __name__ == '__main__':
    main()
