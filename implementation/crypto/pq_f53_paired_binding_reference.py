"""Compare F53's mixed and native PQ block references on the same signed corpus."""
import ctypes as ct
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import shlex
import shutil
import statistics
import subprocess
import tempfile
import time

import oqs


CASES = {
    'ml': (('ML-DSA-44',), 1024),
    'falcon': (('Falcon-padded-512',), 2306),
    'slh': (('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'), 496),
}
POOL = 32
HISTORICAL_CUTOFF_NS = 198_920_000

# The native loop uses the verification function from the already-loaded DSO.
# Its type comes from the installed liboqs header. The helper never loads a
# second implementation or guesses the layout of OQS_SIG.
C_SOURCE = r'''
#include <stddef.h>
#include <stdint.h>
#include <oqs/oqs.h>

struct record {
    const uint8_t *message;
    const uint8_t *signature;
    const uint8_t *public_key;
    size_t message_len;
    size_t signature_len;
};

size_t count_valid(__typeof__(&OQS_SIG_verify) verify_one,
                   const OQS_SIG *algorithm, const struct record *records,
                   size_t count) {
    size_t valid = 0;
    for (size_t i = 0; i < count; ++i) {
        const struct record *r = records + i;
        OQS_STATUS status = verify_one(algorithm, r->message, r->message_len,
                                       r->signature, r->signature_len,
                                       r->public_key);
        valid += status == OQS_SUCCESS;
    }
    return valid;
}
'''


class Record(ct.Structure):
    _fields_ = [('message', ct.c_char_p), ('signature', ct.c_char_p),
                ('public_key', ct.c_char_p), ('message_len', ct.c_size_t),
                ('signature_len', ct.c_size_t)]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def loaded_oqs_path():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and 'x' in fields[1]:
            path = Path(fields[5])
            if path.name == 'liboqs.so' or path.name.startswith('liboqs.so.'):
                paths.add(path.resolve())
    require(len(paths) == 1, f'Expected exactly one mapped liboqs DSO, found {paths}')
    return paths.pop()


def build_loop(directory, library_path):
    source = directory / 'verify_loop.c'
    output = directory / 'verify_loop.so'
    source.write_text(C_SOURCE)
    flags = ['-I' + str(library_path.parent.parent / 'include')]
    if os.environ.get('OQS_INSTALL_PATH'):
        flags.append('-I' + str(Path(os.environ['OQS_INSTALL_PATH']) / 'include'))
    if shutil.which('pkg-config'):
        pc = subprocess.run(['pkg-config', '--cflags', 'liboqs'], capture_output=True, text=True)
        if pc.returncode == 0:
            flags.extend(shlex.split(pc.stdout))
    subprocess.run(['cc', '-std=gnu11', '-O2', '-fPIC', '-shared', *flags,
                    str(source), '-o', str(output)], check=True)
    loop = ct.CDLL(str(output)).count_valid
    loop.argtypes = [ct.c_void_p, ct.c_void_p, ct.POINTER(Record), ct.c_size_t]
    loop.restype = ct.c_size_t
    return loop


def normal_name(name):
    return ''.join(ch for ch in name.upper() if ch.isalnum())


def select_algorithm(aliases, enabled):
    for alias in aliases:
        if normal_name(alias) in enabled:
            return enabled[normal_name(alias)]
    raise RuntimeError(f'Required stock algorithm missing: {aliases}')


def make_corpus(name):
    corpus = []
    for index in range(POOL):
        message = hashlib.sha256(b'Sitoshi/F53/binding-reference/' + name.encode()
                                 + index.to_bytes(4, 'big')).digest()
        with oqs.Signature(name) as signer:
            public_key = bytes(signer.generate_keypair())
            signature = bytes(signer.sign(message))
        corpus.append((message, signature, public_key))
    require(len({row[2] for row in corpus}) == POOL, 'Duplicate public key in corpus')
    return corpus


def native_records(rows):
    return (Record * len(rows))(*(Record(m, s, p, len(m), len(s)) for m, s, p in rows))


class Panel:
    def __init__(self, name, count, lib, loop, stack):
        self.name = name
        self.binding = stack.enter_context(oqs.Signature(name))
        self.ctx = lib.OQS_SIG_new(name.encode())
        require(self.ctx, f'OQS_SIG_new failed for {name}')
        stack.callback(lib.OQS_SIG_free, self.ctx)
        self.verify_ptr = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
        self.loop = loop
        corpus = make_corpus(name)
        self.rows = tuple(corpus[i % POOL] for i in range(count))
        self.records = native_records(self.rows)
        self.corpus_hash = hashlib.sha256(b''.join(hashlib.sha256(x).digest()
                                        for row in corpus for x in row)).hexdigest()
        self.lengths = sorted({(len(p), len(s)) for _, s, p in corpus})
        # Check both consumers on the same mixed-validity sequence. This catches
        # a native return-code inversion and a loop that stops on first failure.
        m, s, p = corpus[0]
        changed = bytes([m[0] ^ 1]) + m[1:]
        controls = [(changed, s, p), corpus[1], corpus[2]]
        control_records = native_records(controls)
        require([bool(self.binding.verify(*r)) for r in controls] == [False, True, True],
                f'Binding controls failed for {name}')
        for n, expected in enumerate((0, 0, 1, 2)):
            require(self.loop(self.verify_ptr, self.ctx, control_records, n) == expected,
                    f'Native prefix control failed for {name} at {n}')
        self.measure('native')
        self.measure('binding')

    def measure(self, path):
        start = time.thread_time_ns()
        if path == 'native':
            valid = self.loop(self.verify_ptr, self.ctx, self.records, len(self.rows))
        else:
            verify = self.binding.verify
            valid = sum(verify(message, sig, key) for message, sig, key in self.rows)
        elapsed = time.thread_time_ns() - start
        require(valid == len(self.rows) and elapsed > 0, f'Invalid timed run: {self.name} {path}')
        return elapsed


def main():
    from contextlib import ExitStack
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    enabled = {normal_name(n): n for n in oqs.get_enabled_sig_mechanisms()}
    libpath = loaded_oqs_path()
    lib = ct.CDLL(str(libpath))
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ct.c_char_p
    trials = []
    with tempfile.TemporaryDirectory() as tmp, ExitStack() as stack:
        loop = build_loop(Path(tmp), libpath)
        panels = {k: Panel(select_algorithm(aliases, enabled), count, lib, loop, stack)
                  for k, (aliases, count) in CASES.items()}
        for trial, order in enumerate(itertools.permutations(CASES)):
            times = {}
            for key in order:
                paths = ('native', 'binding') if trial % 2 == 0 else ('binding', 'native')
                times[key] = {p: panels[key].measure(p) for p in paths}
            native = {k: times[k]['native'] for k in CASES}
            mixed = {k: times[k]['native' if k == 'ml' else 'binding'] for k in CASES}
            native_ref, mixed_ref = max(native.values()), max(mixed.values())
            trials.append({'trial': trial, 'algorithm_order': order, 'path_order': paths,
                           'thread_cpu_ns': times, 'native_ref_ns': native_ref,
                           'mixed_ref_ns': mixed_ref, 'mixed_minus_native_ns': mixed_ref - native_ref,
                           'native_slowest': max(native, key=native.get),
                           'mixed_slowest': max(mixed, key=mixed.get),
                           'native_below_historical_cutoff': native_ref < HISTORICAL_CUTOFF_NS,
                           'mixed_below_historical_cutoff': mixed_ref < HISTORICAL_CUTOFF_NS})
        fixtures = {k: {'algorithm': p.name, 'checks': len(p.rows), 'keys': POOL,
                        'pk_sig_byte_lengths': p.lengths, 'corpus_sha256': p.corpus_hash}
                    for k, p in panels.items()}
    medians = {k: statistics.median(t[k] for t in trials)
               for k in ('native_ref_ns', 'mixed_ref_ns', 'mixed_minus_native_ns')}
    crossings = sum(t['native_below_historical_cutoff'] != t['mixed_below_historical_cutoff']
                    for t in trials)
    print(json.dumps({'status': 'PASS', 'cpu': cpu, 'machine': platform.machine(),
                      'kernel': platform.release(), 'liboqs_version': lib.OQS_version().decode(),
                      'liboqs_path': str(libpath), 'fixtures': fixtures, 'trials': trials,
                      'medians': medians, 'historical_cutoff_ns': HISTORICAL_CUTOFF_NS,
                      'trials_with_different_cutoff_classifications': crossings,
                      'scope': 'Warm repeated corpus of independently keyed synthetic digests on one Linux core. Binding time includes argument conversion and Python iteration. Each reference is the maximum of three PQ block times in that trial. The cutoff comes from the earlier Core claim timing. Full recovery, legacy block work, consumer hardware and same-run claim coverage are outside this measurement.'},
                     sort_keys=True))


if __name__ == '__main__':
    main()
