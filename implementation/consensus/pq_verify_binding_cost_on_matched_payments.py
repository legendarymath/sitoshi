"""Compare verification interfaces on matched, valid payment-digest fixtures."""
import ctypes as C
import ctypes.util
import hashlib
import importlib
import itertools
import json
import os
import platform
import random
import shlex
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from contextlib import ExitStack
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / 'benchmarks/pq_verify_binding_cost_on_matched_payments.json'
COUNT = 64
ROUNDS = 12
SEED = 2128
PATHS = ('binding', 'ctypes', 'native')
TAG = {'FA': ('Falcon-padded-512',), 'ML': ('ML-DSA-44',),
       'SLH': ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SLH-DSA-pure-SHA2-128s')}
SIZES = {'FA': (897, 666), 'ML': (1312, 2420), 'SLH': (32, 7856)}
PTR = C.c_void_p
SIZE = C.c_size_t
VERIFY = C.CFUNCTYPE(C.c_int, PTR, PTR, SIZE, PTR, SIZE, PTR)

C_SOURCE = r'''#include <stddef.h>
#include <stdint.h>
#include <oqs/sig.h>
struct row {
    const uint8_t *message;
    size_t message_size;
    const uint8_t *signature;
    size_t signature_size;
    const uint8_t *public_key;
};
size_t count_valid(__typeof__(&OQS_SIG_verify) verify, const OQS_SIG *scheme,
                   const struct row *rows, size_t count) {
    size_t valid = 0;
    for (size_t i = 0; i < count; ++i) {
        const struct row *r = &rows[i];
        valid += verify(scheme, r->message, r->message_size, r->signature,
                        r->signature_size, r->public_key) == OQS_SUCCESS;
    }
    return valid;
}
'''


class Row(C.Structure):
    _fields_ = [('message', PTR), ('message_size', SIZE), ('signature', PTR),
                ('signature_size', SIZE), ('public_key', PTR)]


def require(ok, error):
    if not ok:
        raise RuntimeError(error)


def bound_library():
    # Inspect the binding after creating its verifier objects. Keep the CDLL alive.
    module = importlib.import_module(oqs.Signature.__module__)
    accessor = getattr(module, 'native', None)
    candidates = [accessor()] if callable(accessor) and not isinstance(accessor, C.CDLL) else []
    candidates.extend(vars(module).values())
    libs = {x._handle: x for x in candidates if isinstance(x, C.CDLL)
            and all(hasattr(x, n) for n in ('OQS_SIG_verify', 'OQS_SIG_new', 'OQS_SIG_free'))}
    require(len(libs) == 1, f'{module.__name__} exposed {len(libs)} distinct liboqs handles')
    return next(iter(libs.values()))


def function_image(lib, address):
    class Info(C.Structure):
        _fields_ = [('filename', C.c_char_p), ('base', PTR), ('symbol', C.c_char_p), ('entry', PTR)]
    loader = C.CDLL(ctypes.util.find_library('dl') or None)
    if hasattr(loader, 'dladdr'):
        loader.dladdr.argtypes = [PTR, C.POINTER(Info)]
        loader.dladdr.restype = C.c_int
        info = Info()
        if loader.dladdr(address, C.byref(info)) and info.filename:
            return os.fsdecode(info.filename)
    return str(lib._name)


def build_loop(tmp, image):
    src, so = tmp / 'batch.c', tmp / 'batch.so'
    src.write_text(C_SOURCE, encoding='utf-8')
    cc = shlex.split(os.environ.get('CC') or 'cc')
    flags = []
    if shutil.which('pkg-config'):
        for pkg in ('liboqs', 'oqs'):
            p = subprocess.run(['pkg-config', '--cflags', pkg], text=True, capture_output=True)
            if p.returncode == 0:
                flags.extend(shlex.split(p.stdout))
                break
    prefixes = list(Path(image).resolve().parents) if Path(image).is_file() else []
    if os.environ.get('OQS_INSTALL_PATH'):
        prefixes.append(Path(os.environ['OQS_INSTALL_PATH']))
    for prefix in prefixes:
        if (prefix / 'include/oqs/sig.h').is_file():
            flags.append('-I' + str(prefix / 'include'))
    subprocess.run([*cc, '-std=gnu11', '-O2', '-fPIC', '-shared', *flags, str(src), '-o', str(so)], check=True)
    helper = C.CDLL(str(so))
    helper.count_valid.argtypes = [VERIFY, PTR, C.POINTER(Row), SIZE]
    helper.count_valid.restype = SIZE
    return helper


def scheme_names():
    normalize = lambda name: ''.join(c for c in name.upper() if c.isalnum())
    available = {normalize(n): n for n in oqs.get_enabled_sig_mechanisms()}
    names = {}
    for tag, aliases in TAG.items():
        for alias in aliases:
            if normalize(alias) in available:
                names[tag] = available[normalize(alias)]
                break
        require(tag in names, f'No enabled stock implementation for {aliases}')
    return names


def payment_digest(i):
    # Double SHA-256 of an unsigned, one-input, one-output synthetic payment.
    # This is a fixed-width message fixture, not a Bitcoin signature hash.
    digest = lambda data: hashlib.sha256(data).digest()
    index = struct.pack('<I', i)
    prevout = digest(b'bench-prevout' + index) + index
    destination = b'\x51\x20' + digest(b'bench-recipient' + index)
    tx = (struct.pack('<I', 2) + b'\x01' + prevout + b'\x00\xfd\xff\xff\xff\x01'
          + struct.pack('<Q', 10000 + i) + bytes([len(destination)]) + destination + bytes(4))
    return digest(digest(tx))


class Fixture:
    def __init__(self, message, signature, public_key):
        self.py_args = (message, signature, public_key)
        self.buffers = tuple(C.create_string_buffer(x) for x in self.py_args)
        msg, sig, pk = map(C.addressof, self.buffers)
        self.raw_args = (msg, len(message), sig, len(signature), pk)
        self.row = Row(*self.raw_args)


def make_fixtures(name, tag):
    valid, changed = [], []
    fingerprint = hashlib.sha256()
    for i in range(COUNT):
        message = payment_digest(i)
        with oqs.Signature(name) as signer:
            pk = bytes(signer.generate_keypair())
            sig = bytes(signer.sign(message))
        require((len(pk), len(sig)) == SIZES[tag], f'Unexpected public-key or signature length for {name}')
        valid.append(Fixture(message, sig, pk))
        changed.append(Fixture(payment_digest(i + COUNT), sig, pk))
        fingerprint.update(message + pk + sig)
    require(len({item.py_args[2] for item in valid}) == COUNT, 'Repeated public key')
    return valid, changed, fingerprint.hexdigest()


def prepare_calls(fixtures, ids, binding, handle, verify, batch):
    py_args = [fixtures[i].py_args for i in ids]
    raw_args = [(handle, *fixtures[i].raw_args) for i in ids]
    rows = (Row * len(ids))(*(fixtures[i].row for i in ids))
    check = binding.verify
    return {'binding': lambda: sum(check(*args) for args in py_args),
            'ctypes': lambda: sum(verify(*args) == 0 for args in raw_args),
            'native': lambda: batch(verify, handle, rows, len(rows))}


def balanced_orders(items, rng):
    permutations = list(itertools.permutations(items))
    require(ROUNDS % len(permutations) == 0, 'Unbalanced round design')
    schedule = permutations * (ROUNDS // len(permutations))
    rng.shuffle(schedule)
    return schedule


def summarize(rounds):
    med = statistics.median
    def series(tag, path):
        return [r['thread_cpu_ns'][tag][path] for r in rounds]
    def paired(a, b):
        return med(x / y for x, y in zip(a, b, strict=True))
    ratios = {p: [x / y for x, y in zip(series('SLH', p), series('FA', p), strict=True)] for p in PATHS}
    return {'median_ns_per_check': {s: {p: med(series(s, p)) / COUNT for p in PATHS} for s in TAG},
            'median_paired_slh_over_falcon': {p: med(ratios[p]) for p in PATHS},
            'median_paired_binding_over_native': {s: paired(series(s, 'binding'), series(s, 'native')) for s in TAG},
            'median_paired_binding_minus_native_ns_per_check': {
                s: med((x - y) / COUNT for x, y in zip(series(s, 'binding'), series(s, 'native'), strict=True)) for s in TAG},
            'median_paired_change_in_slh_over_falcon_binding_div_native': paired(ratios['binding'], ratios['native'])}


def measure(tmp, stack):
    names = scheme_names()
    bindings = {s: stack.enter_context(oqs.Signature(n)) for s, n in names.items()}
    lib = bound_library()
    address = C.cast(lib.OQS_SIG_verify, PTR).value
    require(bool(address), 'Missing OQS_SIG_verify entry point')
    verify = VERIFY(address)
    image = function_image(lib, address)
    helper = build_loop(tmp, image)
    # Private ctypes prototypes leave the binding's own function declarations intact.
    new = C.CFUNCTYPE(PTR, C.c_char_p)(C.cast(lib.OQS_SIG_new, PTR).value)
    free = C.CFUNCTYPE(None, PTR)(C.cast(lib.OQS_SIG_free, PTR).value)
    version = C.CFUNCTYPE(C.c_char_p)(C.cast(lib.OQS_version, PTR).value)().decode()
    affinity = sorted(os.sched_getaffinity(0))
    cpu = affinity[0]
    os.sched_setaffinity(0, {cpu})
    stack.callback(os.sched_setaffinity, 0, set(affinity))
    handles, panels, fingerprints = {}, {}, {}
    for tag, name in names.items():
        h = new(name.encode())
        require(bool(h), f'OQS_SIG_new failed for {name}')
        stack.callback(free, h)
        handles[tag] = h
        valid, changed, fingerprints[tag] = make_fixtures(name, tag)
        panels[tag] = valid
        for fixtures, expected in ((changed, 0), (valid, COUNT)):
            calls = prepare_calls(fixtures, range(COUNT), bindings[tag], h, verify, helper.count_valid)
            for path, call in calls.items():
                require(call() == expected, f'{tag}/{path} failed control with expected count {expected}')
    rng = random.Random(SEED)
    scheme_order = balanced_orders(TAG, rng)
    path_order = {s: balanced_orders(PATHS, rng) for s in TAG}
    rounds = []
    for r, tags in enumerate(scheme_order):
        ids = list(range(COUNT))
        rng.shuffle(ids)
        sample = {'round': r, 'scheme_order': tags, 'fixture_order': ids,
                  'path_order': {s: path_order[s][r] for s in tags}, 'thread_cpu_ns': {}}
        for s in tags:
            calls = prepare_calls(panels[s], ids, bindings[s], handles[s], verify, helper.count_valid)
            times = sample['thread_cpu_ns'][s] = {}
            for p in path_order[s][r]:
                call = calls[p]
                begin = time.thread_time_ns()
                count = call()
                elapsed = time.thread_time_ns() - begin
                require(count == COUNT and elapsed > 0, f'Invalid timed batch {r}/{s}/{p}')
                times[p] = elapsed
        rounds.append(sample)
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity changed during benchmark')
    return {'status': 'PASS', 'schema_version': 1, 'schemes': names, 'count_per_batch': COUNT,
            'schedule_seed': SEED, 'rounds': rounds, 'summary': summarize(rounds),
            'controls_per_scheme_per_path': {'accepted_valid': COUNT, 'rejected_changed_message': COUNT},
            'fixtures_sha256': fingerprints, 'liboqs_version': version, 'liboqs_image': image,
            'liboqs_image_sha256': hashlib.sha256(Path(image).read_bytes()).hexdigest() if Path(image).is_file() else None,
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'cpu': cpu, 'machine': platform.machine(), 'kernel': platform.release(), 'python': sys.version,
            'clock': 'CLOCK_THREAD_CPUTIME_ID via time.thread_time_ns',
            'scope': 'Warm repeated verification of synthetic 32-byte payment digests on one pinned logical CPU. Binding includes its normal marshalling. ctypes and native use prebuilt buffers. The paired differences include loop and call overhead. Sibling load is uncontrolled. No block validation or charge inference.'}


def main():
    with tempfile.TemporaryDirectory() as tmp, ExitStack() as stack:
        result = measure(Path(tmp), stack)
    OUTPUT.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.NamedTemporaryFile(dir=OUTPUT.parent, delete=False) as out:
        tmpfile = Path(out.name)
    try:
        data = (json.dumps(result, indent=2, allow_nan=False) + '\n').encode()
        tmpfile.write_bytes(data)
        saved = json.loads(tmpfile.read_bytes())
        require(len(saved['rounds']) == ROUNDS and summarize(saved['rounds']) == saved['summary'], 'Dataset replay failed')
        os.replace(tmpfile, OUTPUT)
    finally:
        tmpfile.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': OUTPUT.relative_to(ROOT).as_posix(),
                      'sha256': hashlib.sha256(data).hexdigest(), **saved['summary']}, sort_keys=True))


if __name__ == '__main__':
    main()
