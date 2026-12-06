"""Replay Falcon signature bytes across two liboqs releases using public fixtures."""
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile

OLD = '0.14.0'
CURRENT = '0.18.0-dev'
PIN = '94b421ebb82405c843dba4e9aa521a56ee5a333d'
FORMATS = ('Falcon-512', 'Falcon-padded-512')
FIXTURES = 16
SHIM = '''#include <oqs/oqs.h>
const char *fixture_version(void) { return OQS_version(); }
void fixture_sizes(const OQS_SIG *s, size_t *pk, size_t *sk, size_t *sig) {
    *pk = s->length_public_key;
    *sk = s->length_secret_key;
    *sig = s->length_signature;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


class Library:
    def __init__(self, shim, expected):
        self.lib = ct.CDLL(shim)
        p, n = ct.c_void_p, ct.c_size_t
        self.random_fn = ct.CFUNCTYPE(None, p, n)
        signatures = {
            'fixture_version': (ct.c_char_p, []),
            'fixture_sizes': (None, [p] + [ct.POINTER(n)] * 3),
            'OQS_init': (None, []),
            'OQS_SIG_new': (p, [ct.c_char_p]),
            'OQS_SIG_free': (None, [p]),
            'OQS_randombytes_custom_algorithm': (None, [self.random_fn]),
            'OQS_SIG_keypair': (ct.c_int, [p, p, p]),
            'OQS_SIG_sign': (ct.c_int, [p, p, ct.POINTER(n), p, n, p]),
            'OQS_SIG_verify': (ct.c_int, [p, p, n, p, n, p]),
        }
        for name, (result, args) in signatures.items():
            fn = getattr(self.lib, name)
            fn.restype, fn.argtypes = result, args
        self.lib.OQS_init()
        actual = self.lib.fixture_version().decode()
        require(actual == expected, f'expected liboqs {expected}, loaded {actual}')
        self.methods = {}
        self.sizes = {}
        for name in FORMATS:
            handle = self.lib.OQS_SIG_new(name.encode())
            require(handle, f'{name} unavailable on {actual}')
            sizes = [n(), n(), n()]
            self.lib.fixture_sizes(handle, *(ct.byref(x) for x in sizes))
            self.methods[name] = handle
            self.sizes[name] = tuple(x.value for x in sizes)
        require(self.sizes[FORMATS[0]][:2] == self.sizes[FORMATS[1]][:2], 'key sizes differ between formats')

    def fixture_rng(self, label):
        # Public deterministic randomness for reproducible test keys and signatures.
        index = 0
        def fill(destination, size):
            nonlocal index
            stream = hashlib.shake_256(b'Sitoshi/Falcon/interop/v1\x00' + label + struct.pack('>Q', index))
            ct.memmove(destination, stream.digest(size), size)
            index += 1
        callback = self.random_fn(fill)
        self.lib.OQS_randombytes_custom_algorithm(callback)
        self.callback = callback

    def close(self):
        for method in self.methods.values():
            self.lib.OQS_SIG_free(method)


def make_panel(api, version):
    panel = []
    pk_size, sk_size, _ = api.sizes[FORMATS[0]]
    for i in range(FIXTURES):
        label = f'{version}/{i}/'.encode()
        msg = hashlib.sha256(b'public payment digest/' + label).digest()
        pk, sk = ct.create_string_buffer(pk_size), ct.create_string_buffer(sk_size)
        api.fixture_rng(label + b'key')
        require(api.lib.OQS_SIG_keypair(api.methods[FORMATS[0]], pk, sk) == 0, 'fixture keygen failed')
        for name in FORMATS:
            api.fixture_rng(label + name.encode())
            sig = ct.create_string_buffer(api.sizes[name][2])
            length = ct.c_size_t()
            rc = api.lib.OQS_SIG_sign(api.methods[name], sig, ct.byref(length), msg, len(msg), sk)
            require(rc == 0 and 0 < length.value <= len(sig), 'fixture signing failed')
            panel.append(dict(source=version, fixture=i, encoder=name, pk=pk.raw.hex(), msg=msg.hex(), sig=sig.raw[:length.value].hex()))
        ct.memset(sk, 0, sk_size)
    return panel


def check_panel(api, panel):
    keys = {(r['source'], r['fixture']): bytes.fromhex(r['pk']) for r in panel}
    results = []
    for row in panel:
        msg, sig, pk = (bytes.fromhex(row[k]) for k in ('msg', 'sig', 'pk'))
        other = keys[row['source'], (row['fixture'] + 1) % FIXTURES]
        changed = bytes([msg[0] ^ 1]) + msg[1:]
        require(other != pk, 'wrong-key control repeated the enrolled key')
        for name in FORMATS:
            require(len(pk) == len(other) == api.sizes[name][0], 'public-key framing mismatch')
            method = api.methods[name]
            def accepts(message, key):
                return api.lib.OQS_SIG_verify(method, message, len(message), sig, len(sig), key) == 0
            good = accepts(msg, pk)
            bad_message = accepts(changed, pk)
            bad_key = accepts(msg, other)
            require(not bad_message and not bad_key, f'negative control accepted: {row["source"]}/{row["fixture"]}/{name}')
            results.append(good)
    return results


def worker():
    mode, shim, version = sys.argv[2:5]
    api = Library(shim, version)
    try:
        value = make_panel(api, version) if mode == 'make' else check_panel(api, json.load(sys.stdin))
        print(json.dumps(value))
    finally:
        api.close()


def run_command(args):
    subprocess.run(args, check=True, stdout=sys.stderr)


def build_shim(folder, flags, name):
    path = folder / (name + '.so')
    run_command(['cc', '-O2', '-shared', '-fPIC', str(folder / 'sizes.c'), '-o', str(path), *flags])
    return str(path)


def old_release(folder):
    source, build = folder / 'source', folder / 'build'
    run_command(['git', 'init', '-q', str(source)])
    run_command(['git', '-C', str(source), 'fetch', '-q', '--depth=1', 'https://github.com/open-quantum-safe/liboqs.git', PIN])
    run_command(['git', '-C', str(source), 'checkout', '-q', '--detach', 'FETCH_HEAD'])
    commit = subprocess.check_output(['git', '-C', str(source), 'rev-parse', 'HEAD'], text=True).strip()
    require(commit == PIN, 'reference commit mismatch')
    run_command(['cmake', '-S', str(source), '-B', str(build), '-DCMAKE_BUILD_TYPE=Release', '-DBUILD_SHARED_LIBS=ON', '-DOQS_BUILD_ONLY_LIB=ON', '-DOQS_MINIMAL_BUILD=SIG_falcon_512;SIG_falcon_padded_512'])
    run_command(['cmake', '--build', str(build), '--target', 'oqs', '--parallel', '8'])
    libraries = list(build.rglob('liboqs.so'))
    require(len(libraries) == 1, 'expected one reference shared library')
    libdir = str(libraries[0].parent)
    flags = ['-I' + str(build / 'include'), '-L' + libdir, '-Wl,-rpath,' + libdir, '-loqs']
    return build_shim(folder, flags, 'old'), libdir


def invoke(target, version, mode, panel=None):
    shim, libdir = target
    env = os.environ.copy()
    if libdir:
        env['LD_LIBRARY_PATH'] = os.pathsep.join(filter(None, [libdir, env.get('LD_LIBRARY_PATH')]))
    output = subprocess.check_output([sys.executable, str(Path(__file__).resolve()), '--worker', mode, shim, version], env=env, input=json.dumps(panel), text=True)
    return json.loads(output)


def witness_item(sig):
    length = len(sig)
    require(0 < length <= 65535, 'signature outside fixture framing range')
    prefix = bytes([length]) if length < 253 else b'\xfd' + struct.pack('<H', length)
    return prefix + sig


def main():
    with tempfile.TemporaryDirectory(prefix='falcon-wire-') as work:
        folder = Path(work)
        (folder / 'sizes.c').write_text(SHIM)
        flags, directory = ['-loqs'], None
        if shutil.which('pkg-config') and subprocess.run(['pkg-config', '--exists', 'liboqs']).returncode == 0:
            flags = shlex.split(subprocess.check_output(['pkg-config', '--cflags', '--libs', 'liboqs'], text=True))
            directory = subprocess.check_output(['pkg-config', '--variable=libdir', 'liboqs'], text=True).strip()
        current = (build_shim(folder, flags, 'installed'), directory)
        current_rows = invoke(current, CURRENT, 'make')
        old = old_release(folder)
        panel = invoke(old, OLD, 'make') + current_rows
        expected = {(v, i, f) for v in (OLD, CURRENT) for i in range(FIXTURES) for f in FORMATS}
        require(len(panel) == len(expected) and {(r['source'], r['fixture'], r['encoder']) for r in panel} == expected, 'incomplete fixture panel')
        targets = {OLD: old, CURRENT: current}
        checked = {v: invoke(target, v, 'check', panel) for v, target in targets.items()}
        require(all(len(results) == len(panel) * len(FORMATS) for results in checked.values()), 'incomplete decoder results')
        cells, lengths, differences = {}, {}, []
        diagonal_ok = True
        for i, row in enumerate(panel):
            source, encoder = row['source'], row['encoder']
            item = witness_item(bytes.fromhex(row['sig']))
            lengths.setdefault((source, encoder), []).append(len(item))
            for j, decoder in enumerate(FORMATS):
                position = i * len(FORMATS) + j
                baseline = checked[source][position]
                if encoder == decoder:
                    require(baseline, f'producer failed to verify its own {encoder} fixture')
                for version, results in checked.items():
                    accepted = results[position]
                    cell = cells.setdefault((source, encoder, version, decoder), [0, 0])
                    cell[0] += int(accepted)
                    cell[1] += 1
                    if version != source and accepted != baseline:
                        differences.append([source, row['fixture'], encoder, version, decoder, baseline, accepted])
                    if encoder == decoder and not accepted:
                        diagonal_ok = False
        report = {'measurement_complete': True, 'source_commit_0_14_0': PIN, 'releases': list(targets), 'public_corpus_sha256': hashlib.sha256(json.dumps(panel, sort_keys=True, separators=(',', ':')).encode()).hexdigest(), 'signatures': len(panel), 'negative_checks_passed': 2 * sum(map(len, checked.values())), 'same_format_cross_release_all_accepted': diagonal_ok, 'decoder_decisions_differing_from_source_release': differences, 'cells': [dict(source=s, encoder=e, verifier=v, decoder=d, accepted=a, tested=t) for (s,e,v,d),(a,t) in cells.items()], 'signature_item_bytes': [dict(source=s, encoder=e, minimum=min(ns), median=statistics.median(ns), maximum=max(ns), total=sum(ns)) for (s,e),ns in lengths.items()], 'scope': 'Synthetic public fixtures. Each witness item contains a CompactSize prefix and the emitted signature. Transaction framing, any sighash selector, device leakage and FN-DSA conformance are outside this replay.'}
        print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    if sys.argv[1:2] == ['--worker']:
        worker()
    else:
        main()
