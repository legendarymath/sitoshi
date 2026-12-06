"""Replay public Falcon-padded-512 backups across two real liboqs releases.

Run from the repository root. SITOSHI_LIBOQS_GIT may name a local clone
containing the historical tag. SITOSHI_CURRENT_LIBOQS may name the installed
shared library. Workers load one version per process. All seeds are public
benchmark fixtures. The seed expander below is part of the fixture format.
"""
import base64
import ctypes as ct
import ctypes.util
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import tempfile
import time

TAG = '0.12.0'
METHOD = b'Falcon-padded-512'
COUNT = 16
TRIALS = 12
PK, SK, SIG = 897, 1281, 666
OUT = Path('benchmarks/falcon_padded_archive_version_replay.json')
SCRIPT = Path(__file__).resolve()
PTR, SIZE = ct.c_void_p, ct.c_size_t
RNG = ct.CFUNCTYPE(None, PTR, SIZE)


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def enc(value):
    return base64.b64encode(value).decode('ascii')


def dec(value):
    return base64.b64decode(value, validate=True)


def digest(value):
    return hashlib.sha256(value).hexdigest()


def fixture(i):
    return hashlib.sha256(b'Sitoshi public Falcon backup v1/' + i.to_bytes(4, 'big')).digest()


def payment(seed, fresh):
    label = b'restored payment/' if fresh else b'enrolled payment/'
    return hashlib.sha256(label + seed).digest()


class Falcon:
    def __init__(self, library):
        self.lib = ct.CDLL(library)
        def bind(name, result, *args):
            fn = getattr(self.lib, name)
            fn.restype = result
            fn.argtypes = list(args)
            return fn
        bind('OQS_init', None)()
        self.version = bind('OQS_version', ct.c_char_p)().decode()
        self.ctx = bind('OQS_SIG_new', PTR, ct.c_char_p)(METHOD)
        require(self.ctx, 'Falcon-padded-512 unavailable in ' + self.version)
        self.free = bind('OQS_SIG_free', None, PTR)
        self.keypair = bind('OQS_SIG_keypair', ct.c_int, PTR, PTR, PTR)
        self.sign_fn = bind('OQS_SIG_sign', ct.c_int, PTR, PTR, ct.POINTER(SIZE), PTR, SIZE, PTR)
        self.verify_fn = bind('OQS_SIG_verify', ct.c_int, PTR, PTR, SIZE, PTR, SIZE, PTR)
        self.custom = bind('OQS_randombytes_custom_algorithm', None, RNG)
        self.system = bind('OQS_randombytes_switch_algorithm', ct.c_int, ct.c_char_p)
        mapped = {Path(line.split(None, 5)[-1].strip()).resolve() for line in Path('/proc/self/maps').read_text().splitlines() if '/liboqs.so' in line}
        require(len(mapped) == 1, 'expected one mapped liboqs shared object')
        self.binary_sha256 = digest(mapped.pop().read_bytes())

    def from_seed(self, seed):
        pk, sk = ct.create_string_buffer(PK), ct.create_string_buffer(SK)
        xof = hashlib.shake_256(b'Sitoshi Falcon keygen stream v1/' + seed)
        offset = 0
        requests = []
        @RNG
        def fill(dst, size):
            nonlocal offset
            end = offset + size
            ct.memmove(dst, xof.digest(end)[offset:end], size)
            offset = end
            requests.append(size)
        self.custom(fill)
        try:
            require(self.keypair(self.ctx, pk, sk) == 0, 'key generation failed')
        finally:
            require(self.system(b'system') == 0, 'failed to restore system RNG')
        require(offset > 0, 'key generation bypassed fixture RNG')
        return pk.raw, sk.raw, requests

    def sign(self, sk, msg):
        require(len(sk) == SK, 'bad fixture secret-key length')
        buf, length = ct.create_string_buffer(SIG), SIZE()
        if self.sign_fn(self.ctx, buf, ct.byref(length), msg, len(msg), sk) != 0:
            return None
        require(length.value == SIG, 'unexpected padded signature length')
        return buf.raw

    def verify(self, pk, msg, sig):
        if sig is None:
            return False
        require(len(pk) == PK and len(sig) == SIG, 'bad fixture wire length')
        return self.verify_fn(self.ctx, msg, len(msg), sig, len(sig), pk) == 0


def enroll(f):
    result = []
    for i in range(COUNT):
        seed = fixture(i)
        pk, sk, calls = f.from_seed(seed)
        msg = payment(seed, False)
        sig = f.sign(sk, msg)
        require(f.verify(pk, msg, sig), 'origin rejected its enrollment signature')
        result.append(dict(pk=enc(pk), sk=enc(sk), sig=enc(sig), rng_requests=calls))
    require(len({r['pk'] for r in result}) == COUNT, 'repeated fixture key')
    return result


def restore(f, records):
    rows = []
    for i, record in enumerate(records):
        seed = fixture(i)
        original_pk, original_sk, old_sig = (dec(record[k]) for k in ('pk', 'sk', 'sig'))
        msg, fresh = payment(seed, False), payment(seed, True)
        regenerated, regenerated_sk, requests = f.from_seed(seed)
        other_pk = dec(records[(i + 1) % len(records)]['pk'])
        require(not f.verify(original_pk, fresh, old_sig), 'original signature accepted on fresh payment')
        require(not f.verify(other_pk, msg, old_sig), 'original signature accepted under another key')
        seed_sig = f.sign(regenerated_sk, fresh)
        require(f.verify(regenerated, fresh, seed_sig), 'regenerated key failed its local positive control')
        archive_sig = f.sign(original_sk, fresh)
        rows.append(dict(original_verified=f.verify(original_pk, msg, old_sig), same_pk=regenerated == original_pk,
                         same_sk=regenerated_sk == original_sk, rng_requests=requests,
                         seed_signature=enc(seed_sig), archive_signature=enc(archive_sig) if archive_sig else None,
                         seed_local=f.verify(original_pk, fresh, seed_sig), archive_local=f.verify(original_pk, fresh, archive_sig)))
    return rows


def confirm(f, request):
    answers = []
    for i, (record, restored) in enumerate(zip(request['records'], request['restored'], strict=True)):
        pk = dec(record['pk'])
        fresh, old = payment(fixture(i), True), payment(fixture(i), False)
        result = {}
        for path in ('seed', 'archive'):
            packed = restored[path + '_signature']
            sig = dec(packed) if packed else None
            result[path + '_origin'] = f.verify(pk, fresh, sig)
            require(not f.verify(pk, old, sig), 'restored signature accepted on enrollment message')
        answers.append(result)
    return answers


def timings(f, corpora):
    panels = {name: [(dec(r['pk']), payment(fixture(i), False), dec(r['sig'])) for i, r in enumerate(records)] for name, records in corpora.items()}
    expected = {name: sum(f.verify(*row) for row in panel) for name, panel in panels.items()}
    samples = {name: [] for name in panels}
    for t in range(TRIALS):
        names = list(panels) if t % 2 == 0 else list(reversed(panels))
        for name in names:
            start = time.thread_time_ns()
            accepted = sum(f.verify(*row) for row in panels[name])
            elapsed = time.thread_time_ns() - start
            require(accepted == expected[name], 'unstable verification result')
            samples[name].append(elapsed)
    return {name: dict(accepted=expected[name], panel_thread_ns=times, median_panel_ns=statistics.median(times)) for name, times in samples.items()}


def worker(library, operation):
    request = json.load(sys.stdin)
    f = Falcon(library)
    try:
        if operation == 'enroll':
            data = enroll(f)
        else:
            data = {'restore': restore, 'confirm': confirm, 'time': timings}[operation](f, request)
        print(json.dumps(dict(version=f.version, binary_sha256=f.binary_sha256, data=data)))
    finally:
        f.free(f.ctx)


def invoke(lib, operation, data=None):
    cp = subprocess.run([sys.executable, str(SCRIPT), '--worker', str(lib), operation], input=json.dumps(data), text=True, stdout=subprocess.PIPE, check=True)
    return json.loads(cp.stdout)


def historical_build(temp):
    src, build = temp / 'src', temp / 'build'
    repo = os.environ.get('SITOSHI_LIBOQS_GIT', 'https://github.com/open-quantum-safe/liboqs.git')
    def run(args):
        subprocess.run(args, check=True, stdout=sys.stderr, env={**os.environ, 'GIT_TERMINAL_PROMPT': '0'})
    run(['git', 'clone', '--quiet', '--depth', '1', '--single-branch', '--branch', TAG, repo, str(src)])
    commit = subprocess.check_output(['git', '-C', str(src), 'rev-parse', 'HEAD'], text=True).strip()
    flags = ['-DCMAKE_BUILD_TYPE=Release', '-DBUILD_SHARED_LIBS=ON', '-DOQS_BUILD_ONLY_LIB=ON', '-DOQS_USE_OPENSSL=OFF', '-DOQS_MINIMAL_BUILD=SIG_falcon_padded_512']
    run(['cmake', '-S', str(src), '-B', str(build), *flags])
    run(['cmake', '--build', str(build), '--target', 'oqs', '--parallel', '8'])
    libs = list(build.rglob('liboqs.so'))
    require(len(libs) == 1, 'historical shared library missing or ambiguous')
    return libs[0].resolve(), commit, flags


def main():
    current = os.environ.get('SITOSHI_CURRENT_LIBOQS') or ctypes.util.find_library('oqs') or 'liboqs.so'
    with tempfile.TemporaryDirectory(prefix='sitoshi-falcon-restore-') as td:
        old, commit, flags = historical_build(Path(td))
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        libraries = {'historical': old, 'installed': current}
        enrollment = {name: invoke(lib, 'enroll') for name, lib in libraries.items()}
        require(enrollment['historical']['version'].split('-')[0] == TAG, 'historical tag/version mismatch')
        require(enrollment['installed']['version'].split('-')[0] != TAG, 'two distinct releases required')
        corpora = {k: v['data'] for k, v in enrollment.items()}
        cells = []
        for origin, records in corpora.items():
            for receiver, lib in libraries.items():
                restored = invoke(lib, 'restore', records)['data']
                confirmed = invoke(libraries[origin], 'confirm', dict(records=records, restored=restored))['data']
                evidence = []
                for i, (row, answer) in enumerate(zip(restored, confirmed, strict=True)):
                    evidence.append(dict(fixture=i, **{k: v for k, v in row.items() if not k.endswith('_signature')}, **answer))
                checks = ('original_verified', 'same_pk', 'same_sk', 'seed_local', 'archive_local', 'seed_origin', 'archive_origin')
                totals = {k: sum(r[k] for r in evidence) for k in checks}
                require(len(evidence) == COUNT, 'incomplete cell')
                if origin == receiver:
                    require(all(n == COUNT for n in totals.values()), 'same-release recovery control failed')
                cells.append(dict(origin=origin, verifier=receiver, totals=totals, fixtures=evidence))
        timing = {name: invoke(lib, 'time', corpora)['data'] for name, lib in libraries.items()}
        for cell in cells:
            require(timing[cell['verifier']][cell['origin']]['accepted'] == cell['totals']['original_verified'], 'timing and restore workers disagree')
        versions = {k: {field: v[field] for field in ('version', 'binary_sha256')} for k, v in enrollment.items()}
        archived = {k: [dict(seed_hex=fixture(i).hex(), pk_b64=r['pk'], signature_b64=r['sig'], sk_sha256=digest(dec(r['sk'])), rng_requests=r['rng_requests']) for i, r in enumerate(records)] for k, records in corpora.items()}
        result = dict(harness_controls='PASS', method=METHOD.decode(), source_sha256=digest(SCRIPT.read_bytes()), versions=versions,
                      historical_tag=TAG, historical_commit=commit, historical_cmake_flags=flags, cpu_index=cpu, arch=platform.machine(),
                      cpu_model=next((line.partition(':')[2].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), platform.machine()),
                      fixtures_per_origin=COUNT, archived_public_fixtures=archived, recovery_cells=cells, verification_timings=timing,
                      scope='Exact verification-key bytes and public synthetic payment digests. Seed recovery uses the specified SHAKE256 byte stream. Timings include Python/ctypes calls on one pinned thread. This run covers two library builds and does not execute Bitcoin Script or measure signer hardware.')
        OUT.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=OUT.parent, delete=False, encoding='utf-8') as tmp:
            json.dump(result, tmp, indent=2, allow_nan=False)
            tmp.write('\n')
        os.replace(tmp.name, OUT)
        print(json.dumps(dict(harness_controls='PASS', versions=versions, cells=[{k: v for k, v in cell.items() if k != 'fixtures'} for cell in cells], verification_timings=timing, dataset=str(OUT), dataset_sha256=digest(OUT.read_bytes()))))


if __name__ == '__main__':
    if sys.argv[1:2] == ['--worker']:
        worker(*sys.argv[2:])
    else:
        main()
