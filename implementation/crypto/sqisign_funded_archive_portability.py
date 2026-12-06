import argparse
import hashlib
import json
import os
import re
import struct
import subprocess
import tempfile
from pathlib import Path


ALGORITHM = 'SQIsign-p324-3'
UPSTREAM = 'https://github.com/open-quantum-safe/liboqs.git'
FIXTURES = range(4)

# Only this disposable key-generation process consumes the public fixture tape.
# Signing runs in a fresh process with the library's normal entropy source.
WORKER = r'''
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t consumed;
static void fixture_random(uint8_t *out, size_t n) {
    if (fread(out, 1, n, stdin) != n) exit(71);
    consumed += n;
}
static void read_exact(uint8_t *out, size_t n) {
    if (fread(out, 1, n, stdin) != n) exit(72);
}
static void emit(const void *p, size_t n) {
    if (fwrite(p, 1, n, stdout) != n) exit(73);
}
int main(int argc, char **argv) {
    if (argc != 3) return 64;
    OQS_init();
    OQS_SIG *s = OQS_SIG_new(argv[2]);
    if (!s) return 65;
    size_t p = s->length_public_key, k = s->length_secret_key, cap = s->length_signature;
    uint8_t *pk = calloc(p, 1), *sk = calloc(k, 1), *sig = calloc(cap + 1, 1);
    uint8_t msg[32];
    if (!pk || !sk || !sig) return 66;
    int rc = 0;
    if (!strcmp(argv[1], "info")) {
        Dl_info d;
        if (!dladdr((void *)OQS_version, &d) || !d.dli_fname) return 67;
        printf("%s\n%s\n%zu %zu %zu\n%s\n", OQS_version(), s->method_name, p, k, cap, d.dli_fname);
    } else if (!strcmp(argv[1], "key")) {
        OQS_randombytes_custom_algorithm(fixture_random);
        if (OQS_SIG_keypair(s, pk, sk) != OQS_SUCCESS) return 68;
        uint8_t used[8];
        for (unsigned i = 0; i < 8; ++i) used[i] = (uint8_t)(consumed >> (8*i));
        emit(used, 8); emit(pk, p); emit(sk, k);
    } else if (!strcmp(argv[1], "sign")) {
        size_t n = 0;
        read_exact(sk, k); read_exact(msg, sizeof msg);
        if (fgetc(stdin) != EOF) return 69;
        if (OQS_SIG_sign(s, sig, &n, msg, sizeof msg, sk) != OQS_SUCCESS) rc = 3;
        else if (!n || n > cap) rc = 70;
        else emit(sig, n);
    } else if (!strcmp(argv[1], "verify")) {
        read_exact(pk, p); read_exact(msg, sizeof msg);
        size_t n = fread(sig, 1, cap + 1, stdin);
        if (ferror(stdin) || !n || n > cap) return 69;
        putchar(OQS_SIG_verify(s, msg, sizeof msg, sig, n, pk) == OQS_SUCCESS ? 'A' : 'R');
    } else rc = 64;
    OQS_MEM_cleanse(sk, k);
    free(sk); free(pk); free(sig); OQS_SIG_free(s);
    return rc;
}
'''


def output(args, **kwargs):
    result = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE, **kwargs)
    if result.returncode:
        raise RuntimeError(f'{args[0]} exited {result.returncode}: {result.stderr[-1800:].decode(errors="replace")}')
    return result.stdout


def digest(data):
    return hashlib.sha256(data).hexdigest()


def core_library():
    import oqs
    if ALGORITHM not in oqs.get_enabled_sig_mechanisms():
        raise RuntimeError(f'Core library does not enable {ALGORITHM}')
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        cols = line.split(maxsplit=5)
        if len(cols) == 6 and re.fullmatch(r'liboqs\.so(?:\..+)?', Path(cols[5]).name):
            paths.add(Path(cols[5]).resolve(strict=True))
    if len(paths) != 1:
        raise RuntimeError(f'Expected one mapped Core liboqs, found {paths}')
    return paths.pop()


def make_worker(base, name, header_dir, library):
    exe = base / name
    output(['cc', '-std=c11', '-O2', '-pthread', '-I', str(header_dir), str(base / 'worker.c'), str(library), '-ldl', '-o', str(exe)])
    env = os.environ.copy()
    env['LD_LIBRARY_PATH'] = os.pathsep.join(filter(None, [str(library.parent), env.get('LD_LIBRARY_PATH')]))

    def run(op, data=b''):
        proc = subprocess.run([str(exe), op, ALGORITHM], env=env, input=data, capture_output=True, timeout=90)
        if op == 'sign' and proc.returncode == 3:
            return None
        if proc.returncode:
            raise RuntimeError(f'{name}/{op}: worker exit {proc.returncode}: {proc.stderr[-500:]!r}')
        return proc.stdout

    version, mechanism, sizes, loaded = run('info').decode().splitlines()
    if mechanism != ALGORITHM or Path(loaded).resolve(strict=True) != library.resolve(strict=True):
        raise RuntimeError(f'{name}: loader or mechanism mismatch')
    p, k, cap = map(int, sizes.split())
    return run, {'version': version, 'algorithm': mechanism, 'pk': p, 'sk': k, 'signature_capacity': cap, 'library_sha256': digest(library.read_bytes())}


def choose_release(current, requested):
    if requested:
        if not re.fullmatch(r'\d+\.\d+\.\d+', requested):
            raise ValueError('Supply a three-component upstream release tag')
        return requested
    match = re.match(r'(\d+)\.(\d+)\.(\d+)', current)
    if not match:
        raise ValueError(f'Unrecognized Core version {current}')
    ceiling = tuple(map(int, match.groups()))
    refs = output(['git', 'ls-remote', '--tags', '--refs', UPSTREAM], timeout=40).decode()
    versions = [tuple(map(int, t.split('.'))) for t in re.findall(r'refs/tags/(\d+\.\d+\.\d+)$', refs, re.M)]
    return '.'.join(map(str, max(v for v in versions if v < ceiling)))


def fixture_key(worker, sizes, index):
    seed = b'Sitoshi/SQIsign/portability-fixture/v1\x00' + index.to_bytes(4, 'big')
    data = worker('key', hashlib.shake_256(seed).digest(1 << 20))
    p, k = sizes['pk'], sizes['sk']
    if len(data) != 8 + p + k:
        raise RuntimeError('Incomplete key record')
    used = struct.unpack_from('<Q', data)[0]
    if not 0 < used <= 1 << 20:
        raise RuntimeError('Key generation did not use the recorded fixture entropy source')
    return data[8:8+p], data[8+p:], used


def verify(worker, sizes, pk, payment, sig):
    if len(pk) != sizes['pk'] or len(sig) > sizes['signature_capacity']:
        return 'incompatible_length'
    result = worker('verify', pk + payment + sig)
    if result not in (b'A', b'R'):
        raise RuntimeError('Invalid verifier response')
    return 'accept' if result == b'A' else 'reject'


def run_matrix(builds):
    rows, seed_rows, archives = [], [], {}
    for name, (worker, sizes) in builds.items():
        keys = []
        for i in FIXTURES:
            record = fixture_key(worker, sizes, i)
            if record != fixture_key(worker, sizes, i):
                raise RuntimeError(f'{name}: fixture {i} failed same-build deterministic replay')
            keys.append(record)
        if len({pk for pk, _, _ in keys}) != len(keys):
            raise RuntimeError('Funding fixtures must be distinct within each build')
        archives[name] = keys
    for i in FIXTURES:
        a, b = archives['release'][i], archives['core'][i]
        seed_rows.append({'fixture': i, 'same_funded_pk': a[0] == b[0], 'same_secret_encoding': a[1] == b[1], 'entropy_bytes_release_core': [a[2], b[2]]})
    for origin, keys in archives.items():
        for i, (pk, archived, _) in enumerate(keys):
            funding = hashlib.sha256(pk).digest()
            for signer, (sign, sizes) in builds.items():
                row = {'origin': origin, 'fixture': i, 'signer': signer, 'funding_sha256': funding.hex()}
                rows.append(row)
                # Fresh, domain-separated test payment, bound to the original funding key.
                payment = hashlib.sha256(b'Sitoshi/SQIsign/archive-payment/v1\x00' + funding + bytes([i]) + origin.encode() + b'/' + signer.encode()).digest()
                changed = bytes([payment[0] ^ 1]) + payment[1:]
                if len(archived) != sizes['sk']:
                    row['archive'] = 'incompatible_length'
                    continue
                sig = sign('sign', archived + payment)
                if sig is None:
                    if signer == origin:
                        raise RuntimeError('Native signing control failed')
                    row['archive'] = 'signer_declined'
                    continue
                row.update(archive='signed', signature_bytes=len(sig), verifiers={})
                for dest, (check, vsizes) in builds.items():
                    good = verify(check, vsizes, pk, payment, sig)
                    bad = verify(check, vsizes, pk, changed, sig)
                    row['verifiers'][dest] = [good, bad]
                    if bad == 'accept' or (origin == signer == dest and [good, bad] != ['accept', 'reject']):
                        raise RuntimeError('Payment-binding or native verification control failed')
    expected = len(FIXTURES) * len(builds) ** 2
    if len(rows) != expected:
        raise RuntimeError('Incomplete archive matrix')
    portable = all(r['archive'] == 'signed' and all(v == ['accept', 'reject'] for v in r['verifiers'].values()) for r in rows)
    return {'status': 'MEASURED', 'all_archives_portable': portable, 'all_fixture_seeds_restore_funding_key': all(r['same_funded_pk'] for r in seed_rows), 'seed_replay': seed_rows, 'archive_cases': rows, 'verifier_pair_order': ['original_payment', 'changed_payment']}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--release-tag')
    parser.add_argument('--expected-commit')
    parser.add_argument('--expected-core-sha256')
    args = parser.parse_args()
    core = core_library()
    with tempfile.TemporaryDirectory(prefix='sqisign-funded-') as tmp:
        base = Path(tmp)
        (base / 'worker.c').write_text(WORKER)
        current = make_worker(base, 'core-worker', core.parent.parent / 'include', core)
        if args.expected_core_sha256 and args.expected_core_sha256 != current[1]['library_sha256']:
            raise RuntimeError('Core library digest differs from pinned replay')
        tag = choose_release(current[1]['version'], args.release_tag)
        src, build = base / 'upstream', base / 'build'
        output(['git', 'clone', '--depth', '1', '--branch', tag, UPSTREAM, str(src)], timeout=90)
        commit = output(['git', '-C', str(src), 'rev-parse', 'HEAD']).decode().strip()
        if args.expected_commit and commit != args.expected_commit:
            raise RuntimeError('Release commit differs from pinned replay')
        report = {'release_tag': tag, 'release_commit': commit, 'core': current[1], 'scope': 'Public fixture entropy tape, fresh host processes, exact algorithm identifier, raw archived signing key and independently retained funding key. Deployed wallet derivation, firmware, and stranded children require separate evidence.'}
        header = (src / 'src/sig/sig.h').read_text()
        match = re.search(r'^\s*#define\s+OQS_SIG_alg_(\w+)\s+"' + re.escape(ALGORITHM) + r'"', header, re.M)
        if not match:
            report.update(status='NO_EXACT_IDENTIFIER_IN_RELEASE_HEADER', algorithm=ALGORITHM, archive_cases_run=0)
        else:
            output(['cmake', '-S', str(src), '-B', str(build), '-DBUILD_SHARED_LIBS=ON', '-DOQS_BUILD_ONLY_LIB=ON', '-DCMAKE_BUILD_TYPE=Release', '-DOQS_MINIMAL_BUILD=SIG_' + match.group(1)], timeout=90)
            output(['cmake', '--build', str(build), '--parallel', '8', '--target', 'oqs'], timeout=180)
            libraries = {p.resolve() for p in build.rglob('liboqs.so') if p.is_file()}
            if len(libraries) != 1:
                raise RuntimeError(f'Expected one built shared library, found {libraries}')
            prior = make_worker(base, 'release-worker', build / 'include', libraries.pop())
            if prior[1]['version'] == current[1]['version'] or prior[1]['library_sha256'] == current[1]['library_sha256']:
                raise RuntimeError('Cross-release control selected the same build')
            report['release'] = prior[1]
            report.update(run_matrix({'release': prior, 'core': current}))
        print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
