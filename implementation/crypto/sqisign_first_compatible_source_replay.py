"""Compare public SQIsign backup fixtures in isolated liboqs processes."""
import ctypes as C
import hashlib
import importlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
from urllib.request import urlopen

ALG = 'SQIsign-p324-3'
UPSTREAM = 'https://github.com/open-quantum-safe/liboqs.git'
P, SIZE, INT = C.c_void_p, C.c_size_t, C.c_int


def api(lib, name, result, *args):
    fn = getattr(lib, name)
    fn.restype, fn.argtypes = result, list(args)
    return fn


def object_at(fn):
    address = C.cast(fn, P).value
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        low, high = (int(x, 16) for x in fields[0].split('-'))
        if low <= address < high and len(fields) == 6:
            path = Path(fields[5]).resolve(strict=True)
            if path.is_file():
                return path
    raise RuntimeError('No file-backed mapping for the actual OQS_SIG_keypair address')


def core_build():
    oqs = importlib.import_module('oqs')
    binding = importlib.import_module('oqs.oqs')
    with oqs.Signature(ALG) as signer:
        d = signer.details
        sizes = [int(d[k]) for k in ('length_public_key', 'length_secret_key', 'length_signature')]
    handles = [v for v in vars(binding).values() if isinstance(v, C.CDLL)]
    if callable(getattr(binding, 'native', None)):
        handles.insert(0, binding.native())
    for handle in handles:
        if isinstance(handle, C.CDLL) and hasattr(handle, 'OQS_SIG_keypair'):
            return {'path': str(object_at(handle.OQS_SIG_keypair)), 'sizes': sizes}
    raise RuntimeError('The active Python binding did not expose its native liboqs handle')


def comparison_source():
    output = subprocess.check_output(['git', 'ls-remote', UPSTREAM, 'HEAD', 'refs/tags/*'], text=True, timeout=40)
    refs = {ref: rev for rev, ref in (line.split() for line in output.splitlines())}
    releases = []
    for ref in refs:
        match = re.fullmatch(r'refs/tags/v?(\d+)\.(\d+)\.(\d+)', ref)
        if match and tuple(map(int, match.groups())) > (0, 16, 0):
            releases.append((tuple(map(int, match.groups())), ref))
    candidates = [(r.rsplit('/', 1)[1], refs.get(r + '^{}', refs[r])) for _, r in sorted(releases)]
    candidates.append(('development HEAD', refs['HEAD']))
    for label, rev in candidates:
        if not re.fullmatch('[0-9a-f]{40}', rev):
            raise ValueError('Invalid source revision')
        url = f'https://raw.githubusercontent.com/open-quantum-safe/liboqs/{rev}/src/sig/sig.h'
        with urlopen(url, timeout=30) as response:
            header = response.read().decode()
        macro = re.search(r'^\s*#\s*define\s+OQS_SIG_alg_(\w+)\s+"' + re.escape(ALG) + r'"', header, re.M)
        if macro:
            return label, rev, macro.group(1)
    return None


def build_comparison(root, source):
    _, rev, suffix = source
    archive = root / 'source.tar.gz'
    with urlopen(f'https://codeload.github.com/open-quantum-safe/liboqs/tar.gz/{rev}', timeout=60) as stream, archive.open('wb') as out:
        shutil.copyfileobj(stream, out)
    with tarfile.open(archive) as tar:
        tar.extractall(root, filter='data')
    build = root / 'build'

    def run(args):
        subprocess.run(args, check=True, stdout=sys.stderr, timeout=160)

    run([
        'cmake', '-S', str(root / ('liboqs-' + rev)), '-B', str(build),
        '-DCMAKE_BUILD_TYPE=Release',
        '-DBUILD_SHARED_LIBS=ON',
        '-DOQS_BUILD_ONLY_LIB=ON',
        '-DOQS_USE_OPENSSL=OFF',
        '-DOQS_MINIMAL_BUILD=SIG_' + suffix,
    ])
    run(['cmake', '--build', str(build), '--target', 'oqs', '--parallel', '8'])
    libs = {p.resolve() for p in build.rglob('liboqs.so') if p.is_file()}
    if len(libs) != 1:
        raise RuntimeError(f'Comparison build produced {len(libs)} shared library targets')
    # Compile the structure accessor against this revision's generated headers.
    # It takes the live descriptor as an argument and has no liboqs linkage.
    probe = root / 'sizes.c'
    probe.write_text('#include <oqs/oqs.h>\nvoid sizes(const OQS_SIG *s, size_t *v) {\n  v[0] = s->length_public_key;\n  v[1] = s->length_secret_key;\n  v[2] = s->length_signature;\n}\n')
    shim = root / 'sizes.so'
    run(['cc', '-shared', '-fPIC', '-I', str(build / 'include'), str(probe), '-o', str(shim)])
    return {'path': str(libs.pop()), 'shim': str(shim)}


def install_fixture_rng(lib, index):
    # An addressable public tape gives the same bytes across different callback chunk sizes.
    domain = b'Sitoshi/SQIsign/archive-fixture/v1' + index.to_bytes(4, 'big')
    cursor = 0
    callback_type = C.CFUNCTYPE(None, P, SIZE)
    @callback_type
    def fill(dest, length):
        nonlocal cursor
        try:
            data = bytearray()
            while len(data) < length:
                block, offset = divmod(cursor, 32)
                digest = hashlib.sha256(domain + block.to_bytes(8, 'big')).digest()
                part = digest[offset:offset + length - len(data)]
                data.extend(part)
                cursor += len(part)
            if length:
                C.memmove(dest, bytes(data), length)
        except BaseException:
            os._exit(71)
    api(lib, 'OQS_randombytes_custom_algorithm', None, callback_type)(fill)
    return fill, lambda: cursor


def worker(request):
    build = request['build']
    lib = C.CDLL(build['path'])
    if not object_at(lib.OQS_SIG_keypair).samefile(build['path']):
        raise RuntimeError('Worker resolved a different key-generation library')
    api(lib, 'OQS_init', None)()
    sig = api(lib, 'OQS_SIG_new', P, C.c_char_p)(ALG.encode())
    if not sig:
        raise RuntimeError(f'{ALG} unavailable in {build["path"]}')
    try:
        if 'shim' in build:
            lengths = (SIZE * 3)()
            api(C.CDLL(build['shim']), 'sizes', None, P, C.POINTER(SIZE))(sig, lengths)
            pklen, sklen, cap = lengths
        else:
            pklen, sklen, cap = build['sizes']
        if not all(0 < n <= 1048576 for n in (pklen, sklen, cap)):
            raise ValueError('Invalid native buffer dimensions')
        op = request['op']
        if op == 'meta':
            return metadata(lib, build['path'], pklen, sklen, cap)
        if op == 'key':
            keep_callback, consumed = install_fixture_rng(lib, request['index'])
            pk, sk = C.create_string_buffer(pklen), C.create_string_buffer(sklen)
            rc = api(lib, 'OQS_SIG_keypair', INT, P, P, P)(sig, pk, sk)
            if rc or not consumed():
                raise RuntimeError(f'Fixture key generation failed or bypassed its tape: rc={rc}')
            return {'pk': pk.raw.hex(), 'sk': sk.raw.hex(), 'tape_bytes': consumed()}
        msg = bytes.fromhex(request['msg'])
        if op == 'sign':
            sk = bytes.fromhex(request['sk'])
            if len(sk) != sklen:
                return {'result': 'ARCHIVE_LENGTH_MISMATCH'}
            buf, used = C.create_string_buffer(cap), SIZE()
            rc = api(lib, 'OQS_SIG_sign', INT, P, P, C.POINTER(SIZE), P, SIZE, P)(sig, buf, C.byref(used), msg, len(msg), sk)
            if rc:
                return {'result': 'SIGN_REJECTED', 'rc': rc}
            if not 0 < used.value <= cap:
                raise RuntimeError('Signer returned an invalid output length')
            return {'result': 'SIGNED', 'wire': buf.raw[:used.value].hex()}
        if op != 'verify':
            raise ValueError(op)
        pk, wire = bytes.fromhex(request['pk']), bytes.fromhex(request['wire'])
        if len(pk) != pklen or not 0 < len(wire) <= cap:
            return {'result': 'FRAME_MISMATCH'}
        check = api(lib, 'OQS_SIG_verify', INT, P, P, SIZE, P, SIZE, P)
        changed = bytes([msg[0] ^ 1]) + msg[1:]
        return {'result': 'CHECKED', 'original_accepts': check(sig, msg, len(msg), wire, len(wire), pk) == 0, 'changed_rejects': check(sig, changed, len(changed), wire, len(wire), pk) != 0}
    finally:
        api(lib, 'OQS_SIG_free', None, P)(sig)
        api(lib, 'OQS_destroy', None)()


def metadata(lib, path, pk, sk, cap):
    with open(path, 'rb') as stream:
        digest = hashlib.file_digest(stream, 'sha256').hexdigest()
    return {'version': api(lib, 'OQS_version', C.c_char_p)().decode(), 'pk_bytes': pk, 'sk_bytes': sk, 'signature_capacity': cap, 'library_sha256': digest}


def call(build, op, **fields):
    payload = json.dumps(dict(build=build, op=op, **fields))
    output = subprocess.check_output([sys.executable, __file__, '--worker'], input=payload, text=True, timeout=40)
    return json.loads(output)


def replay(builds):
    info = {name: call(build, 'meta') for name, build in builds.items()}
    keys = {}
    for name, build in builds.items():
        for i in range(4):
            key = call(build, 'key', index=i)
            if key != call(build, 'key', index=i):
                raise RuntimeError(f'Same-build fixture regeneration failed: {name}/{i}')
            keys[name, i] = key
        if len({keys[name, i]['pk'] for i in range(4)}) != 4:
            raise RuntimeError(f'Fixture funding keys are not distinct on {name}')
    cases = []
    for (issuer, i), key in keys.items():
        funded = bytes.fromhex(key['pk'])
        msg = hashlib.sha256(b'Sitoshi/public-payment-fixture/v1' + bytes([i]) + funded).hexdigest()
        for signer, build in builds.items():
            signed = call(build, 'sign', sk=key['sk'], msg=msg)
            row = {'fixture': i, 'funding_build': issuer, 'signing_build': signer, 'funding_key_sha256': hashlib.sha256(funded).hexdigest(), 'sign_result': signed['result']}
            if signed['result'] == 'SIGNED':
                wire = signed['wire']
                row['signature_bytes'] = len(bytes.fromhex(wire))
                row['verifiers'] = {name: call(b, 'verify', msg=msg, pk=key['pk'], wire=wire) for name, b in builds.items()}
            cases.append(row)
    def accepted(check):
        return check.get('original_accepts') is True and check.get('changed_rejects') is True
    for row in cases:
        issuer = row['funding_build']
        if issuer == row['signing_build'] and not accepted(row.get('verifiers', {}).get(issuer, {})):
            raise RuntimeError(f'Same-build payment control failed: {issuer}/{row["fixture"]}')
    cross = [row for row in cases if row['funding_build'] != row['signing_build']]
    return {'builds': info, 'same_library_digest': info['core']['library_sha256'] == info['source']['library_sha256'], 'seed_public_key_matches_of_4': sum(keys['core', i]['pk'] == keys['source', i]['pk'] for i in range(4)), 'archive_cases_run': len(cases), 'cross_build_cases': len(cross), 'cross_build_payments_passing_both_verifiers': sum(len(r.get('verifiers', {})) == 2 and all(accepted(v) for v in r['verifiers'].values()) for r in cross), 'cases': cases}


def main():
    core = core_build()
    source = comparison_source()
    report = {'algorithm': ALG, 'scope': 'Public host fixtures and synthetic payment digests. Core provenance is identified by its loaded binary hash and version string.'}
    if source is None:
        report.update(status='NO_MATCHING_UPSTREAM_HEADER', core=call(core, 'meta'), archive_cases_run=0)
    else:
        with tempfile.TemporaryDirectory(prefix='sitoshi-sqi-') as temp:
            comparison = build_comparison(Path(temp), source)
            report.update(replay({'core': core, 'source': comparison}))
        report.update(status='REPLAY_COMPLETED', source_label=source[0], source_commit=source[1])
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    if sys.argv[1:] == ['--worker']:
        print(json.dumps(worker(json.load(sys.stdin))))
    else:
        main()
