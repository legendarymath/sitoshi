"""Check Falcon seed recovery across liboqs releases using the Turn 1615 wallet fixtures."""
import argparse
import hashlib
import json
import re
import shlex
import shutil
import subprocess
import tempfile
from pathlib import Path


FIXTURES = Path(__file__).resolve().with_name('falcon_wallet_seed_restore_matrix.c')
UPSTREAM = 'https://github.com/open-quantum-safe/liboqs.git'
OLD_TAG = '0.14.0'
FORMATS = ('Falcon-512', 'Falcon-padded-512')
ANCHORS = {
    14: 'c478c6de720d0dd8267891a02e3dba9c7748bf063139b197e1b6335b251f7e46',
    15: 'a1970f2a59ea68e06ee30c3ff468324c533869a960ecca3acd2d182fc1fc69a2',
}


def run(args, *, cwd=None, timeout=45):
    proc = subprocess.run(args, cwd=cwd, capture_output=True, text=True, timeout=timeout)
    if proc.returncode:
        raise RuntimeError(f'{args[0]} exited {proc.returncode}\n{proc.stdout[-2500:]}\n{proc.stderr[-2500:]}')
    return proc


def need(condition, message):
    if not condition:
        raise ValueError(message)


def installed_flags():
    if shutil.which('pkg-config'):
        probe = subprocess.run(['pkg-config', '--exists', 'liboqs'])
        if probe.returncode == 0:
            return tuple(shlex.split(run(['pkg-config', flag, 'liboqs']).stdout) for flag in ('--cflags', '--libs'))
    return ['-I/usr/local/include'], ['-L/usr/local/lib', '-loqs']


def build_reference(work, commit):
    src = work / 'reference'
    build = work / 'build'
    run(['git', 'init', '-q', str(src)])
    ref = commit or f'refs/tags/{OLD_TAG}'
    run(['git', 'fetch', '-q', '--depth=1', UPSTREAM, ref], cwd=src, timeout=45)
    identity = run(['git', 'rev-parse', 'FETCH_HEAD^{commit}'], cwd=src).stdout.strip()
    need(re.fullmatch('[0-9a-f]{40}', identity), 'Missing upstream commit identity')
    if commit:
        need(identity == commit, 'Reference checkout differs from requested commit')
    run(['git', 'checkout', '-q', '--detach', identity], cwd=src)
    run(['cmake', '-S', str(src), '-B', str(build), '-DCMAKE_BUILD_TYPE=Release',
         '-DBUILD_SHARED_LIBS=OFF', '-DOQS_BUILD_ONLY_LIB=ON',
         '-DOQS_MINIMAL_BUILD=SIG_falcon_512;SIG_falcon_padded_512'])
    run(['cmake', '--build', str(build), '--target', 'oqs', '--parallel', '8'], timeout=85)
    archives = list(build.rglob('liboqs.a'))
    need(len(archives) == 1, f'Expected one reference liboqs.a, found {len(archives)}')
    return ['-I' + str(build / 'include')], [str(archives[0])], identity


def records(value):
    if isinstance(value, list):
        for item in value:
            yield from records(item)
    elif isinstance(value, dict):
        if 'enrolled_pk_sha256' in value:
            yield value
        else:
            for item in value.values():
                yield from records(item)


def replay(work, label, includes, libraries):
    binary = work / label
    run(['cc', '-O2', '-std=gnu11', *includes, str(FIXTURES), str(work / 'identity.c'),
         *libraries, '-lcrypto', '-lm', '-pthread', '-ldl', '-o', str(binary)])
    proc = run([str(binary)], timeout=30)
    versions = re.findall(r'^SITOSHI_LINKED_OQS=(\S+)\s*$', proc.stderr, re.MULTILINE)
    need(len(versions) == 1, f'{label}: missing linked library version')
    panels = []
    for line in proc.stdout.splitlines():
        try:
            obj = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(obj, dict) and 'fixtures_per_cell' in obj:
            panels.append(obj)
    need(len(panels) == 1, f'{label}: missing or ambiguous fixture panel')
    panel = panels[0]
    need(panel['controls'] == 'PASS' and panel['fixtures_per_cell'] == 16,
         f'{label}: fixture controls or panel size changed')
    rows = {}
    for row in records(panel):
        key = (row['fixture'], row['src'], row['dst'])
        need(key not in rows, f'{label}: duplicate fixture {key}')
        need(re.fullmatch('[0-9a-f]{64}', row['enrolled_pk_sha256']), f'{label}: invalid fingerprint')
        rows[key] = row
    expected = {(i, a, b) for i in range(16) for a in range(2) for b in range(2)}
    need(set(rows) == expected, f'{label}: incomplete enrollment or restore panel')
    for i, src, dst in expected:
        need(rows[i, src, dst]['enrolled_pk_sha256'] == rows[i, src, src]['enrolled_pk_sha256'],
             f'{label}: inconsistent enrollment fingerprint at {i}, {src}')
    return versions[0], rows


def compare(old, current):
    result = []
    for src, enrolled_format in enumerate(FORMATS):
        for dst, restored_format in enumerate(FORMATS):
            failures = []
            for i in range(16):
                enrolled = old[i, src, src]
                restored = current[i, dst, dst]
                same_commitment = enrolled['enrolled_pk_sha256'] == restored['enrolled_pk_sha256']
                old_control = enrolled['same_pk'] == 1 and enrolled['seed_authorized'] == 1
                new_control = restored['same_pk'] == 1 and restored['seed_authorized'] == 1
                if not (old_control and same_commitment and new_control):
                    failures.append({'fixture': i, 'old_seed_control': old_control,
                                     'new_seed_control': new_control, 'same_commitment': same_commitment,
                                     'old_pk_sha256': enrolled['enrolled_pk_sha256'],
                                     'new_pk_sha256': restored['enrolled_pk_sha256']})
            result.append({'enrolled_format': enrolled_format, 'restored_format': restored_format,
                           'matched_and_authorized': 16 - len(failures), 'tested': 16, 'failures': failures})
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reference-commit', help='Replay the full upstream commit from an earlier result')
    args = parser.parse_args()
    if args.reference_commit:
        need(re.fullmatch('[0-9a-f]{40}', args.reference_commit), 'Supply the full reference commit')
    with tempfile.TemporaryDirectory(prefix='falcon-release-restore-') as directory:
        work = Path(directory)
        (work / 'identity.c').write_text('#include <stdio.h>\n#include <oqs/oqs.h>\n'
            '__attribute__((constructor)) static void identity(void) {\n'
            '    fprintf(stderr, "SITOSHI_LINKED_OQS=%s\\n", OQS_version());\n}\n')
        current_version, current = replay(work, 'installed', *installed_flags())
        need(current_version.startswith('0.18.'), f'Unexpected installed version {current_version}')
        for i, expected in ANCHORS.items():
            for fmt in range(2):
                need(current[i, fmt, fmt]['enrolled_pk_sha256'] == expected,
                     f'Installed build differs from Turn 1615 at fixture {i}, format {fmt}')
        includes, libraries, commit = build_reference(work, args.reference_commit)
        old_version, old = replay(work, 'historical', includes, libraries)
        need(old_version == OLD_TAG, f'Unexpected historical library version {old_version}')
        cells = compare(old, current)
        print(json.dumps({'measurement_complete': True, 'old_liboqs': old_version,
            'reference_git_commit': commit, 'installed_liboqs': current_version,
            'fixture_source_sha256': hashlib.sha256(FIXTURES.read_bytes()).hexdigest(),
            'upgrade_compatible_on_panel': all(cell['matched_and_authorized'] == 16 for cell in cells),
            'cells': cells, 'scope': 'Public Turn 1615 seed fixtures on one host. SHA-256 of enrolled key bytes compared across builds. Each build verifies its own fresh signatures. Cross-version signature decoding and device leakage are outside this measurement.'}, sort_keys=True))


if __name__ == '__main__':
    main()
