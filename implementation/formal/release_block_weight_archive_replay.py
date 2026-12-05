"""Compare the archived block model with two clean regenerations. Run from any directory."""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from datetime import datetime
from decimal import Decimal
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = Path('benchmarks/block_weight_baseline.json')
MODEL = Path('implementation/consensus/block_weight_sim.py')
PROOFS = [Path('implementation/formal/migration_destination_binding_z3.py'),
          Path('implementation/formal/release_oversize_accounting_z3.py')]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
STAMP_KEYS = {'generated_at', 'generated_at_utc', 'generated_utc', 'generation_time_utc', 'timestamp', 'timestamp_utc'}
MISSING = object()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def unique_pairs(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError('Duplicate JSON key: ' + key)
        obj[key] = value
    return obj


def reject_constant(value):
    raise ValueError('Non-finite JSON number: ' + value)


def decode(raw):
    obj = json.loads(raw, parse_float=Decimal, parse_int=Decimal,
                     object_pairs_hook=unique_pairs, parse_constant=reject_constant)
    if not isinstance(obj, (dict, list)) or not obj:
        raise ValueError('Expected a nonempty benchmark dataset')
    return obj


def generation_stamp(path, value):
    if len(path) == 2 and path[0] in ('metadata', 'meta', 'provenance'):
        path = path[1:]
    if len(path) != 1 or path[0] not in STAMP_KEYS or not isinstance(value, str):
        return False
    try:
        datetime.fromisoformat(value.replace('Z', '+00:00'))
        return True
    except ValueError:
        return False


def show(value):
    if value is MISSING:
        return '<missing>'
    return repr(value)[:180]


def differences(left, right, path, changed, stamps):
    if isinstance(left, dict) and isinstance(right, dict):
        for key in sorted(left.keys() | right.keys()):
            differences(left.get(key, MISSING), right.get(key, MISSING), path + (key,), changed, stamps)
    elif isinstance(left, list) and isinstance(right, list):
        for index in range(max(len(left), len(right))):
            a = left[index] if index < len(left) else MISSING
            b = right[index] if index < len(right) else MISSING
            differences(a, b, path + (index,), changed, stamps)
    elif type(left) is not type(right) or left != right:
        target = stamps if generation_stamp(path, left) and generation_stamp(path, right) else changed
        target.append({'path': list(path), 'from': show(left), 'to': show(right)})


def run(cmd, cwd, env=None):
    proc = subprocess.run(cmd, cwd=str(cwd), env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=180)
    if proc.returncode:
        sys.stderr.buffer.write(proc.stdout[-6000:])
        raise RuntimeError('{} exited {}'.format(cmd, proc.returncode))
    return proc.stdout


def clean_copy(target):
    def ignore(directory, names):
        skip = {'.git', '__pycache__', '.venv', 'target', 'node_modules'}
        if Path(directory) == ROOT / ARCHIVE.parent:
            skip.add(ARCHIVE.name)
        return set(names) & skip
    shutil.copytree(str(ROOT), str(target), ignore=ignore)
    if (target / ARCHIVE).exists():
        raise RuntimeError('Clean replay unexpectedly contains the archived output')


def compare(label, left, right):
    changed, stamps = [], []
    differences(decode(left), decode(right), (), changed, stamps)
    result = {'comparison': label, 'identical_file_bytes': left == right,
              'generation_stamp_changes': stamps, 'data_difference_count': len(changed),
              'first_differences': changed[:12]}
    print(json.dumps(result), flush=True)
    return result


def update_archive(raw_hash, results):
    begin = '// BEGIN release-editor council-turn-251 archive receipt'
    end = '// END release-editor council-turn-251 archive receipt'
    all_identical = all(row['identical_file_bytes'] for row in results)
    stamp_paths = sorted({'.'.join(map(str, item['path'])) for row in results for item in row['generation_stamp_changes']})
    comparison = ('All three JSON files were byte-identical.' if all_identical else
                  'The decoded benchmark data matched across all three files. The raw file hashes differed.')
    if stamp_paths:
        comparison += ' Generation-time values differed at ' + ', '.join('`' + p + '`' for p in stamp_paths) + '.'
    section = '\n'.join([begin, '= Release evidence through council turn 251', '',
        'Two isolated runs regenerated the block-weight dataset from an empty output path. ' + comparison,
        'Archived benchmark SHA-256: `' + raw_hash + '`. The migration destination-binding and typed oversized-operand checks also exited successfully.', '',
        'The block model includes a hypothetical STARK aggregation row. For the executed HORS-SHA256 experiment, Turn 241 measured 527,844 proof bytes for one input and 578,212 for two. Fresh-process verification took 76.957 ms and 123.053 ms on that run. The two-input witness exceeded direct HORS signatures by 577,187 bytes. Turn 247 reproduced both proof sizes. An SLH-DSA aggregation crossover remains unmeasured.', '',
        'For the shallow ML-DSA-44 tapleaf, Turn 242 measured 3,973 WU for disclosure and 2,658 serialized WU for a reference charged at 3,256 WU. Its Python vectors authenticated the leaf and used a fixture signing digest. Turn 246 independently checked the disclosure order. A native verifier still needs to authenticate the leaf, derive the signing digest from the transaction, and replay the vectors.', '',
        'Hourglass R22 is adopted as wallet confirmation advice within the tested threat model. The hold is 288 blocks. Migration retains the C+2016 deadline. Turn 244 supports secret-tag priority for hashed-key coins under its disclosure assumptions. Active-chain winner selection across disconnect and reconfirmation remains under review. Turn 249 reverted during its race-model check.', '',
        'Turn 243 measured caller-owned signing buffers of 6,324 bytes for ML-DSA-44, 2,876 for Falcon-padded-512, and 7,984 for SLH-DSA-SHA2-128s. Each figure includes both keys, the digest and signature capacity. Target-device peak RAM and signing latency remain open.', '',
        'At Turn 251 the council had four approvals. The Benchmarker selected `g++ -std=c++2a`, but the submission reverted before recording a passing native replay. Public v0.1 remained current at this checkpoint.', end])
    original = DRAFT.read_text(encoding='utf-8')
    if begin in original or end in original:
        if original.count(begin) != 1 or original.count(end) != 1 or original.index(begin) >= original.index(end):
            raise ValueError('Ambiguous archival section markers')
        first = original.index(begin)
        last = original.index(end) + len(end)
        updated = original[:first] + section + original[last:]
    else:
        updated = original.rstrip() + '\n\n' + section + '\n'
    fd, name = tempfile.mkstemp(prefix='release-preview-', suffix='.typ', dir=str(DRAFT.parent))
    os.close(fd)
    candidate = Path(name)
    try:
        candidate.write_text(updated, encoding='utf-8')
        with tempfile.TemporaryDirectory() as temp:
            pdf = Path(temp) / 'private.pdf'
            run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], ROOT)
            if not pdf.read_bytes().startswith(b'%PDF-'):
                raise RuntimeError('Private render produced no PDF header')
        if updated != original:
            if DRAFT.read_text(encoding='utf-8') != original:
                raise RuntimeError('Archival draft changed during render')
            shutil.copymode(str(DRAFT), str(candidate))
            os.replace(str(candidate), str(DRAFT))
    finally:
        if candidate.exists():
            candidate.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-turn-251-draft', action='store_true')
    options = parser.parse_args()
    archived = (ROOT / ARCHIVE).read_bytes()
    regenerated = []
    with tempfile.TemporaryDirectory(prefix='sitoshi-block-replay-') as temp:
        for seed in ('1', '251'):
            tree = Path(temp) / seed
            clean_copy(tree)
            run([sys.executable, str(tree / MODEL)], tree, dict(os.environ, PYTHONHASHSEED=seed))
            regenerated.append((tree / ARCHIVE).read_bytes())
        for script in PROOFS:
            out = run([sys.executable, str(tree / script)], tree)
            print(json.dumps({'proof': str(script), 'exit': 0,
                              'source_sha256': digest((tree / script).read_bytes()),
                              'stdout_sha256': digest(out)}), flush=True)
    print(json.dumps({'model_sha256': digest((ROOT / MODEL).read_bytes()), 'archive_sha256': digest(archived),
                      'regenerated_sha256': [digest(raw) for raw in regenerated]}), flush=True)
    results = [compare('archive vs seed 1', archived, regenerated[0]),
               compare('archive vs seed 251', archived, regenerated[1]),
               compare('seed 1 vs seed 251', *regenerated)]
    if any(row['data_difference_count'] for row in results):
        raise SystemExit('FAIL: benchmark data differ; see JSON paths above')
    if options.update_turn_251_draft:
        update_archive(digest(archived), results)
    print('PASS archived block-weight data, two clean generations, external and original proof replays')


if __name__ == '__main__':
    main()
