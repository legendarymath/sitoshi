"""Reproduce Turn 434 under a second compiler profile and optionally archive it."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
BENCH = Path('implementation/crypto/sweep_s10_portable_apportionment.py')
MODELS = (
    Path('implementation/formal/migration_race_z3.py'),
    Path('implementation/formal/release_0103_replacement_fee_z3.py'),
)
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PROFILE = ['-O0', '-fsanitize=undefined', '-fno-sanitize-recover=undefined']
EXPECTED = {
    'schema': 'sitoshi/s10-portable-apportionment/1',
    'seed': 432010203,
    'exact_divisions': 20589,
    'products_above_uint64': 701,
    'complete_output_sets': 192,
    'invalid_inputs_refused': 5,
    'first_value_over_uint64_product_at_10280_sat': ((1 << 64) - 1) // 10280 + 1,
    'prefix_step_counterexample': 'unsat',
}

ENTRY = '''
= Restoring sweep fee shares on a 64-bit signer <s10-compiler-replay>

For SIT-BIP-0102 and SIT-BIP-0103, a restored signer must derive the same fee allowance for an output from the same authenticated parent. Even when the parent allowance is only 10,280 sat, multiplying it by an output amount can exceed the range of an unsigned 64-bit integer. Turn 434 tested a C99 quotient-and-remainder routine against exact integer arithmetic.

The optimized host run and a second host build with optimization disabled and undefined-behavior checks enabled matched the reference on 20,589 divisions. Of those products, 701 exceeded the unsigned 64-bit range. Both runs checked 192 complete output sets and refused five invalid inputs. Z3 found no counterexample to the arithmetic prefix step. The second run reused the published seed, so the counts describe one corpus exercised under two compiler profiles.

Turn 432 recovered a total of 8,280 sat across 2, 8 and 32 outputs when each reviewer derived its shares from the same parent and authenticated total. The arithmetic replay covers division on the host. Qualification of the restored signing path still requires evidence that it checks enrollment lineage, controls issuance with the enrolled key, selects eligible outputs and assigns rounding remainders consistently before signing. Physical signer measurements remain open.

Reproduction uses `implementation/formal/release_s10_compiler_replay.py` and the Turn 434 benchmark in `implementation/crypto/sweep_s10_portable_apportionment.py`.
'''


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run_script(tree, relative, env):
    result = subprocess.run([sys.executable, str(relative)], cwd=tree, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=90)
    if result.returncode:
        sys.stderr.buffer.write(result.stdout[-3000:] + result.stderr[-4000:])
        raise RuntimeError(f'{relative} exited with {result.returncode}')
    return result.stdout


def benchmark_record(output):
    decoder = json.JSONDecoder()
    records = []
    text = output.decode('utf-8')
    for offset, char in enumerate(text):
        if char != '{':
            continue
        try:
            item, _ = decoder.raw_decode(text, offset)
        except ValueError:
            continue
        if isinstance(item, dict) and item.get('schema') == EXPECTED['schema']:
            records.append(item)
    if len(records) != 1:
        raise ValueError(f'Expected one S10 benchmark record, found {len(records)}')
    record = records[0]
    for field, expected in EXPECTED.items():
        if record.get(field) != expected:
            raise ValueError(f'{field} differs from Turn 434: {record.get(field)!r} versus {expected!r}')
    return record


def instrument_compiler(directory, env):
    cc = shutil.which('cc', path=env['PATH'])
    if cc is None:
        raise RuntimeError('Turn 434 requires a native C compiler named cc')
    log = directory / 'compiler.jsonl'
    wrapper = directory / 'cc'
    wrapper.write_text(f'#!{sys.executable}\n' +
        'import json, os, sys\n' +
        'args = sys.argv[1:]\n' +
        "if '-shared' in args:\n" +
        f'    args.extend({PROFILE!r})\n' +
        f"    with open({str(log)!r}, 'a') as stream:\n" +
        "        stream.write(json.dumps(args) + '\\n')\n" +
        f'os.execv({cc!r}, [{cc!r}] + args)\n', encoding='utf-8')
    wrapper.chmod(0o755)
    return log, dict(env, PATH=str(directory) + os.pathsep + env['PATH'], CC=str(wrapper),
                     UBSAN_OPTIONS='halt_on_error=1:print_stacktrace=1')


def replay(directory):
    tree = directory / 'repo'
    # Several historical verifiers create receipts relative to the repository root.
    for name in ('implementation', 'benchmarks', 'specs', 'site/data'):
        source = ROOT / name
        if source.is_dir():
            shutil.copytree(source, tree / name, ignore=shutil.ignore_patterns('__pycache__'))
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    env.pop('PYTHONOPTIMIZE', None)
    models = []
    for model in MODELS:
        source_hash = digest((tree / model).read_bytes())
        output = run_script(tree, model, env)
        models.append({'file': model.as_posix(), 'source_sha256': source_hash,
                       'exit_code': 0, 'stdout_sha256': digest(output)})
    log, checked_env = instrument_compiler(directory, env)
    output = run_script(tree, BENCH, checked_env)
    record = benchmark_record(output)
    calls = [json.loads(line) for line in log.read_text().splitlines()] if log.exists() else []
    if not any(args[-len(PROFILE):] == PROFILE and '-shared' in args for args in calls):
        raise RuntimeError('No instrumented native shared-library build was observed')
    return {'benchmark': BENCH.as_posix(), 'source_sha256': digest((tree / BENCH).read_bytes()),
            'compiler': record.get('compiler'), 'effective_trailing_flags': PROFILE,
            'reproduced_fields': EXPECTED, 'models_replayed': models}


def archive(directory):
    original = DRAFT.read_bytes()
    addition = ENTRY.encode('utf-8')
    label = b'<s10-compiler-replay>'
    if label in original and (original.count(label) != 1 or addition not in original):
        raise RuntimeError('Existing S10 section differs from this receipt; review the current text')
    candidate = original if label in original else original + b'\n' + addition
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.s10-', suffix='.typ', delete=False) as file:
        path = Path(file.name)
        file.write(candidate)
    try:
        pdf = directory / 'private.pdf'
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)],
                       cwd=ROOT, check=True, timeout=60)
        labels = subprocess.check_output(['typst', 'query', '--root', str(ROOT), str(path),
                                          '<s10-compiler-replay>'], cwd=ROOT, timeout=60)
        matches = json.loads(labels)
        if len(matches) != 1 or matches[0].get('func') != 'heading':
            raise RuntimeError('Private draft did not resolve the S10 section heading exactly once')
        pdf_bytes = pdf.read_bytes()
        if not pdf_bytes.startswith(b'%PDF-') or b'%%EOF' not in pdf_bytes[-1024:]:
            raise RuntimeError('Private compilation produced an incomplete PDF')
        if DRAFT.read_bytes() != original:
            raise RuntimeError('The draft changed during compilation; replay against its new contents')
        if candidate != original:
            path.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
            path.replace(DRAFT)
        return {'draft_sha256': digest(candidate), 'draft_updated': candidate != original,
                'private_pdf_sha256': digest(pdf_bytes), 'public_release_requested': False}
    finally:
        path.unlink(missing_ok=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='sitoshi-s10-release-') as temporary:
        directory = Path(temporary)
        receipt = replay(directory)
        print(json.dumps(receipt, sort_keys=True), flush=True)
        if args.update_draft:
            print(json.dumps(archive(directory), sort_keys=True))
