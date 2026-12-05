"""Check the advice half of the published R20.6 vectors against the R20 hash input."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DRAFTS = Path('specs/drafts')
RULE = DRAFTS / 'sit_bip_0401_r20_canonical_rule.py'
VECTORS = DRAFTS / 'sit_bip_0401_r20_conformance_vectors.py'
EXTERNAL = Path('implementation/formal/migration_destination_binding_z3.py')
ARCHIVE = ROOT / DRAFTS / 'SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
RULE_HASH = 'fc1afd45350ed27255659c6d36a1c73df0a202f2e29f13dae85d6246d2560f3e'
TABLE_HASH = 'a87cd0f76845cbbe4a31da6fea6d2dc7c36b11a00ff3beed479f8f599642ff11'
VECTORS_HASH = '49322dcb41450363a3d079b19139ba8bb14a656d02a7129052918ee45c639233'
EXTERNAL_HASH = 'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e'
PUBLIC_HASH = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
FULL = 'FULL_VALIDATION'


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(command, cwd, env=None, input_text=None):
    result = subprocess.run(command, cwd=cwd, env=env, input=input_text, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if result.returncode:
        raise RuntimeError(f'{command[0]} exited {result.returncode}\n{result.stdout[-1800:]}\n{result.stderr[-1800:]}')
    return result.stdout


# Observe the existing R20 subprocess launched by the vector producer. Preserve
# the real hashlib object and accept a captured preimage only by its full hash.
HOOK = '''import hashlib, os, sys
from pathlib import Path
if Path(sys.argv[0]).name == 'sit_bip_0401_r20_canonical_rule.py':
    original = hashlib.sha256
    def observe(data=b'', *args, **kwargs):
        result = original(data, *args, **kwargs)
        if len(data) == 1893 and result.hexdigest() == os.environ['SIT_TABLE_HASH']:
            Path(os.environ['SIT_CAPTURE']).write_bytes(bytes(data))
        return result
    hashlib.sha256 = observe
'''


def read_depths(raw):
    check(len(raw) == 1893 and hashlib.sha256(raw).hexdigest() == TABLE_HASH,
          'R20 preimage failed its length or SHA-256 check')
    # Locate one contiguous sequence of decimal fields. Metadata may also
    # contain numbers. Require a unique span and simple field separators.
    fields = list(re.finditer(rb'[0-9]+', raw))
    matches = []
    for start in range(len(fields) - 548):
        span = fields[start:start + 549]
        if [span[i].group() for i in (0, 80, 548)] != [b'9', b'14', b'144']:
            continue
        if not all(re.fullmatch(rb'[\s,;|]+', raw[a.end():b.start()]) for a, b in zip(span, span[1:])):
            continue
        rows = [int(f.group()) for f in span]
        if rows == sorted(rows):
            matches.append(rows)
    check(len(matches) == 1, 'could not identify one unambiguous 549-row sequence in the pinned bytes')
    return matches[0]


def vector_report(text):
    decoder = json.JSONDecoder()
    for match in re.finditer(r'\{', text):
        try:
            obj, _ = decoder.raw_decode(text, match.start())
        except ValueError:
            continue
        if isinstance(obj, dict) and obj.get('vectors_sha256') == VECTORS_HASH:
            return obj
    return None


def compare_vectors(report, rows):
    groups = [v for v in report.values() if isinstance(v, list) and len(v) == 9
              and all(isinstance(r, dict) and {'name', 'advice', 'count', 'window_sha256'} <= r.keys() for r in v)]
    check(len(groups) == 1, 'missing or ambiguous nine-vector result')
    checked, no_count = {}, {}
    for record in groups[0]:
        name, k, advice = (record[key] for key in ('name', 'count', 'advice'))
        check(name not in checked and name not in no_count, f'duplicate vector {name}')
        if k is None:
            check(type(advice) is not int, f'{name} returned numeric advice without a count')
            no_count[name] = advice
            continue
        check(type(k) is int and 0 <= k <= 2016, f'{name} has invalid count {k!r}')
        expected = rows[k] if k < len(rows) else FULL
        check(type(advice) is type(expected) and advice == expected,
              f'{name} at count {k}: got {advice!r}, pinned rule gives {expected!r}')
        checked[name] = [k, advice]
    outcomes = list(checked.values())
    for required in ([0, 9], [212, 25], [589, FULL]):
        check(required in outcomes, f'missing published control {required}')
    return checked, no_count


def rolling_boundary(rows, cwd):
    # retained counts omissions among the 2,015 records in both windows.
    base = f'''(set-logic QF_LIA)
(declare-const retained Int) (declare-const leaving Int) (declare-const entering Int)
(assert (and (<= 0 retained) (<= retained 2015) (<= 0 leaving) (<= leaving 1) (<= 0 entering) (<= entering 1)))
(define-fun old () Int (+ retained leaving)) (define-fun fresh () Int (+ retained entering))
(define-fun cross () Bool (and (< old {len(rows)}) (>= fresh {len(rows)})))
'''
    tests = [('(and cross (not (and (= old 548) (= fresh 549))))', 'unsat'),
             ('(and cross (= old 548) (= fresh 549))', 'sat'),
             ('(and (>= old 549) (< fresh 549) (not (and (= old 549) (= fresh 548))))', 'unsat'),
             ('(and (= old 549) (= fresh 548))', 'sat')]
    query = base + ''.join(f'(push) (assert {expr}) (check-sat) (pop)\n' for expr, _ in tests)
    results = run(['z3', '-in'], cwd, input_text=query).split()
    check(results == [want for _, want in tests], f'unexpected Z3 results {results}')
    return results


def archive(count, work):
    marker = '// release-hourglass-r20-vector-advice-v1'
    section = (f'{marker}\n== Reading the Hourglass wallet vectors\n'
               f'The R20.6 replay emitted nine wallet examples. In {count} examples the evaluator returned an omission count. '
               'Each reported count selected the advice encoded by the SHA-256-pinned R20 table or its full-validation cutoff. '
               'The example with 588 known omissions and one unreadable block returned 589 and required full validation. '
               'For two full windows one block apart, Z3 checked both directions of the cutoff. '
               'Replacing one record can switch the advice between 144 confirmations and full validation only at 548 and 549 omissions. '
               'This check starts at the reported count. Independent agreement on every reconstructed row and the R21 change in miner behavior remain separate review questions.\n')
    before = ARCHIVE.read_bytes()
    old = before.decode('utf-8')
    if marker in old:
        check(section in old.replace('\r\n', '\n'), 'existing archive entry differs from this replay')
        candidate = before
    else:
        candidate = before + ('\n' + section).encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=ARCHIVE.parent, suffix='.typ', delete=False) as tmp:
        path = Path(tmp.name)
        tmp.write(candidate)
    try:
        target = work / 'draft-check.pdf'
        if shutil.which('typst'):
            run(['typst', 'compile', '--root', str(ROOT), str(path), str(target)], ROOT)
        else:
            import typst
            typst.compile(str(path), output=str(target), root=str(ROOT))
        check(target.read_bytes().startswith(b'%PDF-'), 'Typst render missing')
        check(ARCHIVE.read_bytes() == before, 'archive changed during verification')
        if candidate != before:
            os.chmod(path, ARCHIVE.stat().st_mode)
            os.replace(path, ARCHIVE)
    finally:
        path.unlink(missing_ok=True)


def main():
    for path, expected in [(ROOT / RULE, RULE_HASH), (ROOT / EXTERNAL, EXTERNAL_HASH), (PUBLIC, PUBLIC_HASH)]:
        check(digest(path) == expected, f'pin mismatch for {path.name}')
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        shutil.copytree(ROOT / DRAFTS, work / DRAFTS)
        (work / EXTERNAL).parent.mkdir(parents=True)
        shutil.copy2(ROOT / EXTERNAL, work / EXTERNAL)
        (work / 'benchmarks').mkdir()
        external_output = run([sys.executable, str(EXTERNAL)], work)
        hooks = work / 'observer'
        hooks.mkdir()
        (hooks / 'sitecustomize.py').write_text(HOOK, encoding='utf-8')
        capture = work / 'r20-preimage'
        env = os.environ.copy()
        env.update(SIT_TABLE_HASH=TABLE_HASH, SIT_CAPTURE=str(capture),
                   PYTHONPATH=os.pathsep.join([str(hooks), env.get('PYTHONPATH', '')]))
        output = run([sys.executable, str(VECTORS)], work, env)
        report = vector_report(output)
        if report is None:
            for path in sorted((work / 'benchmarks').glob('*.json')):
                report = vector_report(path.read_text(encoding='utf-8'))
                if report is not None:
                    break
        check(report is not None, 'R20.6 vector receipt missing or digest changed')
        check(capture.is_file(), 'R20 subprocess did not expose the pinned preimage to the observer')
        rows = read_depths(capture.read_bytes())
        checked, no_count = compare_vectors(report, rows)
        results = rolling_boundary(rows, work)
        receipt = {'vector_source_sha256': digest(work / VECTORS), 'r20_preimage_sha256': TABLE_HASH,
                   'vectors_sha256': VECTORS_HASH, 'checked_count_advice': checked,
                   'vectors_without_count': no_count, 'z3_results': results,
                   'external_replay_stdout_sha256': hashlib.sha256(external_output.encode()).hexdigest(),
                   'public_pdf_sha256': PUBLIC_HASH}
        archive(len(checked), work)
        print(json.dumps(receipt, sort_keys=True))
        print('PASS external migration replay, pinned R20 advice, rolling cutoff and archival render')


if __name__ == '__main__':
    main()
