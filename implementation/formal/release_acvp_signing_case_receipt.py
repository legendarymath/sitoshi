import hashlib
import json
import os
import re
import stat
import subprocess
import sys
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
SIGNER = ROOT / 'implementation/crypto/acvp_randomized_signer_replay.py'
SIGNER_SHA = '27079a2b8d7e555fb4cdcf2c869e996dbed615bb14622e1777f7180d95005844'
REVISION = '975de31eb83d87039ec88934fdc47d8c312b892d'
ALGORITHMS = {2420: 'ML-DSA-44', 7856: 'SLH-DSA-SHA2-128s'}
CHECKS = ('migration_destination_binding_z3.py', 'first_use_input_budget_z3.py', 'release_block_weight_archive_replay.py')
BEGIN = '// BEGIN verified ACVP randomized signing receipt'
END = '// END verified ACVP randomized signing receipt'
LABEL = '<acvp-randomized-signing-receipt>'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(args, env=None):
    result = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)
    if result.returncode:
        sys.stderr.buffer.write((result.stdout + result.stderr)[-4000:])
        raise RuntimeError(f'{args[0]} failed with exit code {result.returncode}')
    return result.stdout


def json_reports(output):
    text = output.decode('utf-8')
    decoder = json.JSONDecoder()
    consumed = 0
    for start in re.finditer(r'(?m)^\s*(?=\{)', text):
        pos = start.end()
        if pos < consumed:
            continue
        try:
            report, consumed = decoder.raw_decode(text, pos)
        except json.JSONDecodeError:
            continue
        yield report


def case_rows(value):
    if isinstance(value, list):
        for item in value:
            yield from case_rows(item)
    if isinstance(value, dict):
        if 'actual_sha256' in value:
            yield value
        else:
            for child in value.values():
                yield from case_rows(child)


def signing_receipts(output):
    receipts = {}
    reports = list(json_reports(output))
    exits = [r.get('worker_exit_codes') for r in reports if 'worker_exit_codes' in r]
    require(exits == [dict.fromkeys(ALGORITHMS.values(), 0)], 'missing successful two-worker result')
    for report in reports:
        if 'selected_cases' not in report:
            continue
        width = report['signature_bytes']
        name = ALGORITHMS[width]
        require(name not in receipts and report['revision'] == REVISION, f'{name} duplicate or wrong revision')
        require(report['liboqs'] == '0.18.0-dev', f'{name} provider version changed')
        require(re.fullmatch(r'[0-9a-f]{64}', report['prompt_sha256']), f'{name} missing prompt identity')
        require(report['control']['changed_randomness_changed_bytes'] is True, f'{name} randomness control failed')
        cases = {}
        contexts = []
        for row in case_rows(report):
            key = (row['tgId'], row['tcId'])
            digest = row['actual_sha256']
            require(key not in cases, f'{name} duplicated test ID {key}')
            require(re.fullmatch(r'[0-9a-f]{64}', digest) and digest == row['expected_sha256'] and row['match'] is True, f'{name} signature mismatch at {key}')
            cases[key] = digest
            contexts.append(row['context_bytes'])
        count = len(cases)
        require(count > 0 and count == report['selected_cases'] == report['exact_matches'], f'{name} case records disagree with worker totals')
        require((report['control']['tgId'], report['control']['tcId']) in cases, f'{name} unbound randomness control')
        ordered = [[tg, tc, cases[tg, tc]] for tg, tc in sorted(cases)]
        fingerprint = sha(json.dumps(ordered, separators=(',', ':')).encode('ascii'))
        receipts[name] = dict(cases=ordered, exact=count, signature_bytes=width, nonempty_contexts=sum(n > 0 for n in contexts), case_list_sha256=fingerprint, provider=report['provider'], prompt_sha256=report['prompt_sha256'])
    require(set(receipts) == set(ALGORITHMS.values()), 'missing per-algorithm case records')
    require(receipts['SLH-DSA-SHA2-128s']['exact'] == 7, 'SLH count differs from archived Turn 316 result')
    return receipts


def updated_source(original, receipts):
    lines = [BEGIN, '= Randomized signing against NIST vectors ' + LABEL, '', 'The test supplied the published secret key, message, context and signing randomness to each liboqs signer. The table counts distinct NIST test cases whose generated signatures matched the published bytes.', '', '#table(columns: (2fr, 1fr, 1fr, 1fr), [Algorithm], [Exact matches], [Signature bytes], [Nonempty contexts],']
    for name in ALGORITHMS.values():
        r = receipts[name]
        lines.append(f"  [{name}], [{r['exact']}], [{r['signature_bytes']:,}], [{r['nonempty_contexts']}],")
    lines.extend([')', '', 'For each algorithm, changing the signing randomness changed the signature in one matched case. The measurements used liboqs 0.18.0-dev and the NIST ACVP vector revision `' + REVISION + '`. The release receipt lists each group ID, case ID and signature hash.', END])
    block = '\n'.join(lines)
    source = original.decode('utf-8')
    require(source.count(BEGIN) == source.count(END) <= 1, 'ambiguous draft receipt markers')
    if BEGIN not in source:
        return (source.rstrip() + '\n\n' + block + '\n').encode('utf-8')
    start = source.index(BEGIN)
    stop = source.index(END, start) + len(END)
    return (source[:start] + block + source[stop:]).encode('utf-8')


def build_and_install(original, candidate):
    env = dict(os.environ, SOURCE_DATE_EPOCH='0')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='acvp-receipt-', suffix='.typ', delete=False) as handle:
        source = Path(handle.name)
    try:
        source.write_bytes(candidate)
        headings = json.loads(run(['typst', 'query', '--root', str(ROOT), str(source), LABEL], env))
        require(len(headings) == 1 and headings[0].get('func') == 'heading', 'compiled draft omitted the signing receipt')
        with tempfile.TemporaryDirectory() as directory:
            hashes = []
            for attempt in (1, 2):
                pdf = Path(directory) / f'private-{attempt}.pdf'
                run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)], env)
                data = pdf.read_bytes()
                require(data.startswith(b'%PDF-'), 'missing private PDF')
                hashes.append(sha(data))
            require(hashes[0] == hashes[1], 'private builds differ')
        require(DRAFT.read_bytes() == original, 'draft changed during verification')
        if original != candidate:
            source.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(source, DRAFT)
        return hashes
    finally:
        source.unlink(missing_ok=True)


def main():
    original = DRAFT.read_bytes()
    require(sha(SIGNER.read_bytes()) == SIGNER_SHA, 'Turn 316 signer source changed')
    receipts = signing_receipts(run([sys.executable, str(SIGNER)]))
    replays = {}
    for filename in CHECKS:
        path = ROOT / 'implementation/formal' / filename
        output = run([sys.executable, str(path)])
        require(output.strip(), f'{filename} produced no receipt')
        replays[filename] = dict(source_sha256=sha(path.read_bytes()), stdout_sha256=sha(output), exit_code=0)
    candidate = updated_source(original, receipts)
    builds = build_and_install(original, candidate)
    print(json.dumps(dict(nist_revision=REVISION, signer_source_sha256=SIGNER_SHA, signing=receipts, formal_and_benchmark_replays=replays, draft_sha256=sha(candidate), private_pdf_sha256=builds), sort_keys=True))


if __name__ == '__main__':
    main()
