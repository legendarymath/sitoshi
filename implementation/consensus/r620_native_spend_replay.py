"""Blind native replay of the frozen R6.20 P2MR / ML-DSA-44 spend corpus."""
import json
import os
from collections import Counter
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

import r610_native_digest_bench as digest_worker
import r617_native_spend_replay as replay


ROOT = Path(__file__).resolve().parents[2]
DRAFTS = Path('specs/drafts')
INPUT_FILE = 'sit_bip_0002_r620_gate_inputs.json'
ANSWER_FILE = 'sit_bip_0002_r620_gate_answers.json'
INPUT_PIN = '29a616100d21161eb4d4910709057fe918d676e7e3930f825515553410b9f71a'
ANSWER_PIN = '460032c224599b4904d493bd5d10782ab48076da5ab3b96f4d47dffac4082f1e'
RECEIPT = ROOT / 'benchmarks/sit_bip_0002_r620_native_spend_replay.json'
RULE = 'SIT-BIP-0002 R6.20'


def encode(document):
    return json.dumps(document, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()


def fixture_directory(scratch):
    published = ROOT / DRAFTS
    if all((published / name).is_file() for name in (INPUT_FILE, ANSWER_FILE)):
        return published, 'published files'

    # Some checkouts retain only the producer. Run it in a separate process and
    # private source tree because earlier fixture producers write beside themselves.
    tree = scratch / 'producer'
    for relative in (DRAFTS, Path('implementation/redteam')):
        target = tree / relative
        target.mkdir(parents=True)
        for source in (ROOT / relative).glob('*.py'):
            shutil.copyfile(source, target / source.name)
    script = tree / DRAFTS / 'sit_bip_0002_r620_canonical_gate.py'
    with (scratch / 'producer.log').open('w+b') as log:
        result = subprocess.run([sys.executable, '-B', str(script)], cwd=tree,
                                env=dict(os.environ, TMPDIR=str(scratch)), stdout=log,
                                stderr=subprocess.STDOUT, timeout=150, check=False)
        if result.returncode:
            log.seek(max(0, log.tell() - 3000))
            raise RuntimeError('R6.20 fixture rebuild failed\n' + log.read().decode(errors='replace'))
    return tree / DRAFTS, 'isolated seeded rebuild'


def pinned_document(path, pin, schema):
    data = path.read_bytes()
    actual = replay.sha(data)
    replay.require(actual == pin, f'{path.name} SHA-256 {actual}, expected {pin}')
    document = json.loads(data)
    replay.require(document['schema'] == schema and document['rule'] == RULE, 'fixture header mismatch')
    return document


def observe(exe, rows, scratch):
    ids, records = [], []
    for row in rows:
        replay.require(set(row) == {*replay.FIELDS, 'row_id'}, 'unexpected blind input fields')
        rid = replay.row_id(row)
        replay.require(rid == row['row_id'], 'blind row identity mismatch')
        coins = replay.coin_wire(digest_worker, row['spent_outputs'], 'spk_hex')
        # The worker gets no row ID, case name, digest hint, or answer metadata.
        records.append(f"{row['signed_tx_hex']} {coins} {row['input_index']}")
        ids.append(rid)
    replay.require(len(ids) == len(set(ids)) == 151, 'expected 151 distinct blind rows')

    observations = {}
    elapsed = {}
    for rid, line in zip(ids, replay.batch(exe, [], records), strict=True):
        reason, digest, hash_type, annex, ns = line.split()
        called = digest != '-'
        replay.require(called == (reason in ('ok', 'sig_invalid')), f'inconsistent signature trace {rid}')
        if called:
            replay.require(len(bytes.fromhex(digest)) == 32 and annex in ('0', '1'), f'invalid digest trace {rid}')
        else:
            replay.require((hash_type, annex) == ('-1', '-1'), f'unexpected digest metadata {rid}')
        observations[rid] = {'accept': reason == 'ok', 'error': None if reason == 'ok' else reason,
                             'digest': digest if called else None, 'hash_type': int(hash_type) if called else None,
                             'annex': bool(int(annex)) if called else None}
        elapsed[rid] = int(ns)
        replay.require(elapsed[rid] >= 0, f'negative native duration {rid}')

    # Keep timing out of the semantic hash so independent replays can compare it.
    path = scratch / 'blind-observations.json'
    sealed = encode(observations)
    pin = replay.sha(sealed)
    path.write_bytes(sealed)
    recorded = path.read_bytes()
    replay.require(replay.sha(recorded) == pin, 'observation seal mismatch')
    return json.loads(recorded), pin, elapsed


def compare(observed, answers):
    by_id = {row['row_id']: row for row in answers}
    replay.require(len(by_id) == len(answers) and by_id.keys() == observed.keys(), 'answer join mismatch')
    misses = []
    for rid, row in by_id.items():
        got = observed[rid]
        if (got['accept'], got['error']) != (row['expected'], row['expected_error']):
            misses.append({'row_id': rid, 'case': row['name'], 'native': [got['accept'], got['error']],
                           'reference': [row['expected'], row['expected_error']]})
    if misses:
        raise RuntimeError(json.dumps({'mismatch_count': len(misses), 'mismatches': misses}, sort_keys=True))
    accepted = sum(result['accept'] for result in observed.values())
    rejected = len(observed) - accepted
    replay.require((accepted, rejected) == (51, 100), 'frozen verdict totals changed')
    return {'rows': len(observed), 'accepted': accepted, 'rejected': rejected,
            'verdict_matches': len(observed), 'reason_mismatches': 0,
            'native_signature_calls': sum(result['digest'] is not None for result in observed.values())}


def publish(receipt):
    payload = (json.dumps(receipt, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()
    RECEIPT.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.NamedTemporaryFile(dir=RECEIPT.parent, prefix='.r620-', delete=False) as stream:
        pending = Path(stream.name)
    try:
        with pending.open('wb') as stream:
            stream.write(payload)
            stream.flush()
            os.fsync(stream.fileno())
        pending.replace(RECEIPT)
    finally:
        pending.unlink(missing_ok=True)
    return replay.sha(payload)


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-r620-native-') as tmp:
        scratch = Path(tmp)
        fixtures, origin = fixture_directory(scratch)
        inputs = pinned_document(fixtures / INPUT_FILE, INPUT_PIN, 'sit-bip-0002-blind-inputs/1')
        replay.require(inputs['answers_sha256'] == ANSWER_PIN, 'input-to-answer commitment mismatch')
        exe, build = replay.compile_worker(digest_worker, scratch)
        observed, seal, elapsed = observe(exe, inputs['inputs'], scratch)
        answers = pinned_document(fixtures / ANSWER_FILE, ANSWER_PIN, 'sit-bip-0002-blind-answers/1')
        totals = compare(observed, answers['answers'])
        sources = [Path(__file__), Path(replay.__file__), Path(digest_worker.__file__)]
        receipt = dict(totals, schema='sit-bip-0002-r620-native-replay/1', rule=RULE,
                       scope='Frozen P2MR ML-DSA-44 spend fixtures in the standalone C++ verifier.',
                       inputs_sha256=INPUT_PIN, answers_sha256=ANSWER_PIN, observations_sha256=seal,
                       fixture_source=origin, native_build=build, machine=platform.machine(),
                       source_sha256={p.name: replay.sha(p.read_bytes()) for p in sources},
                       reason_counts=dict(Counter(r['error'] or 'accepted' for r in observed.values())),
                       observations=observed, native_elapsed_ns=elapsed,
                       timing_scope='One native call per spend, from transaction parsing through the verdict. Hex decoding and process startup precede the timer.')
        receipt_pin = publish(receipt)
        print(json.dumps(dict(totals, rule=RULE, inputs_sha256=INPUT_PIN, answers_sha256=ANSWER_PIN,
                              observations_sha256=seal, receipt=RECEIPT.relative_to(ROOT).as_posix(),
                              receipt_sha256=receipt_pin), sort_keys=True))


if __name__ == '__main__':
    main()
