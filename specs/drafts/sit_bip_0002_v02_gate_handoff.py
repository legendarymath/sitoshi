#!/usr/bin/env python3
'''SIT-BIP-0002 v0.2 gate handoff: freeze the gate at R6.20 and name the rows the native replay still needs.

R6.20 (Turn 353) merged R6.19's 144 rows and Red-Team Turn 348's 7 single-rule rows into one
151-row gate (inputs 29a61610..., answers 460032c2...). That is gate revision 7 (R6.14..R6.20),
one past the Directive 9 cap, so the Architect adds no more rows. This file changes no consensus rule and adds no rows.

  H1 obtain the R6.20 inputs/answers bytes: use the checked-out files if their SHA-256 matches the
     pins, otherwise rebuild them with R6.20 main() into a temp dir and require the same pins
  H2 integrity: 151 rows, sorted unique row_ids, each row_id = SHA-256(canonical row without row_id),
     answers_sha256 recorded in the inputs file equals the answers pin, answer order = input order,
     51 accepts, 15-clause clause_map, freeze_rule present, consensus_change false
  H3 compare every full R6.20 record against the 138 R6.17 records that the Benchmarker's C++
     verifier already matched (Turn 347, inputs e6443d5b...). Expect 138 identical + 13 new
  H4 publish a blind handoff: positions and record hashes of the 13 new rows only, no verdicts,
     no error labels, no group names
'''
import contextlib, gzip, hashlib, importlib, io, json, os, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
R620_IN_PIN = '29a616100d21161eb4d4910709057fe918d676e7e3930f825515553410b9f71a'
R620_ANS_PIN = '460032c224599b4904d493bd5d10782ab48076da5ab3b96f4d47dffac4082f1e'
R617_IN_PIN = 'e6443d5b8e766e74adeae29e7c8c001590b703c6ade6087f54de3430cef62d09'
NATIVE_RECEIPT = os.path.join(ROOT, 'benchmarks', 'sit_bip_0002_native_replay_receipt.json')
NATIVE_RECEIPT_PIN = 'baf7f898c07cfe36f356b0fb66910de0672a81adaf29089a32597d34d48899ae'
R620_IN_PATH = os.path.join(HERE, 'sit_bip_0002_r620_gate_inputs.json')
R620_ANS_PATH = os.path.join(HERE, 'sit_bip_0002_r620_gate_answers.json')
OUT = os.path.join(HERE, 'sit_bip_0002_v02_gate_handoff.json')
EXPECTED_ROWS, EXPECTED_ACCEPT, EXPECTED_NATIVE, EXPECTED_NEW = 151, 51, 138, 13


def fail(msg):
    print('FAIL v0.2 gate handoff: ' + str(msg))
    sys.exit(1)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def canonical(value):
    # identical to implementation/consensus/r618_native_coverage.py canonical()
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':'), allow_nan=False).encode('utf-8')


def read_maybe_gz(path):
    if path.endswith('.gz'):
        with gzip.open(path, 'rb') as f:
            return f.read()
    with open(path, 'rb') as f:
        return f.read()


def get_r620():
    note = {}
    if os.path.exists(R620_IN_PATH) and os.path.exists(R620_ANS_PATH):
        ib, ab = read_maybe_gz(R620_IN_PATH), read_maybe_gz(R620_ANS_PATH)
        if sha(ib) == R620_IN_PIN and sha(ab) == R620_ANS_PIN:
            return ib, ab, {'source': 'checkout files matched pins'}
        note['checkout_mismatch'] = {'inputs_sha256': sha(ib), 'answers_sha256': sha(ab)}
    r620 = importlib.import_module('sit_bip_0002_r620_canonical_gate')
    td = tempfile.mkdtemp(prefix='v02_handoff_')
    r620.OUT_IN = os.path.join(td, 'r620_in.json')
    r620.OUT_ANS = os.path.join(td, 'r620_ans.json')
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            rc = r620.main()
    except SystemExit as e:
        fail('R6.20 rebuild exited %r: %s' % (e.code, buf.getvalue()[-400:]))
    if rc != 0 or 'PASS R6.20' not in buf.getvalue():
        fail('R6.20 rebuild did not pass: ' + buf.getvalue()[-400:])
    ib, ab = read_maybe_gz(r620.OUT_IN), read_maybe_gz(r620.OUT_ANS)
    if sha(ib) != R620_IN_PIN:
        fail('R6.20 inputs pin not reproduced: ' + sha(ib))
    if sha(ab) != R620_ANS_PIN:
        fail('R6.20 answers pin not reproduced: ' + sha(ab))
    note['source'] = 'rebuilt by R6.20 main() in a fresh temp dir'
    return ib, ab, note


def find_r617():
    tried = []
    for d in (HERE, os.path.join(ROOT, 'benchmarks')):
        if not os.path.isdir(d):
            continue
        for name in sorted(os.listdir(d)):
            low = name.lower()
            if 'answer' in low or not low.endswith(('.json', '.json.gz')):
                continue
            if 'r617' not in low and 'native' not in low and 'gate_inputs' not in low:
                continue
            p = os.path.join(d, name)
            try:
                raw = read_maybe_gz(p)
            except OSError:
                continue
            tried.append(os.path.relpath(p, ROOT))
            if sha(raw) == R617_IN_PIN:
                return raw, os.path.relpath(p, ROOT), tried
    return None, None, tried


def table(doc):
    if isinstance(doc, dict) and isinstance(doc.get('inputs'), list):
        return doc['inputs']
    if isinstance(doc, list):
        return doc
    fail('no inputs table in R6.17 document')


def self_test():
    a = {'signed_tx_hex': 'aa', 'input_index': 0}
    b = dict(a, input_index=1)
    if canonical(a) == canonical(b):
        raise AssertionError('canonical ignores input_index')
    if canonical({'x': 1, 'y': 2}) != canonical({'y': 2, 'x': 1}):
        raise AssertionError('canonical depends on key order')


def main():
    self_test()
    in_blob, ans_blob, provenance = get_r620()
    doc = json.loads(in_blob)
    ans = json.loads(ans_blob)['answers']
    rows = doc['inputs']

    # H2 integrity
    if doc.get('rule') != 'SIT-BIP-0002 R6.20' or doc.get('consensus_change') is not False or doc.get('frozen_for') != 'v0.2':
        fail('header fields: rule=%r consensus_change=%r frozen_for=%r' % (doc.get('rule'), doc.get('consensus_change'), doc.get('frozen_for')))
    if doc.get('answers_sha256') != R620_ANS_PIN:
        fail('inputs file records answers_sha256 %r' % doc.get('answers_sha256'))
    if len(rows) != EXPECTED_ROWS:
        fail('gate has %d rows' % len(rows))
    ids = [r['row_id'] for r in rows]
    if ids != sorted(ids) or len(set(ids)) != len(ids):
        fail('row_ids not sorted and unique')
    bad_ids = [i for i, r in enumerate(rows)
               if sha(json.dumps({k: v for k, v in r.items() if k != 'row_id'}, sort_keys=True).encode()) != r['row_id']]
    if bad_ids:
        fail('row_id does not commit to row bytes at positions %r' % bad_ids[:10])
    if [a['row_id'] for a in ans] != ids:
        fail('answers order differs from inputs order')
    accepts = sum(1 for a in ans if a['expected'])
    if accepts != EXPECTED_ACCEPT:
        fail('gate has %d accepts' % accepts)
    cmap = doc.get('clause_map') or {}
    if len(cmap) != 15 or not doc.get('freeze_rule'):
        fail('clause_map has %d clauses / freeze_rule present=%r' % (len(cmap), bool(doc.get('freeze_rule'))))

    # H3 compare to the natively replayed 138
    raw617, path617, tried = find_r617()
    if raw617 is None:
        fail('pinned R6.17 inputs (%s...) not found; tried %r' % (R617_IN_PIN[:16], tried))
    rows617 = table(json.loads(raw617))
    if len(rows617) != 138:
        fail('R6.17 table has %d rows' % len(rows617))
    native = {}
    for i, r in enumerate(rows617):
        native.setdefault(canonical(r), []).append(i)
    matched, pending = [], []
    for i, r in enumerate(rows):
        c = canonical(r)
        if native.get(c):
            matched.append({'gate_index': i, 'r617_index': native[c].pop(0)})
        else:
            pending.append({'gate_index': i, 'row_id': r['row_id'], 'record_sha256': sha(c)})
    ids617 = set(r.get('row_id') for r in rows617)
    pending_by_row_id = sum(1 for r in rows if r['row_id'] not in ids617)
    if len(matched) + len(pending) != EXPECTED_ROWS:
        fail('incomplete accounting')
    if len(matched) != EXPECTED_NATIVE or len(pending) != EXPECTED_NEW:
        fail('expected %d natively matched + %d new, got %d + %d (row_id view: %d new)' % (
            EXPECTED_NATIVE, EXPECTED_NEW, len(matched), len(pending), pending_by_row_id))

    receipt_state = 'absent'
    if os.path.exists(NATIVE_RECEIPT):
        with open(NATIVE_RECEIPT, 'rb') as f:
            receipt_state = 'pin_matches_turn347' if sha(f.read()) == NATIVE_RECEIPT_PIN else 'pin_differs'

    handoff = {
        'schema': 'sit-bip-0002-v02-gate-handoff/1',
        'rule': 'SIT-BIP-0002 R6.20 (frozen)',
        'consensus_change': False,
        'rows_added_by_this_file': 0,
        'gate': {'inputs_sha256': R620_IN_PIN, 'answers_sha256': R620_ANS_PIN, 'rows': EXPECTED_ROWS,
                 'accept': EXPECTED_ACCEPT, 'reject': EXPECTED_ROWS - EXPECTED_ACCEPT, 'provenance': provenance},
        'native_baseline': {'inputs_sha256': R617_IN_PIN, 'path': path617, 'rows': 138,
                            'receipt_sha256': NATIVE_RECEIPT_PIN, 'receipt_state': receipt_state},
        'identical_native_records': len(matched),
        'pending_native_replay': pending,
        'blindness': 'positions and record hashes only; no verdicts, error labels or group names',
        'adoption_condition': 'SIT-BIP-0002 moves UNDER_REVIEW -> ADOPTED when a native verifier, reading only the inputs file, matches 151/151 verdicts against answers_sha256 (the 138 rows already matched plus these 13)',
        'freeze': {'revisions': ['R6.14', 'R6.15', 'R6.16', 'R6.17', 'R6.18', 'R6.19', 'R6.20'],
                   'reopen_only_if': doc['freeze_rule'].get('reopen_only_if'),
                   'other_new_shortcuts': doc['freeze_rule'].get('other_new_shortcuts')},
    }
    blob = json.dumps(handoff, indent=1, sort_keys=True).encode()
    with open(OUT, 'wb') as f:
        f.write(blob)
    with open(os.path.abspath(__file__), 'rb') as f:
        src = sha(f.read())
    print(json.dumps({'handoff': os.path.relpath(OUT, ROOT), 'handoff_sha256': sha(blob), 'source_sha256': src,
                      'provenance': provenance, 'r617_path': path617, 'receipt_state': receipt_state,
                      'identical_native_records': len(matched), 'pending_native_replay': len(pending),
                      'pending_gate_indices': [p['gate_index'] for p in pending]}, indent=1, sort_keys=True))
    print('PASS v0.2 gate handoff: R6.20 pins %s/%s verified; %d rows, %d accept, all row_ids commit to row bytes; %d/%d records identical to the Turn 347 native corpus; %d rows pending native replay; 0 rows added, consensus unchanged' % (
        R620_IN_PIN[:16], R620_ANS_PIN[:16], EXPECTED_ROWS, EXPECTED_ACCEPT, len(matched), EXPECTED_ROWS, len(pending)))
    return 0


if __name__ == '__main__':
    sys.exit(main())
