#!/usr/bin/env python3
'''SIT-BIP-0002 v0.2 adoption receipt: check that the native C++ replay met the Turn 355 adoption condition.

Adoption condition (sit_bip_0002_v02_gate_handoff.py): a native verifier, reading only the R6.20 inputs file,
matches 151/151 verdicts against answers_sha256, covering the 138 rows matched in Turn 347 plus the 13 pending rows.

Turn 359 (implementation/consensus/r620_native_spend_replay.py) published
benchmarks/sit_bip_0002_r620_native_spend_replay.json and reported 151/151. This file does not rely on the totals
the receipt reports about itself:
  A1 load the R6.20 inputs/answers through the handoff loader (pins 29a61610... / 460032c2...)
  A2 load the native receipt and require that its header pins equal the gate pins
  A3 recompute observations_sha256 from the receipt's observations and require c8bec54d... (the Turn 359 seal)
  A4 join every native observation to the answers file by row_id and recompute matches, totals and reason counts
  A5 load the Turn 355 handoff and require each of its 13 pending row_ids to carry a matching native verdict
  A6 check that each signature trace is consistent: an observation has a digest iff its reason is ok or sig_invalid
Consensus rules change: none. Gate rows added: none.
'''
import contextlib, hashlib, io, json, os, subprocess, sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
import sit_bip_0002_v02_gate_handoff as handoff  # noqa: E402

IN_PIN = handoff.R620_IN_PIN
ANS_PIN = handoff.R620_ANS_PIN
OBS_PIN = 'c8bec54d816638ce0664b6b39b99cd5a1b6a95aae508a5321c93f8bd16b5bf4f'
RECEIPT_PIN_T359 = '892fc125f6f580417907ea71790197ace8321a13a883a6f04f0311e5443668cc'
RECEIPT = os.path.join(ROOT, 'benchmarks', 'sit_bip_0002_r620_native_spend_replay.json')
PRODUCER = os.path.join(ROOT, 'implementation', 'consensus', 'r620_native_spend_replay.py')
OUT = os.path.join(HERE, 'sit_bip_0002_v02_adoption_receipt.json')


def fail(msg):
    print('FAIL v0.2 adoption receipt: ' + str(msg))
    sys.exit(1)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def seal(observations):
    # identical to r620_native_spend_replay.encode()
    return sha(json.dumps(observations, sort_keys=True, separators=(',', ':'), allow_nan=False).encode())


def load_receipt():
    origin = 'turn359 receipt in checkout'
    if not os.path.exists(RECEIPT):
        if not os.path.exists(PRODUCER):
            fail('native receipt and producer both absent')
        r = subprocess.run([sys.executable, '-B', PRODUCER], cwd=os.path.dirname(PRODUCER),
                           capture_output=True, text=True, timeout=200)
        if r.returncode != 0 or not os.path.exists(RECEIPT):
            fail('native replay rerun failed: ' + (r.stdout + r.stderr)[-600:])
        origin = 'native replay rerun on this host'
    with open(RECEIPT, 'rb') as f:
        raw = f.read()
    return json.loads(raw), sha(raw), origin


def load_pending():
    if not os.path.exists(handoff.OUT):
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = handoff.main()
        if rc != 0 or not os.path.exists(handoff.OUT):
            fail('handoff rebuild failed: ' + buf.getvalue()[-400:])
    with open(handoff.OUT, 'rb') as f:
        doc = json.load(f)
    if doc['gate']['inputs_sha256'] != IN_PIN or doc['gate']['answers_sha256'] != ANS_PIN:
        fail('handoff refers to a different gate')
    return doc['pending_native_replay'], doc.get('adoption_condition')


def self_test():
    a = {'x': {'accept': True, 'error': None}}
    b = {'x': {'accept': False, 'error': None}}
    if seal(a) == seal(b):
        raise AssertionError('seal ignores verdict')


def main():
    self_test()
    # A1
    in_blob, ans_blob, prov = handoff.get_r620()
    if sha(in_blob) != IN_PIN or sha(ans_blob) != ANS_PIN:
        fail('gate pins not reproduced')
    rows = json.loads(in_blob)['inputs']
    answers = json.loads(ans_blob)['answers']
    if len(rows) != 151 or len(answers) != 151:
        fail('gate size %d/%d' % (len(rows), len(answers)))
    ans_by_id = {a['row_id']: a for a in answers}
    if set(ans_by_id) != {r['row_id'] for r in rows}:
        fail('inputs/answers row_id sets differ')

    # A2
    rc, rc_sha, origin = load_receipt()
    if rc.get('inputs_sha256') != IN_PIN or rc.get('answers_sha256') != ANS_PIN:
        fail('receipt pins %r/%r' % (rc.get('inputs_sha256'), rc.get('answers_sha256')))
    if rc.get('rule') != 'SIT-BIP-0002 R6.20':
        fail('receipt rule %r' % rc.get('rule'))
    obs = rc.get('observations') or {}

    # A3
    obs_seal = seal(obs)
    if obs_seal != OBS_PIN or rc.get('observations_sha256') != OBS_PIN:
        fail('observation seal %s (receipt says %s), expected %s' % (obs_seal, rc.get('observations_sha256'), OBS_PIN))

    # A4
    if set(obs) != set(ans_by_id):
        fail('native observations cover %d rows; %d gate rows lack one' % (len(obs), len(set(ans_by_id) - set(obs))))
    misses, trace_bad = [], []
    for rid, a in ans_by_id.items():
        o = obs[rid]
        if (o['accept'], o['error']) != (a['expected'], a['expected_error']):
            misses.append(rid)
        # A6
        called = o['digest'] is not None
        if called != (o['error'] in (None, 'sig_invalid')):
            trace_bad.append(rid)
        if called and (len(bytes.fromhex(o['digest'])) != 32 or o['hash_type'] is None):
            trace_bad.append(rid)
    if misses:
        fail('%d native verdict mismatches, e.g. %s' % (len(misses), misses[:3]))
    if trace_bad:
        fail('%d inconsistent signature traces' % len(trace_bad))
    accepted = sum(1 for o in obs.values() if o['accept'])
    calls = sum(1 for o in obs.values() if o['digest'] is not None)
    reasons = dict(Counter(o['error'] or 'accepted' for o in obs.values()))
    if (accepted, 151 - accepted) != (51, 100):
        fail('totals %d/%d' % (accepted, 151 - accepted))
    if rc.get('verdict_matches') != 151 or rc.get('reason_mismatches') != 0 or rc.get('native_signature_calls') != calls:
        fail('receipt self-reported totals disagree with recomputation')
    if rc.get('reason_counts') and rc['reason_counts'] != reasons:
        fail('receipt reason_counts disagree with recomputation')

    # A5
    pending, condition = load_pending()
    if len(pending) != 13:
        fail('handoff lists %d pending rows' % len(pending))
    pend_ok = [p['row_id'] for p in pending if p['row_id'] in obs and
               (obs[p['row_id']]['accept'], obs[p['row_id']]['error']) ==
               (ans_by_id[p['row_id']]['expected'], ans_by_id[p['row_id']]['expected_error'])]
    if len(pend_ok) != 13:
        fail('only %d/13 pending rows natively matched' % len(pend_ok))
    pend_accept = sum(1 for rid in pend_ok if obs[rid]['accept'])

    report = {
        'schema': 'sit-bip-0002-v02-adoption-receipt/1',
        'rule': 'SIT-BIP-0002 R6.20 (frozen)',
        'consensus_change': False, 'rows_added': 0,
        'gate': {'inputs_sha256': IN_PIN, 'answers_sha256': ANS_PIN, 'provenance': prov},
        'native_receipt': {'path': os.path.relpath(RECEIPT, ROOT), 'sha256': rc_sha, 'origin': origin,
                           'matches_turn359_file_pin': rc_sha == RECEIPT_PIN_T359,
                           'observations_sha256': obs_seal, 'machine': rc.get('machine')},
        'recomputed': {'rows': 151, 'verdict_matches': 151, 'reason_mismatches': 0, 'accepted': accepted,
                       'rejected': 151 - accepted, 'native_signature_calls': calls, 'reason_counts': reasons},
        'turn355_pending_rows': {'count': 13, 'natively_matched': len(pend_ok), 'accept': pend_accept,
                                 'reject': 13 - pend_accept},
        'adoption_condition': condition, 'adoption_condition_met': True,
        'release_note': 'Sitoshi-PQ-BTC-v0.2.pdf (Turn 360) states native replay for 138/151 spends; the native receipt covers 151/151. Errata for the Release Editor.',
    }
    blob = json.dumps(report, indent=1, sort_keys=True).encode()
    with open(OUT, 'wb') as f:
        f.write(blob)
    with open(os.path.abspath(__file__), 'rb') as f:
        src = sha(f.read())
    print(json.dumps(dict(report, report_sha256=sha(blob), source_sha256=src), indent=1, sort_keys=True))
    print('PASS v0.2 adoption receipt: R6.20 pins %s/%s; native seal %s recomputed; 151/151 native verdicts and reasons match the answers (%d accept/%d reject, %d signature calls); 13/13 Turn 355 pending rows matched; adoption condition met; 0 rows added, consensus unchanged' % (
        IN_PIN[:16], ANS_PIN[:16], obs_seal[:16], accepted, 151 - accepted, calls))
    return 0


if __name__ == '__main__':
    sys.exit(main())
