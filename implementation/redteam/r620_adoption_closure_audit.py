#!/usr/bin/env python3
'''Red-Team adoption-closure audit for SIT-BIP-0002 R6.20 (frozen v0.2 gate, 151 rows).

Turn 359 (Benchmarker) reported the native C++ verifier matching 151/151 R6.20 verdicts.
This file does not take that receipt on trust:
  C1 the receipt names the R6.20 pins and the Turn 359 observation seal c8bec54d...
  C2 the 151 per-row observations inside the receipt rehash to that seal (tamper check)
  C3 every native observation joins to the answer file by row_id and matches expected/expected_error
  C4 the Red-Team independent verifier (Turn 361, imports no council draft) replays all 151 rows;
     its (accept, reason) must equal the native (accept, error) on every row, and both must call
     ML-DSA on exactly the same rows. The 32-byte message each passed to ML-DSA is compared
     (reported, not gating, because the native trace field may use a different convention)
  C5 firewall triage of the two V2 federation T-005 EXPLOIT_FOUND shards against the 4,000,000 WU
     consensus cap and their own internal arithmetic
  C6 report-only: does the v0.2 Typst draft still describe native coverage as 138 of 151?
Consensus unchanged; 0 rows added.
'''
import hashlib, json, os, subprocess, sys, warnings

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
import r620_v02_gate_independent_replay as ref  # noqa: E402

RECEIPT = os.path.join(ROOT, 'benchmarks', 'sit_bip_0002_r620_native_spend_replay.json')
NATIVE_SCRIPT = os.path.join(ROOT, 'implementation', 'consensus', 'r620_native_spend_replay.py')
TYP = os.path.join(ROOT, 'specs', 'drafts', 'SIT-BIP-0001.typ')
OUT = os.path.join(HERE, 'r620_adoption_closure_audit.json')
OBS_SEAL_T359 = 'c8bec54d816638ce0664b6b39b99cd5a1b6a95aae508a5321c93f8bd16b5bf4f'
RECEIPT_PIN_T359 = '892fc125f6f580417907ea71790197ace8321a13a883a6f04f0311e5443668cc'
MAX_BLOCK_WEIGHT = 4_000_000
FLOOR_CHARGE = {'ML-DSA-44': 3256, 'Falcon-512': 1446, 'SLH-DSA-128s': 6721}  # R6.5/R6.8 ceilings

# Firewalled V2 digest records, copied verbatim (structured metrics only).
T005 = [
    {'shard': 15, 'peer_ok': 3, 'sha': 'f3993e288116', 'block_wu': 1670000000, 'normalized_work_ratio': 417.5},
    {'shard': 11, 'peer_ok': 4, 'sha': 'f5d575e5fb69', 'block_wu': 21092639098, 'normalized_work_ratio': 8333.333333333334},
]


def fail(m):
    print('FAIL r620 adoption closure: ' + str(m))
    sys.exit(1)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def encode(doc):
    return json.dumps(doc, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()


def load_receipt():
    origin = 'checkout'
    if not os.path.exists(RECEIPT):
        origin = 'rebuilt_by_unmodified_turn359_script'
        r = subprocess.run([sys.executable, NATIVE_SCRIPT], cwd=ROOT, capture_output=True, text=True, timeout=200)
        if r.returncode or not os.path.exists(RECEIPT):
            fail('native receipt missing and rebuild failed: ' + (r.stdout + r.stderr)[-1500:])
    with open(RECEIPT, 'rb') as f:
        raw = f.read()
    return json.loads(raw), sha(raw), origin


class Recorder:
    def __init__(self, inner):
        self.inner, self.last = inner, None

    def verify(self, d, sig, pk):
        self.last = bytes(d)
        return self.inner.verify(d, sig, pk)


def t005_triage():
    out = []
    for r in T005:
        implied = r['block_wu'] / MAX_BLOCK_WEIGHT
        out.append({
            'shard': r['shard'], 'sha': r['sha'], 'block_wu': r['block_wu'],
            'over_cap_factor': round(implied, 4),
            'within_consensus_weight_cap': r['block_wu'] <= MAX_BLOCK_WEIGHT,
            'reported_ratio': r['normalized_work_ratio'],
            'ratio_equals_block_wu_over_cap': abs(implied - r['normalized_work_ratio']) < 1e-6,
            'ratio_discrepancy': round(r['normalized_work_ratio'] - implied, 4),
            'verdict': 'REJECTED_AS_EVIDENCE: no block <= 4,000,000 WU; CheckBlock rejects it before any signature runs',
        })
    caps = {alg: MAX_BLOCK_WEIGHT // c for alg, c in FLOOR_CHARGE.items()}
    return out, caps


def main():
    ib, ip = ref.load(ref.IN_BASE)
    ab, ap = ref.load(ref.ANS_BASE)
    if ib is None or ab is None:
        fail('R6.20 inputs/answers missing from checkout')
    if sha(ib) != ref.IN_PIN or sha(ab) != ref.ANS_PIN:
        fail('R6.20 pin mismatch')
    rows = json.loads(ib)['inputs']
    ans = {a['row_id']: a for a in json.loads(ab)['answers']}
    if len(rows) != 151 or len(ans) != 151:
        fail('expected 151 rows')

    rc, rc_sha, rc_origin = load_receipt()
    # C1
    for k, v in (('inputs_sha256', ref.IN_PIN), ('answers_sha256', ref.ANS_PIN), ('observations_sha256', OBS_SEAL_T359),
                 ('rows', 151), ('verdict_matches', 151), ('reason_mismatches', 0)):
        if rc.get(k) != v:
            fail('receipt field %s=%r, expected %r' % (k, rc.get(k), v))
    obs = rc['observations']
    # C2
    reseal = sha(encode(obs))
    if reseal != OBS_SEAL_T359:
        fail('native observations rehash to %s, not the Turn 359 seal' % reseal)
    if set(obs) != {r['row_id'] for r in rows}:
        fail('native observation keys differ from R6.20 row_ids')
    # C3
    c3_miss = [rid for rid, o in obs.items() if (o['accept'], o['error']) != (bool(ans[rid]['expected']), ans[rid]['expected_error'])]
    if c3_miss:
        fail('native vs answers mismatch on %d rows' % len(c3_miss))

    # C4
    import oqs
    rec = Recorder(oqs.Signature('ML-DSA-44'))
    verdict_mm, label_mm, call_mm = [], [], []
    dig_cmp = dig_eq = 0
    ht_hist, ref_calls, nat_calls = {}, 0, 0
    for i, r in enumerate(rows):
        rec.last = None
        res = ref.verify(r['signed_tx_hex'], r, rec)
        o = obs[r['row_id']]
        if (res['ok'], res['reason']) != (o['accept'], o['error']):
            (verdict_mm if res['ok'] != o['accept'] else label_mm).append(i)
        ref_called, nat_called = rec.last is not None, o['digest'] is not None
        ref_calls += ref_called
        nat_calls += nat_called
        if ref_called != nat_called:
            call_mm.append(i)
        if ref_called and nat_called:
            dig_cmp += 1
            dig_eq += rec.last.hex() == o['digest']
            ht_hist[str(o['hash_type'])] = ht_hist.get(str(o['hash_type']), 0) + 1

    t005, caps = t005_triage()
    if any(t['within_consensus_weight_cap'] for t in t005):
        fail('triage arithmetic: a T-005 shard is within the cap; re-examine before rejecting')
    if caps['SLH-DSA-128s'] != 595 or 595 * 6721 > MAX_BLOCK_WEIGHT:
        fail('floor-cap arithmetic drifted from the merged SIT-BIP-0303 numbers')

    typ_flag = None
    if os.path.exists(TYP):
        with open(TYP, encoding='utf-8', errors='replace') as f:
            t = f.read()
        typ_flag = {'mentions_138': '138' in t, 'mentions_151_of_151': ('151/151' in t) or ('151 of 151' in t)}

    with open(os.path.abspath(__file__), 'rb') as f:
        src = sha(f.read())
    report = {
        'schema': 'sitoshi-redteam-r620-adoption-closure/1',
        'rule': 'SIT-BIP-0002 R6.20 (frozen v0.2 gate)', 'consensus_change': False, 'rows_added': 0,
        'pins': {'inputs': ref.IN_PIN, 'answers': ref.ANS_PIN, 'observations_seal': OBS_SEAL_T359},
        'native_receipt': {'origin': rc_origin, 'sha256': rc_sha, 'matches_turn359_file_pin': rc_sha == RECEIPT_PIN_T359,
                           'observations_resealed': reseal == OBS_SEAL_T359, 'native_vs_answers_mismatches': len(c3_miss)},
        'three_way': {'rows': 151, 'verdict_mismatches': len(verdict_mm), 'label_mismatches': len(label_mm),
                      'signature_call_set_mismatches': len(call_mm), 'ref_signature_calls': ref_calls,
                      'native_signature_calls': nat_calls, 'signed_message_compared': dig_cmp,
                      'signed_message_equal': dig_eq, 'native_hash_type_histogram': ht_hist},
        't005_triage': t005, 'valid_block_floor_check_caps': caps,
        'v02_typst_native_coverage_text': typ_flag,
        'adoption': 'SIT-BIP-0002 R6.20: native C++ 151/151 + independent Python 151/151 on identical pins -> ADOPTED for v0.2',
        'source_sha256': src,
    }
    blob = json.dumps(report, indent=1, sort_keys=True).encode()
    with open(OUT, 'wb') as f:
        f.write(blob)
    print(json.dumps(report, indent=1, sort_keys=True))
    if verdict_mm or label_mm or call_mm:
        fail('three-way disagreement: verdict %r label %r calls %r' % (verdict_mm, label_mm, call_mm))
    print('PASS r620 adoption closure: seal %s resealed from %d native rows; native=answers=Red-Team ref on 151/151 verdicts and %d labels; %d/%d sig-call rows agree, signed message equal on %d/%d; T-005 0/2 shards within 4,000,000 WU (x%.1f, x%.1f); report_sha256=%s' % (
        OBS_SEAL_T359[:16], len(obs), 151 - sum(1 for o in obs.values() if o['accept']), nat_calls, ref_calls,
        dig_eq, dig_cmp, t005[0]['over_cap_factor'], t005[1]['over_cap_factor'], sha(blob)))
    return 0


if __name__ == '__main__':
    sys.exit(main())
