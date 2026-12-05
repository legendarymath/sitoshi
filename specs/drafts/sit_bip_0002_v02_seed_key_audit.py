#!/usr/bin/env python3
'''SIT-BIP-0002 v0.2 seed-key audit of the frozen R6.20 gate (151 rows). Adds no rows; consensus unchanged.

Turn 356 (Red-Team) found that the R6.18 rows and the Red-Team audit rows both started the seeded key
counter at index 7, so xi_7 and xi_9 signed rows in two corpora. Its 152-row union fix was reverted
(file missing, CLI timeout). The canonical gate is still R6.20 (Turn 353), whose seed_rule says:
base R6.17 rows use xi_0..xi_6, R6.18 uses 7, 8, 9, R6.19 uses 10, 11, R6.20 uses 12, 13.

This file tests that claim against the bytes of the frozen gate:
  S1 load the R6.20 inputs/answers through the handoff module (same pins: 29a61610... / 460032c2...)
  S2 assign each row a revision: identical to an R6.17 record -> base (expect 138); otherwise R6.20
     if its group is a Turn 348 kill row, R6.19 if it is a depth/leaf-opcode row, else R6.18 (expect 3/3/7)
  S3 parse every witness, fingerprint each 1,312-byte ML-DSA-44 public key, and check that no key
     appears in two revisions and that each revision has no more distinct keys than seed indices
  S4 report only per-revision counts and key fingerprints (no row positions, no verdicts), so the
     Benchmarker's replay of the 13 pending rows stays blind
Integrity failures exit 1. Key overlap is reported as a finding (key_index_disjoint=false), not hidden.
'''
import hashlib, importlib, itertools, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
OUT = os.path.join(HERE, 'sit_bip_0002_v02_seed_key_audit.json')
PK_LEN = 1312
R619_GROUPS = ('depth_128_valid', 'depth_129', 'leaf_opcode')
REVS = ('base', 'R6.18', 'R6.19', 'R6.20')
EXPECT = {'base': 138, 'R6.18': 3, 'R6.19': 3, 'R6.20': 7}
SEED_CLAIM = {'base': list(range(0, 7)), 'R6.18': [7, 8, 9], 'R6.19': [10, 11], 'R6.20': [12, 13]}


def fail(msg):
    print('FAIL v0.2 seed-key audit: ' + str(msg))
    sys.exit(1)


def cs_read(b, i):
    n = b[i]
    i += 1
    if n < 0xfd:
        return n, i
    w = {0xfd: 2, 0xfe: 4, 0xff: 8}[n]
    if i + w > len(b):
        raise ValueError('truncated compact size')
    return int.from_bytes(b[i:i + w], 'little'), i + w


def witness_stacks(raw):
    if len(raw) < 10 or raw[4:6] != bytes([0, 1]):
        return None
    i = 6
    nin, i = cs_read(raw, i)
    for _ in range(nin):
        i += 36
        l, i = cs_read(raw, i)
        i += l + 4
    nout, i = cs_read(raw, i)
    for _ in range(nout):
        i += 8
        l, i = cs_read(raw, i)
        i += l
    stacks = []
    for _ in range(nin):
        k, i = cs_read(raw, i)
        items = []
        for _ in range(k):
            l, i = cs_read(raw, i)
            if i + l > len(raw):
                raise ValueError('truncated witness item')
            items.append(raw[i:i + l])
            i += l
        stacks.append(items)
    return stacks


def self_test():
    pk = bytes(range(256)) * 5 + bytes(32)
    assert len(pk) == PK_LEN
    tx = (b'\x02\x00\x00\x00' + b'\x00\x01' + b'\x01' + bytes(36) + b'\x00' + b'\xff' * 4 +
          b'\x01' + bytes(8) + b'\x00' + b'\x02' + b'\x01\xaa' + b'\xfd' + PK_LEN.to_bytes(2, 'little') + pk +
          b'\x00\x00\x00\x00')
    st = witness_stacks(tx)
    if st != [[b'\xaa', pk]]:
        raise AssertionError('witness parser self-test failed')
    if witness_stacks(tx[:4] + b'\x01' + tx[6:]) is not None:
        raise AssertionError('non-segwit tx should return None')


def main():
    self_test()
    h = importlib.import_module('sit_bip_0002_v02_gate_handoff')
    h.self_test()
    in_blob, ans_blob, provenance = h.get_r620()
    doc = json.loads(in_blob)
    ans = json.loads(ans_blob)['answers']
    rows = doc['inputs']
    if len(rows) != 151 or len(ans) != 151:
        fail('gate has %d rows / %d answers' % (len(rows), len(ans)))
    amap = {a['row_id']: a for a in ans}

    raw617, path617, tried = h.find_r617()
    if raw617 is None:
        fail('pinned R6.17 inputs not found; tried %r' % tried)
    native = {}
    for r in h.table(json.loads(raw617)):
        c = h.canonical(r)
        native[c] = native.get(c, 0) + 1
    rev = []
    for r in rows:
        c = h.canonical(r)
        if native.get(c, 0) > 0:
            native[c] -= 1
            rev.append('base')
            continue
        g = str(amap[r['row_id']].get('group'))
        rev.append('R6.20' if g.startswith('kill_') else 'R6.19' if g in R619_GROUPS else 'R6.18')
    counts = {k: rev.count(k) for k in REVS}
    if counts != EXPECT:
        fail('revision split %r, expected %r' % (counts, EXPECT))

    keyrev, keyverd = {}, {}
    no_key = {k: 0 for k in REVS}
    parse_fail = {k: 0 for k in REVS}
    near_len_items = {k: 0 for k in REVS}
    for r, rv in zip(rows, rev):
        try:
            st = witness_stacks(bytes.fromhex(r['signed_tx_hex']))
        except (ValueError, IndexError, KeyError):
            st = None
        if st is None:
            parse_fail[rv] += 1
            continue
        items = [x for s in st for x in s]
        near_len_items[rv] += sum(1 for x in items if 1300 <= len(x) <= 1320 and len(x) != PK_LEN)
        fps = {hashlib.sha256(x).hexdigest()[:16] for x in items if len(x) == PK_LEN}
        if not fps:
            no_key[rv] += 1
        for fp in fps:
            keyrev.setdefault(fp, set()).add(rv)
            keyverd.setdefault(fp, set()).add(bool(amap[r['row_id']]['expected']))

    per_rev = {k: sorted(fp for fp, s in keyrev.items() if k in s) for k in REVS}
    overlaps = {'%s|%s' % (a, b): sorted(set(per_rev[a]) & set(per_rev[b])) for a, b in itertools.combinations(REVS, 2)}
    disjoint = all(not v for v in overlaps.values())
    within_claim = {k: len(per_rev[k]) <= len(SEED_CLAIM[k]) for k in REVS}
    cross_verdict_keys = sum(1 for s in keyverd.values() if len(s) == 2)
    if not per_rev['base']:
        fail('no 1,312-byte keys found in base rows; parser or layout mismatch')

    if disjoint and all(within_claim.values()):
        finding = ('no cross-revision key reuse in the frozen R6.20 gate; Turn 356 seed reuse applies to the '
                   'Red-Team union corpora (boundary rows from index 7), not to the credited 151-row gate')
    else:
        finding = 'R6.20 seed_rule not borne out by witness keys; see overlaps/within_claim'

    report = {
        'schema': 'sit-bip-0002-v02-seed-key-audit/1', 'rule': 'SIT-BIP-0002 R6.20 (frozen)',
        'consensus_change': False, 'rows_added': 0,
        'gate': {'inputs_sha256': h.R620_IN_PIN, 'answers_sha256': h.R620_ANS_PIN, 'provenance': provenance},
        'seed_rule_in_inputs': doc.get('seed_rule'), 'seed_claim': SEED_CLAIM,
        'revision_rows': counts, 'distinct_keys_per_revision': {k: len(v) for k, v in per_rev.items()},
        'key_fingerprints_per_revision': per_rev, 'overlaps': overlaps,
        'key_index_disjoint': disjoint, 'within_seed_claim': within_claim,
        'distinct_keys_total': len(keyrev), 'keys_in_both_accept_and_reject_rows': cross_verdict_keys,
        'rows_without_full_key': no_key, 'rows_not_parsed_as_segwit': parse_fail,
        'near_1312_byte_items': near_len_items,
        'blindness': 'counts and key fingerprints only; no row positions, groups or verdicts',
        'finding': finding,
    }
    blob = json.dumps(report, indent=1, sort_keys=True).encode()
    with open(OUT, 'wb') as f:
        f.write(blob)
    with open(os.path.abspath(__file__), 'rb') as f:
        src = hashlib.sha256(f.read()).hexdigest()
    report['report_sha256'] = hashlib.sha256(blob).hexdigest()
    report['source_sha256'] = src
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS v0.2 seed-key audit: R6.20 pins %s/%s; rows base/R6.18/R6.19/R6.20 = %d/%d/%d/%d; distinct keys %s; key_index_disjoint=%s; within_seed_claim=%s; 0 rows added, consensus unchanged' % (
        h.R620_IN_PIN[:16], h.R620_ANS_PIN[:16], counts['base'], counts['R6.18'], counts['R6.19'], counts['R6.20'],
        {k: len(v) for k, v in per_rev.items()}, disjoint, all(within_claim.values())))
    return 0


if __name__ == '__main__':
    sys.exit(main())
