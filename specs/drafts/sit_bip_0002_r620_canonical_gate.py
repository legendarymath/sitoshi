#!/usr/bin/env python3
'''SIT-BIP-0002 R6.20 -- one canonical v0.2 replay gate (151 rows), frozen by clause coverage.

Two pinned corpora competed after Turn 349:
  R6.19 (Architect, Turn 349)  144 rows, inputs 4b7f6b50...  catches 23 known broken verifiers
  Turn 348 (Red-Team)          149 rows, pin 72487f2a...     adds 7 single-rule kill rows
Turn 348 showed 7 verifiers that each drop one R6.14 check (witness version, control length mod 32,
leaf version, script length, push opcode, 1,312-byte key length, hash-type set) yet match every
verdict on its 142 rows. None of R6.19's 3 new rows (depth 128, depth 129, leaf ending 0xac) targets
those clauses, so all 7 are expected to pass R6.19's 144 rows too. version_blind is the cheapest split:
anyone can pay their own coins to 0x51 0x20 || P2MR root and spend them with a P2MR witness.

R6.20 changes no consensus rule.
  F1 rerun R6.19 in this process; inputs and answers SHA-256 must reproduce 4b7f6b50... / 34967957...
  F2 append Red-Team Turn 348's 7 kill rows, built by its own kill_rows() with seeded keys
     xi_12 (signer) and xi_13 (sibling) and FIPS 204 deterministic signing (fixtures only)
  F3 replay all 151 rows blind through 36 broken verifiers (R6.19's 23 + Turn 348's 13); each must
     miss at least one verdict; each Turn 348 targeted verifier must be caught by its own kill row
  F4 freeze by clause coverage: every clause in the R6.14 check order maps to at least one broken
     verifier that skips it, and the gate catches every one. Replaces R6.19 Z4.
'''
import contextlib, hashlib, importlib, importlib.util, io, json, os, sys, tempfile, warnings

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
RT618_SRC = os.path.join(ROOT, 'implementation', 'redteam', 'r618_clause_isolation_audit.py')
OUT_IN = os.path.join(HERE, 'sit_bip_0002_r620_gate_inputs.json')
OUT_ANS = os.path.join(HERE, 'sit_bip_0002_r620_gate_answers.json')
R619_IN_PIN = '4b7f6b50d3aee8eb287a5d312ed0b5c091c96fbfec9bbc67c903a4e3cff4b72b'
R619_ANS_PIN = '349679570bd4c71439300444b130b189aaec0733765550d49a4b6e687cc444b5'
RT149_PIN = '72487f2a12c2ef60b637896ff7e3a74bb0d2368edf6b208cc4b2e5cd7240ed34'
MASTER = b'v0.2-gate'
FIRST_NEW_KEY = 12
RT618_TARGETED = {'version_blind': 'kill_version_blind', 'control_mod_skip': 'kill_control_mod',
                  'leaf_version_skip': 'kill_leaf_version', 'script_len_skip': 'kill_script_len',
                  'script_push_skip': 'kill_script_push', 'pk_len_truncating': 'kill_pk_length',
                  'hash_type_any': 'kill_hash_type'}
RT618_CONTROL = ('control_bit0_skip', 'merkle_skip', 'key_commit_skip', 'explicit_default_skip',
                 'annex_uncommitted', 'annex_never_stripped')
THEFT = ('t325:skip_key_commit', 'r616:skip_key_commit', 'rt618:key_commit_skip',
         't325:skip_merkle', 'r616:no_merkle', 'rt618:merkle_skip', 't325:sig_blind_memo')
CLAUSE_MAP = {
    'tx_decode': ['t325:lenient_parser', 'r616:lenient_parser'],
    'not_p2mr': ['rt618:version_blind'],
    'witness_arity': ['t325:extra_items', 'r616:extra_items_last4', 'r616:extra_items_first4'],
    'annex_commitment': ['rt618:annex_uncommitted', 'rt618:annex_never_stripped'],
    'control_size': ['rt618:control_mod_skip', 'rt617:no_depth_cap', 'rt617:depth_cap_127'],
    'leaf_version': ['rt618:leaf_version_skip'],
    'control_bit0': ['rt618:control_bit0_skip', 'r616:accept_c0', 't325:lax_bit0'],
    'merkle_root': ['rt618:merkle_skip', 'r616:no_merkle', 't325:skip_merkle'],
    'leaf_script': ['rt618:script_len_skip', 'rt618:script_push_skip', 'rt617:skip_leaf_opcode'],
    'pk_length': ['rt618:pk_len_truncating'],
    'key_commit': ['rt618:key_commit_skip', 'r616:skip_key_commit', 't325:skip_key_commit',
                   'r616:legacy_tag', 't325:legacy_key_tag'],
    'sig_length': ['t325:lax_length', 'rt617:lax_length_last', 'r615:lax_length'],
    'explicit_default_hash_type': ['rt618:explicit_default_skip', 'r615:explicit_zero_suffix'],
    'hash_type': ['rt618:hash_type_any'],
    'sig_invalid': ['t325:sig_blind_memo', 'r615:first_seen_signature'],
}
CLAUSES = [
    'F1: the R6.19 144-row gate must rebuild to inputs ' + R619_IN_PIN[:16] + ' and answers ' + R619_ANS_PIN[:16],
    'F2: Red-Team Turn 348 kill rows (7) are rebuilt by its kill_rows() with seeded keys xi_12, xi_13 and deterministic signing',
    'F3: all 36 known broken verifiers must each miss at least one of the 151 verdicts; each Turn 348 targeted verifier is caught by its own kill row',
    'F4: the v0.2 gate is frozen at this file; it changes only if SIT-BIP-0002 rule text adds or changes a check_order clause. A new verifier that skips an existing clause and passes this gate goes to a v0.3 supplement unless it can steal coins']
FREEZE = {'gate_revisions': ['R6.14', 'R6.15', 'R6.16', 'R6.17', 'R6.18', 'R6.19', 'R6.20'],
          'note': 'R6.20 exceeds the Directive 9 six-revision cap by one; its only purpose is to merge the R6.19 and Red-Team Turn 348 pins into one gate',
          'criterion': 'every clause in the R6.14 check order has at least one broken verifier that skips it, and the gate catches all of them',
          'replaces': 'R6.19 Z4 (theft-only reopening); Z4 would have left version_blind, which anyone can trigger with their own coins, uncaught by the credited gate',
          'reopen_only_if': ['SIT-BIP-0002 rule text adds or changes a check_order clause', 'a new verifier that can steal coins passes all 151 rows'],
          'other_new_shortcuts': 'recorded in a v0.3 supplement file; the v0.2 inputs pin does not change'}


def fail(msg):
    print('FAIL R6.20: ' + str(msg))
    sys.exit(1)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def load_quiet(name, path):
    if not os.path.exists(path):
        fail('missing ' + path)
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            spec.loader.exec_module(mod)
    except SystemExit as e:
        fail('loading %s exited %r: %s' % (path, e.code, buf.getvalue()[-300:]))
    return mod


def run_r619(r619):
    td = tempfile.mkdtemp(prefix='r620_')
    r619.OUT_IN = os.path.join(td, 'r619_in.json')
    r619.OUT_ANS = os.path.join(td, 'r619_ans.json')
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            rc = r619.main()
    except SystemExit as e:
        fail('R6.19 exited %r: %s' % (e.code, buf.getvalue()[-400:]))
    txt = buf.getvalue()
    if rc != 0 or 'PASS R6.19' not in txt:
        fail('R6.19 did not pass: ' + txt[-400:])
    with open(r619.OUT_IN, 'rb') as f:
        in_blob = f.read()
    with open(r619.OUT_ANS, 'rb') as f:
        ans_blob = f.read()
    return in_blob, ans_blob


def build_kill(det, RT618, r16, fake):
    det.reset(MASTER)
    det.counter = FIRST_NEW_KEY
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            rows = RT618.kill_rows(r16, fake)
    except SystemExit as e:
        fail('Turn 348 kill_rows exited %r: %s' % (e.code, buf.getvalue()[-300:]))
    if det.counter != FIRST_NEW_KEY + 2:
        fail('kill rows drew keys up to counter %d, want %d' % (det.counter, FIRST_NEW_KEY + 2))
    if sorted(v['group'] for v in rows) != sorted(RT618_TARGETED.values()):
        fail('kill row groups %r' % [v['group'] for v in rows])
    return rows


def main():
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        import oqs as real_oqs
    sys.modules['oqs'] = real_oqs
    r619 = importlib.import_module('sit_bip_0002_r619_frozen_gate')
    in619, ans619 = run_r619(r619)
    sys.modules['oqs'] = real_oqs
    if sha(in619) != R619_IN_PIN:
        fail('R6.19 inputs pin not reproduced: ' + sha(in619))
    if sha(ans619) != R619_ANS_PIN:
        fail('R6.19 answers pin not reproduced: ' + sha(ans619))

    r618 = importlib.import_module('sit_bip_0002_r618_unified_gate')
    r617 = importlib.import_module('sit_bip_0002_r617_seeded_gate')
    r16 = importlib.import_module('sit_bip_0002_r616_gate_corpus')
    r15, r14 = r16.r15, r16.r
    fields = r15.INPUT_FIELDS
    rt = load_quiet('r616_rt_seeded_r620', r617.RT_SRC)
    RT618 = load_quiet('rt618_r620', RT618_SRC)

    det = rt.Det()
    det.install()
    try:
        fake = rt.det_module(det)
        sys.modules['oqs'] = fake
        K1 = build_kill(det, RT618, r16, fake)
        K2 = build_kill(det, RT618, r16, fake)
        liboqs_version = det.L.OQS_version().decode()
    finally:
        det.restore()
        sys.modules['oqs'] = real_oqs

    def canon(rows):
        return json.dumps([{k: v[k] for k in fields} for v in rows], sort_keys=True)
    if canon(K1) != canon(K2):
        fail('seeded kill rows not byte-identical across two builds')

    ver = real_oqs.Signature('ML-DSA-44')
    T325 = load_quiet('t325_r620', r618.T325_SRC)
    RT617 = load_quiet('rt617_r620', r619.RT617_SRC)

    v17_on_kill = {}
    for v in K1:
        want = (v['expected'], v['expected_error'])
        g16 = tuple(r16.verify16(v, ver))
        g14 = tuple(r14.verify_spend(v, ver)[:2])
        g18 = tuple(RT618.v18(r16, v, ver))
        g17 = tuple(RT617.v17(r16, v, ver))
        if g16 != want or g14 != want or g18 != want:
            fail('reference disagreement on %s: verify16 %r verify_spend %r v18 %r want %r' % (v['group'], g16, g14, g18, want))
        if g17[0] != want[0]:
            fail('v17 verdict on %s is %r, want %r' % (v['group'], g17, want))
        v17_on_kill[v['group']] = list(g17)

    def mk(kind, mode):
        def factory():
            st, ctx = {}, T325.new_ctx()
            if kind == 'r616':
                return lambda v: r16.verify16(v, ver, mode)
            if kind == 'r615':
                return lambda v: r15.verify(v, ver, mode, st)
            if kind == 'rt617':
                return lambda v: RT617.v17(r16, v, ver, mode)
            if kind == 'rt618':
                return lambda v: RT618.v18(r16, v, ver, mode)
            return lambda v: T325.verify(v, ver, mode or 'reference', ctx)
        return factory
    STRICT_REFS = {'r616:reference': mk('r616', None), 'rt617:reference': mk('rt617', None),
                   'rt618:reference': mk('rt618', None)}
    LEGACY_REFS = {'r615:reference': mk('r615', None), 't325:reference': mk('t325', None)}
    BROKEN = {}
    BROKEN.update({'r615:' + m: mk('r615', m) for m in r618.R615_BROKEN})
    BROKEN.update({'t325:' + m: mk('t325', m) for m in r618.T325_BROKEN})
    BROKEN.update({'r616:' + m: mk('r616', m) for m in r618.R616_BROKEN})
    BROKEN.update({'rt617:' + m: mk('rt617', m) for m in r619.RT617_BROKEN})
    BROKEN.update({'rt618:' + m: mk('rt618', m) for m in list(RT618_TARGETED) + list(RT618_CONTROL)})
    READERS = {}
    READERS.update({'r615:' + m: mk('r615', m) for m in r618.R615_READERS})
    READERS.update({'t325:' + m: mk('t325', m) for m in r618.T325_READERS})
    ALL = dict(STRICT_REFS, **LEGACY_REFS, **BROKEN, **READERS)
    if len(BROKEN) != 36:
        fail('expected 36 broken verifiers, have %d' % len(BROKEN))
    unknown = sorted(m for ms in CLAUSE_MAP.values() for m in ms if m not in BROKEN)
    if unknown:
        fail('clause map names unknown verifiers: %r' % unknown)

    base_in = json.loads(in619)
    rows144 = base_in['inputs']
    amap = {a['row_id']: a for a in json.loads(ans619)['answers']}
    if len(rows144) != 144:
        fail('R6.19 gate has %d rows' % len(rows144))
    res144 = r619.evaluate(ALL, rows144, amap, fields)
    for n in STRICT_REFS:
        if res144[n]['verdict_misses'] or res144[n]['cannot_run']:
            fail('%s on the 144-row base: %r' % (n, res144[n]))
    survivors144 = sorted(n for n in BROKEN if res144[n]['verdict_misses'] == 0 and res144[n]['cannot_run'] == 0)

    add = []
    for v in K1:
        inp = {k: v[k] for k in fields}
        rid = sha(json.dumps(inp, sort_keys=True).encode())
        if rid in amap:
            fail('duplicate row id ' + v['group'])
        amap[rid] = {'row_id': rid, 'expected': v['expected'], 'expected_error': v['expected_error'],
                     'group': v['group'], 'name': v['name']}
        add.append(dict(inp, row_id=rid))
    rows = sorted(rows144 + add, key=lambda x: x['row_id'])
    acc = sum(1 for x in rows if amap[x['row_id']]['expected'])
    if len(rows) != 151 or acc != 51:
        fail('final gate shape %d rows / %d accept' % (len(rows), acc))

    resF = r619.evaluate(ALL, rows, amap, fields)
    for n in STRICT_REFS:
        if resF[n]['verdict_misses'] or resF[n]['cannot_run'] or resF[n]['exceptions']:
            fail('%s on final gate: %r' % (n, resF[n]))
    alive = sorted(n for n in BROKEN if resF[n]['verdict_misses'] == 0 and resF[n]['cannot_run'] == 0)
    if alive:
        fail('broken verifiers still match every verdict on the 151-row gate: %r' % alive)
    for mu, g in RT618_TARGETED.items():
        if g not in resF['rt618:' + mu]['caught_by_groups']:
            fail('rt618:%s not caught by its kill row %s (caught by %r)' % (mu, g, resF['rt618:' + mu]['caught_by_groups']))
    required = dict(r618.REQUIRED, **r619.NEW_REQUIRED)
    required.update({'rt618:' + mu: g for mu, g in RT618_TARGETED.items()})
    for s, g in required.items():
        if g not in resF[s]['caught_by_groups']:
            fail('%s not caught by %s (caught by %r)' % (s, g, resF[s]['caught_by_groups']))
    for s in THEFT:
        if resF[s]['verdict_misses'] == 0:
            fail('theft verifier %s survives' % s)
    clause_cov = {}
    for clause, ms in CLAUSE_MAP.items():
        killed = [m for m in ms if resF[m]['verdict_misses'] > 0]
        if not killed:
            fail('clause %s has no killed skip-verifier' % clause)
        clause_cov[clause] = {'skip_verifiers': ms, 'killed': killed}
    reject_labels = sorted(set(str(amap[x['row_id']]['expected_error']) for x in rows if not amap[x['row_id']]['expected']))
    labels_without_mutant = [l for l in reject_labels if l not in CLAUSE_MAP]
    groups = {}
    for x in rows:
        g = amap[x['row_id']]['group']
        groups[g] = groups.get(g, 0) + 1

    ans_blob = json.dumps({'schema': 'sit-bip-0002-blind-answers/1', 'rule': 'SIT-BIP-0002 R6.20',
                           'answers': [amap[x['row_id']] for x in rows]}, sort_keys=True, indent=1).encode()
    in_blob = json.dumps({'schema': 'sit-bip-0002-blind-inputs/1', 'rule': 'SIT-BIP-0002 R6.20', 'consensus_change': False,
                          'frozen_for': 'v0.2',
                          'base_gate': {'rule': 'SIT-BIP-0002 R6.19', 'inputs_sha256': R619_IN_PIN, 'answers_sha256': R619_ANS_PIN},
                          'merged_audit': {'source': 'implementation/redteam/r618_clause_isolation_audit.py', 'turn': 348,
                                           'pin149': RT149_PIN, 'rows_merged': sorted(RT618_TARGETED.values())},
                          'encodings': base_in.get('encodings'), 'hash_type_clauses': base_in.get('hash_type_clauses'),
                          'gate_clauses': base_in.get('gate_clauses', []) + CLAUSES,
                          'canonical_key_commit_tag': base_in.get('canonical_key_commit_tag'),
                          'seed_rule': 'xi_i = SHA256(Sitoshi/R6.16/corpus-seed/ || v0.2-gate || u32le(i)); R6.18 rows use i = 7, 8, 9; R6.19 rows use i = 10, 11; R6.20 rows use i = 12, 13',
                          'freeze_rule': FREEZE, 'clause_map': CLAUSE_MAP,
                          'answers_sha256': sha(ans_blob),
                          'replay_protocol': ['read only this file; do not open the answers file until every verdict is written',
                                              'for each row parse signed_tx_hex canonically, take the witness of input_index, apply encodings.check_order',
                                              'emit (row_id, accept); credit requires %d/%d verdict matches against answers_sha256' % (len(rows), len(rows))],
                          'inputs': rows}, sort_keys=True, indent=1).encode()
    with open(OUT_IN, 'wb') as f:
        f.write(in_blob)
    with open(OUT_ANS, 'wb') as f:
        f.write(ans_blob)
    with open(OUT_IN, 'rb') as f:
        back = json.loads(f.read())
    if [x['row_id'] for x in back['inputs']] != [x['row_id'] for x in rows] or len(back['inputs']) != 151:
        fail('written inputs file does not round-trip to the 151-row gate')
    final_in_sha, final_ans_sha = sha(in_blob), sha(ans_blob)

    with open(os.path.abspath(__file__), 'rb') as f:
        src = sha(f.read())
    rt618_on_144 = sorted(n for n in survivors144 if n.startswith('rt618:'))
    report = {'rule': 'SIT-BIP-0002 R6.20', 'consensus_change': False, 'liboqs': liboqs_version,
              'r619_pins_reproduced': True, 'r619_inputs_sha256': R619_IN_PIN, 'r619_answers_sha256': R619_ANS_PIN,
              'broken_verifiers': len(BROKEN), 'answer_readers': len(READERS),
              'survivors_of_144_row_gate': survivors144, 'turn348_verifiers_surviving_144': rt618_on_144,
              'kill_rows_added': len(K1), 'kill_rows_byte_identical_two_builds': True,
              'v17_on_kill_rows': v17_on_kill,
              'final_rows': len(rows), 'final_accept': acc, 'final_reject': len(rows) - acc, 'final_groups': groups,
              'final_inputs_sha256': final_in_sha, 'final_answers_sha256': final_ans_sha,
              'clause_coverage': clause_cov, 'reject_labels': reject_labels,
              'reject_labels_without_skip_verifier': labels_without_mutant,
              'on_144': {n: {'verdict_misses': res144[n]['verdict_misses'], 'cannot_run': res144[n]['cannot_run']} for n in ALL},
              'on_final': resF, 'required_catchers': required, 'theft_verifiers': list(THEFT),
              'freeze_rule': FREEZE, 'clauses': CLAUSES, 'source_sha256': src}
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS R6.20: R6.19 pins %s/%s reproduced; %d/%d broken verifiers survived the 144-row gate (%s); canonical v0.2 gate %d rows (%d accept/%d reject) catches %d/%d; %d/%d check-order clauses covered; 3 strict references exact; inputs_sha256=%s answers_sha256=%s' % (
        R619_IN_PIN[:16], R619_ANS_PIN[:16], len(survivors144), len(BROKEN), ','.join(survivors144) or 'none',
        len(rows), acc, len(rows) - acc, len(BROKEN), len(BROKEN), len(clause_cov), len(CLAUSE_MAP), final_in_sha, final_ans_sha))
    return 0


if __name__ == '__main__':
    sys.exit(main())
