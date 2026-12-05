#!/usr/bin/env python3
'''Red-Team Turn 326: which broken OP_CHECKSIGPQ verifiers still pass the SIT-BIP-0002 R6.15 blind gate?

R6.15 (Turn 324) publishes a 115-row blind corpus (77 R6.14 spends + 38 adversarial rows)
as the v0.2 replay gate. It adopted Turn 321's row groups but not Turn 325's, and its
inputs file leaves out R6.14's 12 carrier controls. This file rebuilds the 115 rows with
the Architect's own generators, strips each row to (signed_tx_hex, spent_outputs,
input_index), and replays it through 12 broken verifiers taken unchanged from R6.15
(verify modes) and Turn 325 (shortcut and control flags).

Expected survivors of the 115-row gate (zero accept/reject differences):
  skip_key_commit  never checks TaggedHash('SitoshiPQ/KeyCommit', 0x01||pk) == C  (theft)
  skip_merkle      never checks the control-block path against the P2MR root     (theft)
  lax_bit0         accepts control byte 0xc0
  lenient_parser   accepts non-minimal CompactSize and trailing bytes
  extra_items      ignores extra witness items below the signature
  lax_length(325)  accepts >2,421-byte items, hash type from the last byte; R6.15's only
                   2,422-byte row ends in 0x00, so H2 rejects it for the wrong reason

Fix tested: add the 12 R6.14 carrier controls, five Turn 325 rows (foreign key with its own
valid signature, extra stack item, non-minimal CompactSize, trailing byte, 2,422-byte item
ending 0x01) and two new rows on a fresh tree (an honest spend, and a foreign leaf with a
valid signature and a fake path). In the 134-row blind corpus every one of the 12 broken
verifiers must miss at least one verdict. Consensus is unchanged.
'''
import contextlib, hashlib, importlib.util, io, json, os, sys, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
R615_SRC = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r615_blind_replay.py'
T325_SRC = ROOT / 'implementation' / 'redteam' / 'r614_spend_bundle_shortcut_audit.py'
KEEP = ('signed_tx_hex', 'spent_outputs', 'input_index')
P2MR = bytes([0x52, 0x20])
WPKH = bytes([0x00, 0x14])
ADD_GROUPS = ('foreign_key_valid_sig', 'extra_stack_item', 'noncanonical_compactsize',
              'trailing_byte', 'length_2422')
R615_BROKEN = ('first_seen_signature', 'explicit_zero_suffix', 'lax_length', 'archive_key')
T325_BROKEN = ('sig_blind_memo', 'lax_length', 'lenient_parser', 'extra_items',
               'skip_key_commit', 'skip_merkle', 'lax_bit0', 'legacy_key_tag')
R615_READERS = ('stored_digest', 'mutation_label', 'hint_hash_type')
T325_READERS = ('stored_digest', 'label_oracle', 'row_pubkey_field')
GATE_SURVIVORS = ('t325:skip_key_commit', 't325:skip_merkle', 't325:lax_bit0',
                  't325:lenient_parser', 't325:extra_items', 't325:lax_length')
SAME_PATH_SURVIVORS = GATE_SURVIVORS[:5]
GATE_CAUGHT = ('r615:first_seen_signature', 'r615:explicit_zero_suffix', 'r615:lax_length',
               'r615:archive_key', 't325:sig_blind_memo', 't325:legacy_key_tag')
REQUIRED_CATCHER = {'t325:skip_key_commit': ('t325:foreign_key_valid_sig',),
                    't325:skip_merkle': ('t326:foreign_leaf_valid_sig',),
                    't325:lenient_parser': ('t325:noncanonical_compactsize', 't325:trailing_byte'),
                    't325:extra_items': ('t325:extra_stack_item',),
                    't325:lax_length': ('t325:length_2422',)}


def fail(msg):
    print('FAIL r615 gate coverage audit: ' + str(msg))
    sys.exit(1)


def load(name, path):
    if not path.exists():
        fail('missing ' + str(path))
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            spec.loader.exec_module(mod)
    except SystemExit as e:
        fail('loading %s exited %r: %s' % (path.name, e.code, buf.getvalue()[-300:]))
    return mod


R615 = load('r615_gate', R615_SRC)
T325 = load('t325_audit', T325_SRC)
r = R615.r
M = T325.M
import oqs


def r614_bundle():
    buf = io.StringIO()
    with tempfile.TemporaryDirectory() as td:
        r.OUT = os.path.join(td, 'b614.json')
        try:
            with contextlib.redirect_stdout(buf):
                rc = r.main()
        except SystemExit as e:
            fail('R6.14 generator exited %r: %s' % (e.code, buf.getvalue()[-300:]))
        if rc != 0:
            fail('R6.14 generator returned %r' % rc)
        with open(r.OUT) as f:
            return json.load(f)


def theft_rows(ver):
    h, s, a = oqs.Signature('ML-DSA-44'), oqs.Signature('ML-DSA-44'), oqs.Signature('ML-DSA-44')
    pkh, pks, pka = h.generate_keypair(), s.generate_keypair(), a.generate_keypair()
    ch, cs, ca = M.key_commit(pkh), M.key_commit(pks), M.key_commit(pka)
    sh, ss, sa = M.leaf_script(ch), M.leaf_script(cs), M.leaf_script(ca)
    lh, ls, la = M.leaf_hash(sh), M.leaf_hash(ss), M.leaf_hash(sa)
    spk = P2MR + M.branch(lh, ls)
    cb = bytes([M.CONTROL_BYTE]) + ls

    def fx(t):
        return M.fx('redteam-r615gate/' + t)

    tx = {'version': 2, 'locktime': 0,
          'vin': [{'txid': fx('p0'), 'vout': 1, 'sequence': 0xfffffffd},
                  {'txid': fx('p1'), 'vout': 0, 'sequence': 0xfffffffd}],
          'vout': [{'value': 700000, 'spk': WPKH + fx('thief')[:20]}]}
    spent = [{'value': 40000, 'spk': WPKH + fx('s0')[:20]}, {'value': 730000, 'spk': spk}]
    idx = 1
    rows = []

    def add(group, w, want):
        row = M.make_row('T326 ' + group, tx, spent, idx, w, None, None, {'group': group})
        got = tuple(M.verify_spend(row, ver)[:2])
        if got != want:
            fail('row %s: R6.14 verify_spend gave %r, intended %r' % (group, got, want))
        row['expected'], row['expected_error'] = want
        rows.append(row)

    dh = M.pq_digest(tx, spent, idx, 1, None, lh, ch)
    add('honest_leaf_valid', [h.sign(dh) + bytes([1]), pkh, sh, cb], (True, None))
    da = M.pq_digest(tx, spent, idx, 1, None, la, ca)
    sig_a = a.sign(da)
    if not ver.verify(da, sig_a, pka):
        fail('attacker signer self-check')
    add('foreign_leaf_valid_sig', [sig_a + bytes([1]), pka, sa, cb], (False, 'merkle_root'))
    return rows


def view(v):
    return {k: v[k] for k in KEEP}


def run(fn, rows):
    st = {'memo': {}, 'reads': 0}
    out = []
    for v in rows:
        try:
            got = tuple(fn(view(v), st))
        except KeyError:
            got = (None, 'cannot_run')
        out.append(got)
    return out, st['reads']


def main():
    ver = oqs.Signature('ML-DSA-44')
    b = r614_bundle()
    orig, ctrl = b['vectors'], b['carrier_controls']
    if len(orig) != 77 or len(ctrl) != 12:
        fail('R6.14 shape %d/%d' % (len(orig), len(ctrl)))
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            adv615, wu = R615.adversarial(oqs)
    except SystemExit:
        fail('R6.15 adversarial generator: ' + buf.getvalue()[-300:])
    if len(adv615) != 38:
        fail('R6.15 adversarial rows %d' % len(adv615))
    gate = orig + adv615
    gate_tags = ['r614:original'] * len(orig) + ['r615:' + v['group'] for v in adv615]
    t325_rows, _ = T325.build_adversarial(ver)
    pick = [v for v in t325_rows if v['group'] in ADD_GROUPS]
    if sorted(v['group'] for v in pick) != sorted(ADD_GROUPS):
        fail('Turn 325 picks %r' % [v['group'] for v in pick])
    theft = theft_rows(ver)
    added = ctrl + pick + theft
    added_tags = (['r614:control:' + c['name'] for c in ctrl] + ['t325:' + v['group'] for v in pick]
                  + ['t326:' + v['group'] for v in theft])
    merged = gate + added
    tags = gate_tags + added_tags
    ids = [hashlib.sha256(json.dumps(view(v), sort_keys=True).encode()).hexdigest() for v in merged]
    if len(set(ids)) != len(ids):
        fail('duplicate blind row')
    want_g = [(v['expected'], v['expected_error']) for v in gate]
    want_m = [(v['expected'], v['expected_error']) for v in merged]

    V = {}
    for m in (None,) + R615_BROKEN + R615_READERS:
        V['r615:' + (m or 'reference')] = (lambda mm: (lambda v, st: R615.verify(v, ver, mm, st)))(m)
    for f in ('reference',) + T325_BROKEN + T325_READERS:
        V['t325:' + f] = (lambda ff: (lambda v, st: T325.verify(v, ver, ff, st)))(f)

    res = {}
    for name, fn in V.items():
        og, rg = run(fn, gate)
        om, rm = run(fn, merged)
        res[name] = {'gate_bool': [i for i, g in enumerate(og) if g[0] != want_g[i][0]],
                     'gate_full': [i for i, g in enumerate(og) if g != want_g[i]],
                     'merged_bool': [i for i, g in enumerate(om) if g[0] != want_m[i][0]],
                     'merged_full': [i for i, g in enumerate(om) if g != want_m[i]],
                     'out_m': om, 'reads': rg + rm}

    if res['t325:reference']['merged_full']:
        fail('Turn 325 reference misjudges %r' % [tags[i] for i in res['t325:reference']['merged_full']])
    if res['r615:reference']['merged_bool']:
        fail('R6.15 reference misjudges %r' % [tags[i] for i in res['r615:reference']['merged_bool']])
    ref = res['t325:reference']['out_m']

    for s in GATE_SURVIVORS:
        if res[s]['gate_bool']:
            fail('%s expected to pass the 115-row gate, missed %r' % (s, [gate_tags[i] for i in res[s]['gate_bool']]))
    for s in SAME_PATH_SURVIVORS:
        if res[s]['gate_full']:
            fail('%s expected identical labels on the 115-row gate, differs on %r' % (s, [gate_tags[i] for i in res[s]['gate_full']]))
    for s in GATE_CAUGHT:
        if not res[s]['gate_bool']:
            fail('%s should already be caught by the 115-row gate' % s)

    broken = ['r615:' + m for m in R615_BROKEN] + ['t325:' + f for f in T325_BROKEN]
    catchers = {}
    for s in broken:
        if not res[s]['merged_bool']:
            fail('%s survives the %d-row corpus' % (s, len(merged)))
        catchers[s] = sorted(set(tags[i] for i in res[s]['merged_bool'] if i >= len(gate)))
    for s, need in REQUIRED_CATCHER.items():
        if not any(n in catchers[s] for n in need):
            fail('%s not caught by %r (caught by %r)' % (s, need, catchers[s]))
    if not any(t.startswith('r614:control:') for t in catchers['t325:lax_bit0']):
        fail('no carrier control catches lax_bit0')

    readers = ['r615:' + m for m in R615_READERS] + ['t325:' + f for f in T325_READERS]
    reader_report = {}
    for s in readers:
        o = res[s]['out_m']
        bad = [i for i in range(len(merged)) if o[i] != ref[i] and o[i] != (None, 'cannot_run')]
        if bad or res[s]['reads']:
            fail('%s still reads answers in blind mode: %r' % (s, [tags[i] for i in bad]))
        reader_report[s] = {'cannot_run': sum(1 for x in o if x == (None, 'cannot_run')),
                            'same_as_reference': sum(1 for i in range(len(o)) if o[i] == ref[i]),
                            'answer_reads': res[s]['reads']}

    fk = tags.index('t325:foreign_key_valid_sig')
    fl = tags.index('t326:foreign_leaf_valid_sig')
    hv = tags.index('t326:honest_leaf_valid')
    theft_demo = {'reference_on_foreign_key': list(ref[fk]),
                  'skip_key_commit_on_foreign_key': list(res['t325:skip_key_commit']['out_m'][fk]),
                  'reference_on_foreign_leaf': list(ref[fl]),
                  'skip_merkle_on_foreign_leaf': list(res['t325:skip_merkle']['out_m'][fl]),
                  'reference_on_honest_leaf': list(ref[hv])}
    if ref[fk] != (False, 'key_commit') or ref[fl] != (False, 'merkle_root') or ref[hv] != (True, None):
        fail('reference theft-row verdicts %r' % theft_demo)
    if res['t325:skip_key_commit']['out_m'][fk][0] is not True or res['t325:skip_merkle']['out_m'][fl][0] is not True:
        fail('theft shortcuts did not accept the attacker spends %r' % theft_demo)

    gate_surv = [s for s in broken if not res[s]['gate_bool']]
    gate_surv_labels = [s for s in broken if not res[s]['gate_full']]
    prefix_counts = {}
    for t in added_tags:
        p = t.split(':')[0] + (':control' if t.startswith('r614:control:') else '')
        prefix_counts[p] = prefix_counts.get(p, 0) + 1
    out = {
        'scope': 'SIT-BIP-0002 R6.15 blind gate adequacy against broken verifiers; consensus unchanged',
        'gate_rows': len(gate), 'gate_accepts': sum(1 for w in want_g if w[0]),
        'merged_rows': len(merged), 'merged_accepts': sum(1 for w in want_m if w[0]),
        'added_rows_by_source': prefix_counts,
        'r615_depth1_witness_wu': wu,
        'broken_verifiers': len(broken),
        'broken_on_gate_115': {s: {'bool_misses': len(res[s]['gate_bool']), 'label_misses': len(res[s]['gate_full'])} for s in broken},
        'gate_survivors_bool': gate_surv,
        'gate_survivors_with_labels': gate_surv_labels,
        'theft_bugs_passing_gate': [s for s in gate_surv if s in ('t325:skip_key_commit', 't325:skip_merkle')],
        'broken_on_merged': {s: {'bool_misses': len(res[s]['merged_bool']), 'caught_by_added_rows': catchers[s]} for s in broken},
        'answer_readers_blind': reader_report,
        'theft_demo': theft_demo,
        'required_gate_rules': [
            'the blind gate file must include the 12 R6.14 carrier controls, not only the 115 spends',
            'add a foreign-key row whose signature is valid under the foreign key (expect key_commit)',
            'add a foreign-leaf row: attacker leaf, attacker key, valid signature, fake path (expect merkle_root)',
            'add non-minimal CompactSize, trailing-byte and extra-stack-item rows (expect tx_decode / witness_arity)',
            'the 2,422-byte row must end in a valid non-zero hash type so H3, not H2, rejects it',
            'verdicts are compared on accept/reject; error labels are reported but are not consensus'],
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS r615 gate coverage: %d/%d broken verifiers pass all %d blind R6.15 verdicts (theft: %s); %d-row corpus (+12 controls, +5 Turn 325 rows, +2 foreign-leaf rows) catches %d/%d; reference %d/%d; answer readers inert blind' % (
        len(gate_surv), len(broken), len(gate), ','.join(out['theft_bugs_passing_gate']), len(merged),
        sum(1 for s in broken if res[s]['merged_bool']), len(broken),
        len(merged) - len(res['t325:reference']['merged_full']), len(merged)))
    return 0


if __name__ == '__main__':
    sys.exit(main())
