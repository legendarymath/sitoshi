#!/usr/bin/env python3
'''SIT-BIP-0002 R6.16 -- one 138-row blind gate corpus for the v0.2 native spend replay.

R6.15 (Turn 324) published 115 blind P2MR spends. Turn 325 (Red-Team) found verifier
shortcuts that R6.15's rows cannot see. The worst is an OP_CHECKSIGPQ that never checks
TaggedHash(SitoshiPQ/KeyCommit, 0x01 || pk) == C, which lets anyone spend with their own key.
R6.15 also left R6.14's 12 carrier controls out of the blind file, so a verifier that skips
the Merkle check or accepts control byte 0xc0 matches all 115 rows.

R6.16 changes no consensus rule. It merges everything into one blind gate:
  115 R6.15 rows (row ids unchanged) + 12 R6.14 carrier controls + 11 new rows under a third
  key and P2MR tree: 2 valid, 4 foreign-key spends signed by the foreign key, 2 extra witness
  items (front, end), 2 non-minimal CompactSize counts and 1 trailing byte.

Gate rule G1: v0.2 credits an independent verifier only if, reading the inputs file alone,
its accept/reject verdicts match all 138 rows. Error labels are informative.
Clauses already enforced by the R6.14 reference verifier and now stated explicitly:
  E1 the transaction decodes canonically: minimal CompactSize and no trailing bytes.
  W1 after an optional annex is removed, the P2MR PQ witness has exactly 4 items.
  K1 the key commitment C must equal TaggedHash(SitoshiPQ/KeyCommit, alg_id || pk) before the
     signature is checked.
'''
import contextlib, hashlib, importlib, io, json, os, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
r15 = importlib.import_module('sit_bip_0002_r615_blind_replay')
r = r15.r
OUT_IN = os.path.join(HERE, 'sit_bip_0002_r616_gate_inputs.json')
OUT_ANS = os.path.join(HERE, 'sit_bip_0002_r616_gate_answers.json')
LEGACY_TAG = 'SitPQ/KeyCommit'
NEW_SHORTCUTS = {'skip_key_commit': 'foreign_key_valid_sig', 'lenient_parser': 'noncanonical_encoding',
                 'extra_items_last4': 'extra_item', 'extra_items_first4': 'extra_item',
                 'no_merkle': 'carrier_control', 'accept_c0': 'carrier_control'}
BUG_CONTROLS = ('legacy_tag',)
CLAUSES = ['G1: credit requires accept/reject verdicts matching all 138 blind rows; error labels are informative',
           'E1: the transaction decodes canonically (minimal CompactSize, no trailing bytes)',
           'W1: after removing an optional annex the P2MR PQ witness has exactly 4 items',
           'K1: key_commit == TaggedHash(SitoshiPQ/KeyCommit, alg_id || pk) is checked before the signature']
ANNEX = bytes([0x50]) + b'sitoshi-r616'


def require(cond, msg):
    if not cond:
        print('FAIL R6.16: ' + str(msg))
        sys.exit(1)


class LenientReader(r.Reader):
    def size(self):
        m = self.take(1)[0]
        if m < 0xfd:
            return m
        return int.from_bytes(self.take({0xfd: 2, 0xfe: 4, 0xff: 8}[m]), 'little')


def parse(raw, lenient):
    if not lenient:
        return r.parse_tx(raw)
    rd = LenientReader(raw)
    version = int.from_bytes(rd.take(4), 'little')
    seg = raw[4:6] == bytes([0, 1])
    if seg:
        rd.take(2)
    vin = []
    for _ in range(rd.size()):
        txid = rd.take(32)
        vout = int.from_bytes(rd.take(4), 'little')
        rd.blob()
        vin.append({'txid': txid, 'vout': vout, 'sequence': int.from_bytes(rd.take(4), 'little')})
    vout = []
    for _ in range(rd.size()):
        value = int.from_bytes(rd.take(8), 'little')
        vout.append({'value': value, 'spk': rd.blob()})
    stacks = [[rd.blob() for _ in range(rd.size())] for _ in vin] if seg else [[] for _ in vin]
    locktime = int.from_bytes(rd.take(4), 'little')
    return {'version': version, 'locktime': locktime, 'vin': vin, 'vout': vout}, stacks


def verify16(v, ver, mode=None):
    '''Reference verifier (mode None) and the Turn 325 shortcut / bug modes.'''
    try:
        tx, stacks = parse(bytes.fromhex(v['signed_tx_hex']), mode == 'lenient_parser')
    except ValueError:
        return False, 'tx_decode'
    spent = [{'value': o['value'], 'spk': bytes.fromhex(o['spk_hex'])} for o in v['spent_outputs']]
    if len(spent) != len(tx['vin']):
        return False, 'spent_count'
    idx = v['input_index']
    if not 0 <= idx < len(tx['vin']):
        return False, 'input_index'
    spk = spent[idx]['spk']
    if len(spk) != 34 or spk[:2] != bytes([0x52, 0x20]):
        return False, 'not_p2mr'
    st = list(stacks[idx])
    annex = None
    if len(st) >= 2 and st[-1][:1] == bytes([0x50]):
        annex = st.pop()
    if mode == 'extra_items_last4' and len(st) > 4:
        st = st[-4:]
    if mode == 'extra_items_first4' and len(st) > 4:
        st = st[:4]
    if len(st) != 4:
        return False, 'witness_arity'
    item, pk, script, cb = st
    if len(cb) < 1 or (len(cb) - 1) % 32 or (len(cb) - 1) // 32 > 128:
        return False, 'control_size'
    if cb[0] & 0xfe != r.LEAF_VER:
        return False, 'leaf_version'
    if cb[0] & 1 != 1 and mode != 'accept_c0':
        return False, 'control_bit0'
    h = r.leaf_hash(script, cb[0] & 0xfe)
    for j in range((len(cb) - 1) // 32):
        h = r.branch(h, cb[1 + 32 * j:33 + 32 * j])
    if h != spk[2:] and mode != 'no_merkle':
        return False, 'merkle_root'
    if len(script) != 34 or script[0] != 0x20 or script[33] != r.OP_CHECKSIGPQ:
        return False, 'leaf_script'
    if len(pk) != r.PK_LEN:
        return False, 'pk_length'
    commit = script[1:33]
    tag = LEGACY_TAG if mode == 'legacy_tag' else r.KEY_TAG
    if mode != 'skip_key_commit' and r.tagged(tag, bytes([r.ALG_ID]) + pk) != commit:
        return False, 'key_commit'
    n = len(item)
    if n == r.SIG_LEN:
        ht, sig = 0, item
    elif n == r.SIG_LEN + 1:
        ht, sig = item[-1], item[:-1]
        if ht == 0:
            return False, 'explicit_default_hash_type'
    else:
        return False, 'sig_length'
    if ht not in r.HASH_TYPES:
        return False, 'hash_type'
    d = r.pq_digest(tx, spent, idx, ht, annex, r.leaf_hash(script), commit)
    if d is None:
        return False, 'single_no_output'
    try:
        ok = bool(ver.verify(d, sig, pk))
    except Exception:
        ok = False
    return ok, (None if ok else 'sig_invalid')


def new_rows(oqs):
    sK, sS, sF = [oqs.Signature('ML-DSA-44') for _ in range(3)]
    pkK, pkS, pkF = sK.generate_keypair(), sS.generate_keypair(), sF.generate_keypair()
    require(len({pkK, pkS, pkF}) == 3 and len(pkF) == r.PK_LEN, 'three distinct keys')
    commit = r.key_commit(pkK)
    script = r.leaf_script(commit)
    lh = r.leaf_hash(script)
    sh = r.leaf_hash(r.leaf_script(r.key_commit(pkS)))
    cb = bytes([r.CONTROL_BYTE]) + sh
    spk = bytes([0x52, 0x20]) + r.branch(lh, sh)

    def fx(label):
        return r.tagged('Sitoshi/R6.16/' + label, b'')
    tx = {'version': 2, 'locktime': 1616,
          'vin': [{'txid': fx('prevout0'), 'vout': 1, 'sequence': 0xfffffffd},
                  {'txid': fx('prevout1'), 'vout': 0, 'sequence': 0xfffffffe}],
          'vout': [{'value': 420000, 'spk': bytes([0x52, 0x20]) + fx('out0')},
                   {'value': 579000, 'spk': bytes([0x00, 0x14]) + fx('out1')[:20]}]}
    spent = [{'value': 300000, 'spk': bytes([0x00, 0x14]) + fx('spent0')[:20]},
             {'value': 700000, 'spk': spk}]
    idx = 1
    rows = []

    def add(name, group, w, expected, err):
        rows.append(r.make_row(name, tx, spent, idx, w, expected, err, {'group': group}))
        return rows[-1]

    def signed(signer, ht, annex):
        d = r.pq_digest(tx, spent, idx, ht, annex, lh, commit)
        require(d is not None, 'digest 0x%02x' % ht)
        sig = signer.sign(d)
        require(len(sig) == r.SIG_LEN, 'signature length')
        return sig + (bytes([ht]) if ht else b''), d, sig

    item00, _, _ = signed(sK, 0x00, None)
    base = add('r616_valid_0x00 r616_valid', 'r616_valid', [item00, pkK, script, cb], True, None)
    item81, _, _ = signed(sK, 0x81, ANNEX)
    add('r616_valid_0x81_annex r616_valid', 'r616_valid', [item81, pkK, script, cb, ANNEX], True, None)
    wu = r.witness_bytes([item00, pkK, script, cb])
    for ht, a in ((0x00, 0), (0x01, 1), (0x82, 0), (0x83, 1)):
        annex = ANNEX if a else None
        item, d, sig = signed(sF, ht, annex)
        require(sF.verify(d, sig, pkF) and not sK.verify(d, sig, pkK), 'foreign signature setup')
        add('foreign_key_0x%02x/annex=%d foreign_key_valid_sig' % (ht, a), 'foreign_key_valid_sig',
            [item, pkF, script, cb] + ([annex] if annex else []), False, 'key_commit')
    add('extra_item_front extra_item', 'extra_item', [bytes([1]), item00, pkK, script, cb], False, 'witness_arity')
    add('extra_item_end extra_item', 'extra_item', [item00, pkK, script, cb, bytes([1])], False, 'witness_arity')
    raw = bytes.fromhex(base['signed_tx_hex'])
    require(raw[6] == 2 and raw[89] == 2, 'vin/vout count offsets 6 and 89')
    muts = (('nonminimal_vin_count', raw[:6] + bytes([0xfd, 2, 0]) + raw[7:]),
            ('nonminimal_vout_count', raw[:89] + bytes([0xfe, 2, 0, 0, 0]) + raw[90:]),
            ('trailing_byte', raw + bytes([0])))
    for name, mut in muts:
        rows.append({'name': name + ' noncanonical_encoding', 'group': 'noncanonical_encoding',
                     'input_index': base['input_index'], 'spent_outputs': base['spent_outputs'],
                     'signed_tx_hex': mut.hex(), 'expected': False, 'expected_error': 'tx_decode'})
    return rows, wu


def score(rows, ans, fn):
    vm, tm = [], 0
    for v, a in zip(rows, ans):
        try:
            got = fn(v)
        except KeyError:
            got = (None, 'missing_answer_field')
        if got[0] != a['expected']:
            vm.append(a['group'])
        if tuple(got) != (a['expected'], a['expected_error']):
            tm += 1
    return vm, tm


def main():
    import oqs
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = r15.main()
    require(rc == 0 and 'PASS R6.15' in buf.getvalue(), 'R6.15 base run')
    with open(r15.OUT_IN) as f:
        bin15 = json.load(f)
    with open(r15.OUT_ANS) as f:
        ans15 = {a['row_id']: a for a in json.load(f)['answers']}
    rows15 = []
    for x in bin15['inputs']:
        a = ans15[x['row_id']]
        rows15.append(dict(x, expected=a['expected'], expected_error=a['expected_error'], group=a['group'], name=a['name']))
    require(len(rows15) == 115 and sum(1 for v in rows15 if v['expected']) == 46, 'R6.15 shape')
    orig77 = [v for v in rows15 if v['group'] == 'original']
    require(len(orig77) == 77, 'original 77')
    with open(r.OUT) as f:
        ctrl = [dict(c, group='carrier_control') for c in json.load(f)['carrier_controls']]
    require(len(ctrl) == 12 and sum(1 for c in ctrl if c['expected']) == 1, 'R6.14 carrier controls')
    ver = oqs.Signature('ML-DSA-44')
    new, wu = new_rows(oqs)
    require(len(new) == 11 and sum(1 for v in new if v['expected']) == 2, 'new row shape')
    require(wu == 3808, 'depth-1 P2MR ML-DSA-44 witness should be 3,808 WU, got %s' % wu)
    corpus = rows15 + ctrl + new

    for v in corpus:
        mine = verify16(v, ver)
        require(mine == tuple(r.verify_spend(v, ver)[:2]), 'reference differs from R6.14 verify_spend on ' + v['name'])
        require(mine == (v['expected'], v['expected_error']), 'reference verdict ' + v['name'] + ' ' + str(mine))

    inputs, answers = {}, {}
    for v in corpus:
        inp = {k: v[k] for k in r15.INPUT_FIELDS}
        rid = hashlib.sha256(json.dumps(inp, sort_keys=True).encode()).hexdigest()
        require(rid not in inputs, 'duplicate row id ' + v['name'])
        inputs[rid] = dict(inp, row_id=rid)
        answers[rid] = {'row_id': rid, 'expected': v['expected'], 'expected_error': v['expected_error'],
                        'group': v['group'], 'name': v['name']}
    require(all(v['row_id'] in inputs for v in rows15), 'R6.15 row ids carry over unchanged')
    order = sorted(inputs)
    blind_rows = [inputs[k] for k in order]
    blind_ans = [answers[k] for k in order]
    require(all(set(x) == set(r15.INPUT_FIELDS) | {'row_id'} for x in blind_rows), 'blind rows carry only inputs')

    t0 = time.perf_counter()
    ref_vm, ref_tm = score(blind_rows, blind_ans, lambda v: verify16(v, ver))
    blind_ms = (time.perf_counter() - t0) * 1000.0
    require(not ref_vm and ref_tm == 0, 'blind reference %d verdict / %d tuple mismatches' % (len(ref_vm), ref_tm))

    new_report = {}
    for s, target in NEW_SHORTCUTS.items():
        m15, _ = score(rows15, rows15, lambda v: verify16(v, ver, s))
        require(not m15, '%s should match all 115 R6.15 verdicts (Turn 325 gap), missed %d' % (s, len(m15)))
        mb, _ = score(blind_rows, blind_ans, lambda v: verify16(v, ver, s))
        caught = sorted(set(mb))
        require(target in caught, '%s not caught by %s (caught by %s)' % (s, target, caught))
        new_report[s] = {'r615_115_verdict_misses': 0, 'r616_blind_misses_of_138': len(mb),
                         'caught_by_groups': caught, 'expected_catcher': target}
    bug_report = {}
    for b in BUG_CONTROLS:
        m77, _ = score(orig77, orig77, lambda v: verify16(v, ver, b))
        require(m77, b + ' should fail the original 77')
        bug_report[b] = len(m77)
    old_report = {}
    for s in r15.SHORTCUTS:
        state = {}
        mb, tm = score(blind_rows, blind_ans, lambda v: r15.verify(v, ver, s, state))
        require(mb or tm == 0, 'R6.15 shortcut %s survives the 138-row blind gate' % s)
        old_report[s] = {'blind_misses_of_138': len(mb),
                         'status': 'caught' if mb else 'neutralized_by_blind_format'}

    groups = {}
    for v in corpus:
        groups[v['group']] = groups.get(v['group'], 0) + 1
    ans_blob = json.dumps({'schema': 'sit-bip-0002-blind-answers/1', 'rule': 'SIT-BIP-0002 R6.16', 'answers': blind_ans},
                          sort_keys=True, indent=1).encode()
    in_blob = json.dumps({'schema': 'sit-bip-0002-blind-inputs/1', 'rule': 'SIT-BIP-0002 R6.16', 'consensus_change': False,
                          'encodings': bin15['encodings'], 'hash_type_clauses': r15.HASH_TYPE_CLAUSES,
                          'gate_clauses': CLAUSES, 'canonical_key_commit_tag': r.KEY_TAG,
                          'answers_sha256': hashlib.sha256(ans_blob).hexdigest(),
                          'replay_protocol': ['read only this file; do not open the answers file until every verdict is written',
                                              'for each row parse signed_tx_hex canonically, take the witness of input_index, apply encodings.check_order',
                                              'emit (row_id, accept); credit requires 138/138 verdict matches against answers_sha256'],
                          'inputs': blind_rows}, sort_keys=True, indent=1).encode()
    with open(OUT_IN, 'wb') as f:
        f.write(in_blob)
    with open(OUT_ANS, 'wb') as f:
        f.write(ans_blob)
    with open(os.path.abspath(__file__), 'rb') as f:
        src = hashlib.sha256(f.read()).hexdigest()
    acc = sum(1 for v in corpus if v['expected'])
    report = {'rule': 'SIT-BIP-0002 R6.16', 'consensus_change': False, 'total_rows': len(corpus),
              'accept': acc, 'reject': len(corpus) - acc, 'groups': groups,
              'composition': {'r615_rows': len(rows15), 'r614_carrier_controls': len(ctrl), 'r616_new_rows': len(new)},
              'r615_row_ids_unchanged': len(rows15), 'reference_agrees_with_r614_verify_spend': len(corpus),
              'blind_reference_matches': len(corpus) - len(ref_vm), 'blind_replay_ms_total': round(blind_ms, 3),
              'new_shortcuts': new_report, 'bug_controls_misses_on_original_77': bug_report,
              'r615_shortcuts_on_r616_gate': old_report, 'gate_clauses': CLAUSES,
              'depth1_p2mr_mldsa_witness_wu': wu, 'canonical_key_commit_tag': r.KEY_TAG,
              'inputs_file': os.path.basename(OUT_IN), 'inputs_sha256': hashlib.sha256(in_blob).hexdigest(),
              'answers_file': os.path.basename(OUT_ANS), 'answers_sha256': hashlib.sha256(ans_blob).hexdigest(),
              'source_sha256': src}
    print(json.dumps(report, indent=1, sort_keys=True))
    caught_old = sum(1 for s in old_report if old_report[s]['status'] == 'caught')
    print('PASS R6.16: %d-row blind gate (%d accept/%d reject) = 115 R6.15 + 12 carrier controls + 11 new; reference %d/%d blind, agrees with R6.14 on all; %d/6 shortcuts that match all 115 R6.15 rows caught by named groups; R6.15 shortcuts %d caught, %d neutralized; legacy tag fails %d of original 77; witness %d WU; inputs %s' % (
        len(corpus), acc, len(corpus) - acc, report['blind_reference_matches'], len(corpus), len(new_report),
        caught_old, len(old_report) - caught_old, bug_report['legacy_tag'], wu, report['inputs_sha256'][:16]))
    return 0


if __name__ == '__main__':
    sys.exit(main())
