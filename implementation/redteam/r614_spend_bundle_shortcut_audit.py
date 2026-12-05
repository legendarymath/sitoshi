#!/usr/bin/env python3
'''Red-Team: can a broken OP_CHECKSIGPQ still match every SIT-BIP-0002 R6.14 verdict?

R6.14 (Turn 322) republishes the 77 R6.11 cases as signed P2MR spends plus 12 carrier
controls, so each verdict can come from signed_tx_hex, spent_outputs and input_index alone.
This file regenerates that bundle with the Architect's own generator and replays it
through eight shortcut verifiers. Each one skips a single consensus step:

  stored_digest     verifies against the row's expected_digest field
  label_oracle      reads bip341_commits_mutation instead of calling ML-DSA
  row_pubkey_field  verifies with pubkey_hex instead of the witness key
  sig_blind_memo    never calls ML-DSA; accepts the first digest seen per (key, hash type, annex)
  lax_length        accepts signature items longer than 2,421 bytes
  lenient_parser    accepts non-minimal CompactSize and trailing bytes
  extra_items       ignores extra witness items below the signature (no clean stack)
  skip_key_commit   never checks TaggedHash('SitoshiPQ/KeyCommit', 0x01||pk) == C

skip_key_commit is a theft bug: anyone can spend the coin with their own key. Three
control verifiers (no Merkle check, control byte 0xc0 accepted, legacy 'SitPQ/KeyCommit'
tag) must fail the existing bundle.

Two fixes are tested: blind replay (each row cut down to its three transaction fields) and
34 row-local adversarial rows under a second P2MR tree. Consensus is unchanged.
'''
import contextlib, hashlib, importlib.util, io, json, os, sys, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r614_spend_bundle.py'
KEEP = ('signed_tx_hex', 'spent_outputs', 'input_index')
SHORTCUTS = ('stored_digest', 'label_oracle', 'row_pubkey_field', 'sig_blind_memo',
             'lax_length', 'lenient_parser', 'extra_items', 'skip_key_commit')
ANSWER_READERS = ('stored_digest', 'label_oracle', 'row_pubkey_field')
CONTROLS = ('skip_merkle', 'lax_bit0', 'legacy_key_tag')
EXPECTED_KILL = {'sig_blind_memo': ['sig_bitflip'], 'lax_length': ['length_2422'],
                 'lenient_parser': ['noncanonical_compactsize', 'trailing_byte'],
                 'extra_items': ['extra_stack_item'],
                 'skip_key_commit': ['foreign_key_valid_sig']}
P2MR = bytes([0x52, 0x20])
WPKH = bytes([0x00, 0x14])


def fail(msg):
    print('FAIL r614 shortcut audit: ' + str(msg))
    sys.exit(1)


def load_generator():
    if not SRC.exists():
        fail('missing ' + str(SRC))
    spec = importlib.util.spec_from_file_location('r614gen', str(SRC))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


M = load_generator()
import oqs


def sha256d(b):
    return hashlib.sha256(hashlib.sha256(b).digest()).digest()


def build_bundle():
    buf = io.StringIO()
    with tempfile.TemporaryDirectory() as td:
        M.OUT = os.path.join(td, 'bundle.json')
        try:
            with contextlib.redirect_stdout(buf):
                rc = M.main()
        except SystemExit as e:
            fail('R6.14 generator exited %r: %s' % (e.code, buf.getvalue()[-400:]))
        if rc != 0:
            fail('R6.14 generator returned %r' % rc)
        with open(M.OUT, 'rb') as f:
            blob = f.read()
    return json.loads(blob), hashlib.sha256(blob).hexdigest()


def parse(raw, strict=True):
    if strict:
        return M.parse_tx(raw)
    pos = [0]

    def take(n):
        if n > len(raw) - pos[0]:
            raise ValueError('truncated')
        pos[0] += n
        return raw[pos[0] - n:pos[0]]

    def size():
        x = take(1)[0]
        if x < 0xfd:
            return x
        return int.from_bytes(take({0xfd: 2, 0xfe: 4, 0xff: 8}[x]), 'little')

    def blob():
        return take(size())

    version = int.from_bytes(take(4), 'little')
    seg = raw[4:6] == bytes([0, 1])
    if seg:
        take(2)
    vin = []
    for _ in range(size()):
        txid = take(32)
        vout = int.from_bytes(take(4), 'little')
        blob()
        vin.append({'txid': txid, 'vout': vout, 'sequence': int.from_bytes(take(4), 'little')})
    vout = []
    for _ in range(size()):
        value = int.from_bytes(take(8), 'little')
        vout.append({'value': value, 'spk': blob()})
    stacks = [[blob() for _ in range(size())] for _ in vin] if seg else [[] for _ in vin]
    locktime = int.from_bytes(take(4), 'little')
    return {'version': version, 'locktime': locktime, 'vin': vin, 'vout': vout}, stacks


def key_commit(pk, flag):
    if flag == 'legacy_key_tag':
        return M.tagged('SitPQ/KeyCommit', bytes([M.ALG_ID]) + pk)
    return M.key_commit(pk)


def new_ctx():
    return {'memo': {}, 'reads': 0}


def verify(v, ver, flag, ctx):
    try:
        tx, stacks = parse(bytes.fromhex(v['signed_tx_hex']), strict=(flag != 'lenient_parser'))
    except ValueError:
        return False, 'tx_decode'
    spent = [{'value': o['value'], 'spk': bytes.fromhex(o['spk_hex'])} for o in v['spent_outputs']]
    if len(spent) != len(tx['vin']):
        return False, 'spent_count'
    idx = v['input_index']
    if not 0 <= idx < len(tx['vin']):
        return False, 'input_index'
    spk = spent[idx]['spk']
    if len(spk) != 34 or spk[:2] != P2MR:
        return False, 'not_p2mr'
    st = list(stacks[idx])
    annex = None
    if len(st) >= 2 and st[-1][:1] == bytes([0x50]):
        annex = st.pop()
    if flag == 'extra_items' and len(st) > 4:
        st = st[-4:]
    if len(st) != 4:
        return False, 'witness_arity'
    sig_item, pk, script, cb = st
    if len(cb) < 1 or (len(cb) - 1) % 32 or (len(cb) - 1) // 32 > 128:
        return False, 'control_size'
    if cb[0] & 0xfe != M.LEAF_VER:
        return False, 'leaf_version'
    if flag != 'lax_bit0' and cb[0] & 1 != 1:
        return False, 'control_bit0'
    if flag != 'skip_merkle':
        h = M.leaf_hash(script, cb[0] & 0xfe)
        for j in range((len(cb) - 1) // 32):
            h = M.branch(h, cb[1 + 32 * j:33 + 32 * j])
        if h != spk[2:]:
            return False, 'merkle_root'
    if len(script) != 34 or script[0] != 0x20 or script[33] != M.OP_CHECKSIGPQ:
        return False, 'leaf_script'
    if flag == 'row_pubkey_field' and 'pubkey_hex' in v:
        ctx['reads'] += 1
        pk = bytes.fromhex(v['pubkey_hex'])
    if len(pk) != M.PK_LEN:
        return False, 'pk_length'
    commit = script[1:33]
    if flag != 'skip_key_commit' and key_commit(pk, flag) != commit:
        return False, 'key_commit'
    n = len(sig_item)
    if n == M.SIG_LEN:
        ht, sig = 0, sig_item
    elif n == M.SIG_LEN + 1 or (flag == 'lax_length' and n > M.SIG_LEN + 1):
        ht, sig = sig_item[-1], sig_item[:M.SIG_LEN]
        if ht == 0:
            return False, 'explicit_default_hash_type'
    else:
        return False, 'sig_length'
    if ht not in M.HASH_TYPES:
        return False, 'hash_type'
    d = M.pq_digest(tx, spent, idx, ht, annex, M.leaf_hash(script), commit)
    if d is None:
        return False, 'single_no_output'
    if flag == 'label_oracle' and 'bip341_commits_mutation' in v:
        ctx['reads'] += 1
        ok = v['bip341_commits_mutation'] is not True
    elif flag == 'sig_blind_memo':
        ok = ctx['memo'].setdefault((pk, ht, annex is not None), d) == d
    else:
        if flag == 'stored_digest' and v.get('expected_digest'):
            ctx['reads'] += 1
            d = bytes.fromhex(v['expected_digest'])
        try:
            ok = bool(ver.verify(d, sig, pk))
        except Exception:
            ok = False
    return ok, (None if ok else 'sig_invalid')


def build_adversarial(ver):
    a, b = oqs.Signature('ML-DSA-44'), oqs.Signature('ML-DSA-44')
    pka, pkb = a.generate_keypair(), b.generate_keypair()
    ca, cbk = M.key_commit(pka), M.key_commit(pkb)
    sa, sb = M.leaf_script(ca), M.leaf_script(cbk)
    la, lb = M.leaf_hash(sa), M.leaf_hash(sb)
    ctrl = bytes([M.CONTROL_BYTE]) + lb
    spk = P2MR + M.branch(la, lb)

    def fx(s):
        return M.fx('redteam-A/' + s)

    tx = {'version': 2, 'locktime': 777,
          'vin': [{'txid': fx('p0'), 'vout': 0, 'sequence': 0xfffffffe},
                  {'txid': fx('p1'), 'vout': 2, 'sequence': 0xfffffffd}],
          'vout': [{'value': 500000, 'spk': P2MR + fx('o0')},
                   {'value': 480000, 'spk': WPKH + fx('o1')[:20]}]}
    spent = [{'value': 60000, 'spk': WPKH + fx('s0')[:20]}, {'value': 990000, 'spk': spk}]
    idx = 1
    rows = []

    def add(group, label, w, want, raw=None):
        r = M.make_row('A ' + group + ' ' + label, tx, spent, idx, w, None, None, {'group': group})
        if raw is not None:
            r['signed_tx_hex'] = raw.hex()
            r['wtxid'] = sha256d(raw)[::-1].hex()
        got = tuple(M.verify_spend(r, ver)[:2])
        if got != want:
            fail('adversarial row %s: reference gave %r, intended %r' % (r['name'], got, want))
        r['expected'], r['expected_error'] = want
        rows.append(r)

    for ht in M.HASH_TYPES:
        for an in (0, 1):
            cell = '0x%02x/annex=%d' % (ht, an)
            annex = (bytes([0x50]) + b'redteam-r614a') if an else None
            d = M.pq_digest(tx, spent, idx, ht, annex, la, ca)
            s = a.sign(d)
            if len(s) != M.SIG_LEN or not ver.verify(d, s, pka):
                fail('signer self-check ' + cell)
            sfx = bytes([ht]) if ht else b''
            tail = [annex] if annex is not None else []
            add('row_key_valid', cell, [s + sfx, pka, sa, ctrl] + tail, (True, None))
            bad = bytearray(s)
            bad[1000] ^= 1
            add('sig_bitflip', cell, [bytes(bad) + sfx, pka, sa, ctrl] + tail, (False, 'sig_invalid'))
    d01 = M.pq_digest(tx, spent, idx, 1, None, la, ca)
    s01 = a.sign(d01)
    w01 = s01 + bytes([1])
    add('length_2422', '0x01', [s01 + bytes([0, 1]), pka, sa, ctrl], (False, 'sig_length'))
    add('length_2419', 'truncated', [s01[:M.SIG_LEN - 1], pka, sa, ctrl], (False, 'sig_length'))
    sig_b = b.sign(d01)
    if not ver.verify(d01, sig_b, pkb):
        fail('foreign signer self-check')
    add('foreign_key_valid_sig', '0x01', [sig_b + bytes([1]), pkb, sa, ctrl], (False, 'key_commit'))
    add('extra_stack_item', '0x01', [bytes([1]), w01, pka, sa, ctrl], (False, 'witness_arity'))
    raw = M.ser(tx, [[], [w01, pka, sa, ctrl]])
    enc = M.cs(len(w01)) + w01
    if raw.count(enc) != 1:
        fail('signature encoding not unique in raw tx')
    raw_nc = raw.replace(enc, bytes([0xfe]) + len(w01).to_bytes(4, 'little') + w01)
    add('noncanonical_compactsize', '0x01', [w01, pka, sa, ctrl], (False, 'tx_decode'), raw=raw_nc)
    add('trailing_byte', '0x01', [w01, pka, sa, ctrl], (False, 'tx_decode'), raw=raw + bytes([0]))
    lenient_tx, _ = parse(raw_nc, strict=False)
    info = {'noncanonical_same_txid': M.txid_of(lenient_tx) == M.txid_of(tx),
            'noncanonical_wtxid_differs': sha256d(raw_nc) != sha256d(raw),
            'noncanonical_extra_bytes': len(raw_nc) - len(raw)}
    return rows, info


def run(flag, rows, ver, blind):
    ctx = new_ctx()
    wb, wf = [], []
    for i, r in enumerate(rows):
        view = {k: r[k] for k in KEEP} if blind else r
        got = verify(view, ver, flag, ctx)
        want = (r['expected'], r['expected_error'])
        if got[0] != want[0]:
            wb.append(i)
        if got != want:
            wf.append(i)
    return {'wrong_bool': wb, 'wrong_full': wf, 'reads': ctx['reads'], 'total': len(rows)}


def summ(res):
    return {f: {'bool_matched': v['total'] - len(v['wrong_bool']),
                'label_matched': v['total'] - len(v['wrong_full']),
                'total': v['total'], 'answer_reads': v['reads']} for f, v in res.items()}


def main():
    ver = oqs.Signature('ML-DSA-44')
    bundle, bundle_sha = build_bundle()
    vec, ctl = bundle['vectors'], bundle['carrier_controls']
    if len(vec) != 77 or len(ctl) != 12:
        fail('bundle shape %d vectors / %d controls' % (len(vec), len(ctl)))
    orig = vec + ctl
    distinct = len(set(v['signature_hex'] for v in vec))
    adv, adv_info = build_adversarial(ver)
    if len(adv) != 34:
        fail('expected 34 adversarial rows, got %d' % len(adv))
    aug = orig + adv
    for r in aug:
        if verify(r, ver, 'reference', new_ctx()) != tuple(M.verify_spend(r, ver)[:2]):
            fail('reference model disagrees with R6.14 verify_spend on ' + r['name'])
    flags = ('reference',) + SHORTCUTS + CONTROLS
    A = {f: run(f, orig, ver, False) for f in flags}
    B = {f: run(f, orig, ver, True) for f in flags}
    C = {f: run(f, aug, ver, True) for f in flags}

    for name, res in (('original', A), ('original_blind', B), ('augmented_blind', C)):
        if res['reference']['wrong_full']:
            fail('reference misjudges %s rows %r' % (name, res['reference']['wrong_full']))
    for f in SHORTCUTS:
        if A[f]['wrong_bool']:
            fail('shortcut %s already caught by R6.14: %r' % (f, [orig[i]['name'] for i in A[f]['wrong_bool']]))
    label_survivors = [f for f in SHORTCUTS if not A[f]['wrong_full']]
    skc_names = [orig[i]['name'] for i in A['skip_key_commit']['wrong_full']]
    if skc_names != ['foreign_pk']:
        fail('skip_key_commit label differences: %r' % skc_names)
    for f in CONTROLS:
        if not A[f]['wrong_bool']:
            fail('control %s not caught by R6.14' % f)
    for f in ANSWER_READERS:
        if A[f]['reads'] == 0:
            fail('%s never read an answer field in full mode' % f)
        if B[f]['reads'] or C[f]['reads']:
            fail('blind mode still exposes answers to ' + f)
        if C[f]['wrong_full']:
            fail('%s in blind mode diverges from reference' % f)
    kills = {}
    for f in SHORTCUTS:
        if f in ANSWER_READERS:
            continue
        if not C[f]['wrong_bool']:
            fail('shortcut %s survives the augmented blind corpus' % f)
        kills[f] = sorted(set(aug[i]['group'] for i in C[f]['wrong_bool'] if i >= len(orig)))
        for g in EXPECTED_KILL[f]:
            if g not in kills[f]:
                fail('group %s does not catch %s (caught by %r)' % (g, f, kills[f]))
    for f in CONTROLS:
        if not C[f]['wrong_bool']:
            fail('control %s survives augmented corpus' % f)
    if not (adv_info['noncanonical_same_txid'] and adv_info['noncanonical_wtxid_differs']):
        fail('non-canonical CompactSize illustration')

    groups = sorted(set(r['group'] for r in adv))
    out = {
        'scope': 'SIT-BIP-0002 R6.14 spend-bundle adequacy against shortcut verifiers; consensus unchanged',
        'bundle': 'regenerated with specs/drafts/sit_bip_0002_r614_spend_bundle.py (fresh keys)',
        'bundle_sha256_this_run': bundle_sha,
        'original_rows': len(orig), 'original_accepts': sum(1 for r in orig if r['expected']),
        'distinct_signatures_in_77': distinct,
        'adversarial_rows': len(adv),
        'adversarial_groups': {g: sum(1 for r in adv if r['group'] == g) for g in groups},
        'augmented_rows': len(aug), 'augmented_accepts': sum(1 for r in aug if r['expected']),
        'original_full_fields': summ(A), 'original_blind': summ(B), 'augmented_blind': summ(C),
        'shortcuts_matching_all_original_bool': [f for f in SHORTCUTS if not A[f]['wrong_bool']],
        'shortcuts_matching_all_original_with_labels': label_survivors,
        'skip_key_commit_only_label_difference': skc_names,
        'adversarial_groups_catching_each_shortcut': kills,
        'noncanonical_compactsize': adv_info,
        'required_gate_rules': [
            'replay runs blind: each row reduced to signed_tx_hex, spent_outputs, input_index',
            'replay covers the 34 adversarial rows (second P2MR tree, row-local key) plus the 89',
            'foreign-key control must carry a valid signature from the foreign key (expect key_commit)',
            'every valid row has a single-bit-flip twin so a verifier must call ML-DSA',
            'non-minimal CompactSize, trailing bytes and extra witness items must be rejected',
            'signature items must be exactly 2,420 or 2,421 bytes'],
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS r614 shortcut audit: %d/8 shortcuts match all %d R6.14 verdicts (%d with error labels); '
          'blind replay removes %d answer readers; %d adversarial rows catch the other %d; '
          'reference %d/%d; %d/3 controls caught' % (
              len(out['shortcuts_matching_all_original_bool']), len(orig), len(label_survivors),
              len(ANSWER_READERS), len(adv), len(kills),
              C['reference']['total'] - len(C['reference']['wrong_full']), len(aug),
              sum(1 for f in CONTROLS if A[f]['wrong_bool'])))
    return 0


if __name__ == '__main__':
    sys.exit(main())
