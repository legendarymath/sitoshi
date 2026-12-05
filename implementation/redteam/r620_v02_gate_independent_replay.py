#!/usr/bin/env python3
'''Red-Team: independent third replay of the frozen SIT-BIP-0002 R6.20 v0.2 gate (151 rows).

Why this file exists
  Turn 356 proposed a 152-row union because R6.18 and the Red-Team corpora drew the same seed
  keys (xi_7, xi_9). R6.20 (Turn 353) already resolves that: its seed rule assigns i = 7..9 to
  R6.18, 10..11 to R6.19 and 12..13 to the Red-Team single-rule rows. The 152-row proposal is
  therefore withdrawn and R6.20 is the only v0.2 gate.

What this file checks (consensus unchanged, 0 rows added)
  P1 the checkout inputs/answers files match the R6.20 pins 29a61610.../460032c2...
  P2 a verifier written here from the R6.14 rule text (no import of any council draft) replays
     all 151 rows from signed_tx_hex, spent_outputs and input_index via liboqs ML-DSA-44 and
     must match 151/151 verdicts; rejection labels are compared where the answers carry one
  P3 non-vacuity: flipping one signature byte, one key byte, or setting the control byte to 0xc0
     on an accepted row must give sig_invalid, key_commit and control_bit0 respectively
  P4 the R6.20 seed rule is present in the inputs file and names 12, 13 for the Red-Team rows
  Blindness: for the 13 rows still owed a native replay, only aggregate match counts are
  printed (no per-row verdicts, labels or accept counts).
'''
import gzip, hashlib, json, os, sys, warnings

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
DRAFTS = os.path.join(ROOT, 'specs', 'drafts')
IN_PIN = '29a616100d21161eb4d4910709057fe918d676e7e3930f825515553410b9f71a'
ANS_PIN = '460032c224599b4904d493bd5d10782ab48076da5ab3b96f4d47dffac4082f1e'
IN_BASE = os.path.join(DRAFTS, 'sit_bip_0002_r620_gate_inputs.json')
ANS_BASE = os.path.join(DRAFTS, 'sit_bip_0002_r620_gate_answers.json')
HANDOFF = os.path.join(DRAFTS, 'sit_bip_0002_v02_gate_handoff.json')
OUT = os.path.join(HERE, 'r620_v02_gate_independent_replay.json')
PENDING_T355 = [9, 10, 24, 30, 48, 49, 76, 81, 106, 115, 116, 120, 131]
PK_LEN, SIG_LEN, ALG_ID = 1312, 2420, 0x01
OP_CHECKSIGPQ, LEAF_VER = 0xbb, 0xc0
HASH_TYPES = (0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83)
CODESEP_NONE = 0xffffffff


def fail(m):
    print('FAIL r620 independent replay: ' + str(m))
    sys.exit(1)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def H(b):
    return hashlib.sha256(b).digest()


def tagged(tag, msg):
    t = H(tag.encode())
    return H(t + t + msg)


def cs(n):
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return bytes([0xfd]) + n.to_bytes(2, 'little')
    return bytes([0xfe]) + n.to_bytes(4, 'little')


def u32(n):
    return n.to_bytes(4, 'little')


def u64(n):
    return n.to_bytes(8, 'little')


def load(base):
    for p in (base, base + '.gz'):
        if os.path.exists(p):
            with open(p, 'rb') as f:
                raw = f.read()
            return (gzip.decompress(raw) if p.endswith('.gz') else raw), os.path.relpath(p, ROOT)
    return None, None


def parse_tx(raw):
    pos = [0]

    def take(n):
        if n > len(raw) - pos[0]:
            raise ValueError('truncated')
        pos[0] += n
        return raw[pos[0] - n:pos[0]]

    def size():
        m = take(1)[0]
        if m < 0xfd:
            return m
        width, floor = {0xfd: (2, 0xfd), 0xfe: (4, 0x10000), 0xff: (8, 1 << 32)}[m]
        n = int.from_bytes(take(width), 'little')
        if n < floor:
            raise ValueError('nonminimal compactsize')
        return n

    def blob():
        n = size()
        start = pos[0]
        return start, take(n)

    version = int.from_bytes(take(4), 'little')
    seg = raw[4:6] == bytes([0, 1])
    if seg:
        take(2)
    vin = []
    for _ in range(size()):
        txid = take(32)
        vout = int.from_bytes(take(4), 'little')
        if blob()[1]:
            raise ValueError('nonempty scriptSig')
        vin.append({'txid': txid, 'vout': vout, 'sequence': int.from_bytes(take(4), 'little')})
    if not vin:
        raise ValueError('no inputs')
    vout = []
    for _ in range(size()):
        value = int.from_bytes(take(8), 'little')
        vout.append({'value': value, 'spk': blob()[1]})
    if seg:
        stacks = []
        for _ in vin:
            k = size()
            stacks.append([blob() for _ in range(k)])
        if not any(len(s) for s in stacks):
            raise ValueError('superfluous witness flag')
    else:
        stacks = [[] for _ in vin]
    locktime = int.from_bytes(take(4), 'little')
    if pos[0] != len(raw):
        raise ValueError('trailing bytes')
    return {'version': version, 'locktime': locktime, 'vin': vin, 'vout': vout}, stacks


def outpoint(tx, i):
    return tx['vin'][i]['txid'] + u32(tx['vin'][i]['vout'])


def out_ser(o):
    return u64(o['value']) + cs(len(o['spk'])) + o['spk']


def sigmsg(tx, spent, idx, ht, annex):
    out_type = 1 if ht == 0 else ht & 3
    acp = bool(ht & 0x80)
    m = bytes([ht]) + u32(tx['version']) + u32(tx['locktime'])
    if not acp:
        m += H(b''.join(outpoint(tx, i) for i in range(len(tx['vin']))))
        m += H(b''.join(u64(s['value']) for s in spent))
        m += H(b''.join(cs(len(s['spk'])) + s['spk'] for s in spent))
        m += H(b''.join(u32(x['sequence']) for x in tx['vin']))
    if out_type == 1:
        m += H(b''.join(out_ser(o) for o in tx['vout']))
    m += bytes([4 + (1 if annex is not None else 0)])
    if acp:
        s = spent[idx]
        m += outpoint(tx, idx) + u64(s['value']) + cs(len(s['spk'])) + s['spk'] + u32(tx['vin'][idx]['sequence'])
    else:
        m += u32(idx)
    if annex is not None:
        m += H(cs(len(annex)) + annex)
    if out_type == 3:
        if idx >= len(tx['vout']):
            return None
        m += H(out_ser(tx['vout'][idx]))
    return m


def spent_of(row):
    out = []
    for o in row['spent_outputs']:
        v = o['value'] if 'value' in o else o['amount']
        s = o['spk_hex'] if 'spk_hex' in o else o['script_pubkey_hex']
        out.append({'value': int(v), 'spk': bytes.fromhex(s)})
    return out


def verify(tx_hex, row, sigv):
    res = {'ok': False, 'reason': None, 'offs': None, 'pk': None}
    try:
        tx, stacks = parse_tx(bytes.fromhex(tx_hex))
    except ValueError:
        res['reason'] = 'tx_decode'
        return res
    spent = spent_of(row)
    if len(spent) != len(tx['vin']):
        res['reason'] = 'spent_count'
        return res
    idx = row['input_index']
    if not 0 <= idx < len(tx['vin']):
        res['reason'] = 'input_index'
        return res
    spk = spent[idx]['spk']
    if len(spk) != 34 or spk[0] != 0x52 or spk[1] != 0x20:
        res['reason'] = 'not_p2mr'
        return res
    items = list(stacks[idx])
    annex = None
    if len(items) >= 2 and items[-1][1][:1] == bytes([0x50]):
        annex = items.pop()[1]
    if len(items) != 4:
        res['reason'] = 'witness_arity'
        return res
    res['offs'] = [o for o, _ in items]
    sig_item, pk, script, cb = [d for _, d in items]
    if len(pk) == PK_LEN:
        res['pk'] = sha(pk)
    if len(cb) < 1 or (len(cb) - 1) % 32 or (len(cb) - 1) // 32 > 128:
        res['reason'] = 'control_size'
        return res
    if cb[0] & 0xfe != LEAF_VER:
        res['reason'] = 'leaf_version'
        return res
    if cb[0] & 1 != 1:
        res['reason'] = 'control_bit0'
        return res
    leaf = tagged('TapLeaf', bytes([cb[0] & 0xfe]) + cs(len(script)) + script)
    h = leaf
    for j in range((len(cb) - 1) // 32):
        sib = cb[1 + 32 * j:33 + 32 * j]
        h = tagged('TapBranch', min(h, sib) + max(h, sib))
    if h != spk[2:]:
        res['reason'] = 'merkle_root'
        return res
    if len(script) != 34 or script[0] != 0x20 or script[33] != OP_CHECKSIGPQ:
        res['reason'] = 'leaf_script'
        return res
    if len(pk) != PK_LEN:
        res['reason'] = 'pk_length'
        return res
    commit = script[1:33]
    if tagged('SitoshiPQ/KeyCommit', bytes([ALG_ID]) + pk) != commit:
        res['reason'] = 'key_commit'
        return res
    if len(sig_item) == SIG_LEN:
        ht, sig = 0, sig_item
    elif len(sig_item) == SIG_LEN + 1:
        ht, sig = sig_item[-1], sig_item[:-1]
        if ht == 0:
            res['reason'] = 'explicit_default_hash_type'
            return res
    else:
        res['reason'] = 'sig_length'
        return res
    if ht not in HASH_TYPES:
        res['reason'] = 'hash_type'
        return res
    m = sigmsg(tx, spent, idx, ht, annex)
    if m is None:
        res['reason'] = 'single_no_output'
        return res
    ext = leaf + bytes([0]) + u32(CODESEP_NONE) + bytes([ALG_ID]) + commit
    if len(ext) != 70:
        fail('PQ extension is not 70 bytes')
    d = tagged('TapSighash', bytes([0]) + m + ext)
    ok = bool(sigv.verify(d, sig, pk))
    res['ok'] = ok
    res['reason'] = None if ok else 'sig_invalid'
    return res


def find_key(o, k):
    if isinstance(o, dict):
        if k in o:
            return o[k]
        for v in o.values():
            r = find_key(v, k)
            if r is not None:
                return r
    elif isinstance(o, list):
        for v in o:
            r = find_key(v, k)
            if r is not None:
                return r
    return None


def answer_reason(a):
    for k in ('error', 'reason', 'expected_error', 'err'):
        if k in a:
            return a[k]
    return 'absent'


def flip(tx_hex, off, new=None, xor=0x01):
    raw = bytearray(bytes.fromhex(tx_hex))
    raw[off] = new if new is not None else raw[off] ^ xor
    return bytes(raw).hex()


def main():
    ib, ip = load(IN_BASE)
    ab, ap = load(ANS_BASE)
    if ib is None or ab is None:
        fail('R6.20 inputs/answers not in checkout (run specs/drafts/sit_bip_0002_r620_canonical_gate.py first)')
    if sha(ib) != IN_PIN:
        fail('inputs pin mismatch ' + sha(ib))
    if sha(ab) != ANS_PIN:
        fail('answers pin mismatch ' + sha(ab))
    doc = json.loads(ib)
    rows = doc['inputs']
    ans = json.loads(ab)['answers']
    if len(rows) != 151 or len(ans) != 151:
        fail('expected 151 rows, got %d/%d' % (len(rows), len(ans)))
    if [a['row_id'] for a in ans] != [r['row_id'] for r in rows]:
        fail('answers order differs from inputs order')

    pending, pending_src = PENDING_T355, 'turn355_constant'
    if os.path.exists(HANDOFF):
        with open(HANDOFF, 'rb') as f:
            h = json.loads(f.read())
        pending = [p['gate_index'] for p in h.get('pending_native_replay', [])] or PENDING_T355
        pending_src = 'handoff_file'
    pset = set(pending)

    import oqs
    sigv = oqs.Signature('ML-DSA-44')

    verdict_mm, reason_mm, reason_cmp = [], [], 0
    pend_match, base_match, sig_calls = 0, 0, 0
    keys_base, keys_new = set(), set()
    first_accept = None
    for i, (r, a) in enumerate(zip(rows, ans)):
        res = verify(r['signed_tx_hex'], r, sigv)
        if res['reason'] in (None, 'sig_invalid'):
            sig_calls += 1
        exp = bool(a['expected'])
        if res['pk']:
            (keys_new if i in pset else keys_base).add(res['pk'])
        if res['ok'] != exp:
            verdict_mm.append(i)
            continue
        if i in pset:
            pend_match += 1
        else:
            base_match += 1
        if exp and first_accept is None and res['offs']:
            first_accept = (i, r, res['offs'])
        ar = answer_reason(a)
        if not exp and ar not in ('absent', None):
            reason_cmp += 1
            if ar != res['reason']:
                reason_mm.append(i)

    if first_accept is None:
        fail('no accepted row available for mutation self-test')
    gi, r0, offs = first_accept
    mutants = {
        'sig_byte_flip': (flip(r0['signed_tx_hex'], offs[0] + 7), 'sig_invalid'),
        'pk_byte_flip': (flip(r0['signed_tx_hex'], offs[1] + 3), 'key_commit'),
        'control_byte_0xc0': (flip(r0['signed_tx_hex'], offs[3], new=0xc0), 'control_bit0'),
    }
    mut_out = {}
    for name, (hx, want) in mutants.items():
        res = verify(hx, r0, sigv)
        mut_out[name] = {'got': res['reason'], 'want': want, 'caught': (not res['ok']) and res['reason'] == want}
    mut_ok = all(v['caught'] for v in mut_out.values())

    seed_rule = find_key(doc, 'seed_rule')
    seed_ok = isinstance(seed_rule, str) and '12, 13' in seed_rule and '7, 8, 9' in seed_rule

    with open(os.path.abspath(__file__), 'rb') as f:
        src = sha(f.read())
    report = {
        'schema': 'sitoshi-redteam-r620-independent-replay/1',
        'rule': 'SIT-BIP-0002 R6.20 (frozen v0.2 gate)',
        'consensus_change': False,
        'rows_added': 0,
        'gate': {'inputs_sha256': IN_PIN, 'answers_sha256': ANS_PIN, 'inputs_path': ip, 'answers_path': ap, 'rows': len(rows)},
        'reference': 'Red-Team re-implementation of R6.14 rule text; imports no council draft; liboqs ML-DSA-44',
        'verdict_matches': 151 - len(verdict_mm),
        'verdict_mismatch_count': len(verdict_mm),
        'base_rows_matched': base_match,
        'pending_rows': {'count': len(pending), 'source': pending_src, 'matched': pend_match,
                         'blindness': 'aggregate only; no per-row verdicts, labels or accept counts published'},
        'reason_labels_compared': reason_cmp,
        'reason_label_mismatches': len(reason_mm),
        'signature_calls': sig_calls,
        'distinct_keys': {'base_rows': len(keys_base), 'pending_rows': len(keys_new), 'shared': len(keys_base & keys_new)},
        'mutation_self_test': mut_out,
        'seed_rule_present': bool(seed_rule),
        'seed_rule_separates_7_9_and_12_13': seed_ok,
        'turn356_union_withdrawn': 'R6.20 seed rule already assigns keys 7-13 one owner each; 152-row union is redundant',
        'adoption_condition': 'ADOPTED needs the native C++ worker to match 151/151 on these pins; this Python replay is supporting evidence only',
        'source_sha256': src,
    }
    if verdict_mm:
        report['verdict_mismatch_indices_non_pending'] = [i for i in verdict_mm if i not in pset]
        report['verdict_mismatch_in_pending'] = sum(1 for i in verdict_mm if i in pset)
    blob = json.dumps(report, indent=1, sort_keys=True).encode()
    with open(OUT, 'wb') as f:
        f.write(blob)
    print(json.dumps(report, indent=1, sort_keys=True))
    if verdict_mm:
        fail('%d verdict mismatches against R6.20 answers' % len(verdict_mm))
    if not mut_ok:
        fail('mutation self-test not caught: %r' % mut_out)
    if not seed_ok:
        fail('R6.20 seed rule missing or does not name 7, 8, 9 and 12, 13: %r' % seed_rule)
    print('PASS r620 independent replay: pins %s/%s; 151/151 verdicts matched (%d base, %d/%d pending, aggregate only); %d/%d reason labels agree; 3/3 byte-flip mutants caught; seed rule separates keys; report_sha256=%s' % (
        IN_PIN[:16], ANS_PIN[:16], base_match, pend_match, len(pending), reason_cmp - len(reason_mm), reason_cmp, sha(blob)))
    return 0


if __name__ == '__main__':
    sys.exit(main())
