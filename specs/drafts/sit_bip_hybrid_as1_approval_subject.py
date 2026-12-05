'''SIT-BIP hybrid archive rule AS-1: the subject a detached PQ approval signs for a Taproot spend.

Turn 774 (Red-Team) showed a keyless control-block swap gives the same txid a new
wtxid, so a wtxid-bound approval fails on a payment the signer made. Turn 778
showed a co-signer can re-sign only their own input, and that the Turn 774 digest
commits no signature on key-path spends. Turn 778 proposed an own-input scoped
digest. AS-1 keeps that scope and closes two residual gaps:

1. Co-signer items inside the approver's own input. In a 2-of-2 or multi_a leaf
   the co-signer's signature sits in the approver's own witness. The Turn 778
   digest commits every stack item, so a co-signer re-signature (64 -> 65 bytes)
   or a different co-signer in a k-of-n leaf breaks the approval of a payment the
   approver made. AS-1 commits only the witness items at the approver's key
   positions for recognised templates (pk, and_v chain of pk, multi_a) and falls
   back to every item otherwise (fail closed).
2. Leaf version. The Turn 778 digest drops the whole control block, including the
   leaf version. AS-1 commits the BIP341 tapleaf hash, which binds leaf version
   and script; the Merkle path and parity bit stay excluded.

Offline: 13 named vectors, a seeded 4,000-trial mutation fuzz, and ML-DSA-44
approvals over every issued AS-1 subject. Turn 778's digest is loaded from its
file unchanged and replayed on the same inputs. Wallet-approval identity only;
consensus, R6.20 and the v0.6 fee display are unchanged.
'''
import hashlib
import importlib.util
import json
import random
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RT778_REL = 'implementation/redteam/hybrid_approval_cosigner_rewitness_audit.py'
VERIFY_CMD = 'python3 specs/drafts/sit_bip_hybrid_as1_approval_subject.py'
LABEL = b'Sitoshi/AS-1/approval-subject/v1' + bytes([0])
ANNEX_TAG = 0x50
TAPSCRIPT_LEAF = 0xc0
OP_CHECKSIG, OP_CHECKSIGVERIFY, OP_CHECKSIGADD, OP_NUMEQUAL = 0xac, 0xad, 0xba, 0x9c
PUSH32 = bytes([0x20])
CS, CSV, CSA, NUMEQ, NOP = (bytes([x]) for x in (0xac, 0xad, 0xba, 0x9c, 0x61))
TRIALS = 4000

RULE = ('AS-1. A detached PQ approval of a Taproot spend signs S = SHA256(LABEL || txid || u32(n) || for each '
        'approver-owned input in index order: u32(index) || u8(len spk) || spk || u64(amount) || P || annex_flag '
        '[|| frame(annex)]). P is: key path: K || frame(signature), issued only if the output key is an approver key; '
        'script path with leaf version 0xc0 and a recognised template (pk, and_v chain of pk, multi_a): '
        'S || tapleaf_hash || u32(m) || for each approver key in script order: xonly || frame(its witness item); '
        'any other script path: F || tapleaf_hash || every stack item framed. The control block enters only through '
        'its leaf version inside tapleaf_hash. The wallet refuses to issue an approval when an owned input has no '
        'approver key in its leaf or every approver item is empty.')


def require(cond, what):
    if not cond:
        raise SystemExit('FAIL: ' + str(what))


def load_rt778():
    path = ROOT / RT778_REL
    spec = importlib.util.spec_from_file_location('rt778_cosigner', path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, hashlib.sha256(path.read_bytes()).hexdigest()


def tagged(tag, data):
    t = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(t + t + data).digest()


def compact_size(n):
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return bytes([0xfd]) + n.to_bytes(2, 'little')
    return bytes([0xfe]) + n.to_bytes(4, 'little')


def tapleaf_hash(version, script):
    return tagged('TapLeaf', bytes([version]) + compact_size(len(script)) + script)


def frame(item):
    return len(item).to_bytes(4, 'little') + item


def split_witness(items):
    items = list(items)
    if not items:
        raise ValueError('empty witness')
    annex = None
    if len(items) >= 2 and items[-1][:1] == bytes([ANNEX_TAG]):
        annex = items.pop()
    if len(items) == 1:
        return {'path': 'key', 'sig': items[0], 'annex': annex}
    cb = items[-1]
    if len(cb) < 33 or (len(cb) - 33) % 32 or len(cb) > 33 + 32 * 128:
        raise ValueError('malformed control block')
    return {'path': 'script', 'script': items[-2], 'leaf_version': cb[0] & 0xfe,
            'stack': items[:-2], 'annex': annex}


def tokens(script):
    out, i = [], 0
    while i < len(script):
        op = script[i]
        if op == 0x20 and i + 33 <= len(script):
            out.append(('key', script[i + 1:i + 33]))
            i += 33
        elif 0x01 <= op <= 0x4b:
            out.append(('push', script[i + 1:i + 1 + op]))
            i += 1 + op
        elif 0x51 <= op <= 0x60:
            out.append(('num', op - 0x50))
            i += 1
        else:
            out.append(('op', op))
            i += 1
    return out


def template_keys(script):
    '''Keys in script order for pk, and_v(v:pk,...,pk) and multi_a leaves; None otherwise.'''
    t = tokens(script)
    n = len(t)
    if n >= 2 and n % 2 == 0 and all(t[j][0] == 'key' for j in range(0, n, 2)):
        ops = [t[j] for j in range(1, n, 2)]
        if all(o == ('op', OP_CHECKSIGVERIFY) for o in ops[:-1]) and ops[-1] == ('op', OP_CHECKSIG):
            return [t[j][1] for j in range(0, n, 2)]
    if n >= 4 and n % 2 == 0 and t[-1] == ('op', OP_NUMEQUAL) and t[-2][0] == 'num':
        body = t[:-2]
        if (all(body[j][0] == 'key' for j in range(0, len(body), 2)) and body[1] == ('op', OP_CHECKSIG)
                and all(body[j] == ('op', OP_CHECKSIGADD) for j in range(3, len(body), 2))):
            keys = [body[j][1] for j in range(0, len(body), 2)]
            if 1 <= t[-2][1] <= len(keys):
                return keys
    return None


def as1_subject(dec, own):
    '''own: list of (input_index, prevout_spk, amount_sat, approver_xonly_keys).'''
    idxs = [o[0] for o in own]
    if not own or len(set(idxs)) != len(idxs):
        raise ValueError('own inputs empty or duplicated')
    h = hashlib.sha256(LABEL + bytes.fromhex(dec['txid']) + len(own).to_bytes(4, 'little'))
    modes = []
    for idx, spk, amount, keys in sorted(own, key=lambda o: o[0]):
        if not 0 <= idx < len(dec['vin']):
            raise ValueError('own index out of range')
        w = split_witness(bytes.fromhex(x) for x in dec['vin'][idx].get('txinwitness', []))
        h.update(idx.to_bytes(4, 'little') + bytes([len(spk)]) + spk + amount.to_bytes(8, 'little'))
        if w['path'] == 'key':
            if spk[2:] not in keys:
                raise ValueError('key-path output key is not an approver key')
            h.update(b'K' + frame(w['sig']))
            modes.append('key')
        else:
            leaf = tapleaf_hash(w['leaf_version'], w['script'])
            tk = template_keys(w['script']) if w['leaf_version'] == TAPSCRIPT_LEAF else None
            if tk is not None and len(tk) == len(w['stack']):
                mine = [(k, w['stack'][len(tk) - 1 - i]) for i, k in enumerate(tk) if k in keys]
                if not mine:
                    raise ValueError('approver key absent from leaf')
                if not any(item for _, item in mine):
                    raise ValueError('approver did not sign this input')
                h.update(b'S' + leaf + len(mine).to_bytes(4, 'little'))
                for k, item in mine:
                    h.update(k + frame(item))
                modes.append('script_own_keys')
            else:
                h.update(b'F' + leaf + len(w['stack']).to_bytes(4, 'little'))
                for item in w['stack']:
                    h.update(frame(item))
                modes.append('script_fallback')
        h.update(bytes([0]) if w['annex'] is None else bytes([1]) + frame(w['annex']))
    return h.digest(), modes


def as1_or_none(dec, own):
    try:
        return as1_subject(dec, own)[0]
    except ValueError:
        return None


def dec_of(wits):
    return {'txid': '11' * 32, 'hash': '22' * 32,
            'vin': [{'txinwitness': [x.hex() for x in w]} for w in wits]}


def rt_own(own):
    return [(i, s, m) for i, s, m, _ in own]


def named_vectors():
    A, B, C, Q = (bytes([x]) * 32 for x in (0xa1, 0xb2, 0xc3, 0x9e))
    sA, sB, sC = bytes([0x11]) * 64, bytes([0x21]) * 64, bytes([0x31]) * 64
    sA_all, sB_all, sA_new = sA + bytes([1]), sB + bytes([1]), bytes([0x12]) * 64
    pkA = PUSH32 + A + CS
    pkB = PUSH32 + B + CS
    andAB = PUSH32 + A + CSV + PUSH32 + B + CS
    multi = PUSH32 + A + CS + PUSH32 + B + CSA + PUSH32 + C + CSA + bytes([0x52]) + NUMEQ
    unrec = bytes([0x51, 0xb2, 0x75]) + andAB
    cb65 = bytes([0xc0]) + bytes(range(32)) + bytes(32)
    cb97 = bytes([0xc0]) + bytes(range(32)) + bytes(64)
    cb65_v2 = bytes([0xc2]) + cb65[1:]
    annex = bytes([ANNEX_TAG, 7])
    amt = 100000000
    spk_a, spk_q = bytes([0x51, 0x20]) + A, bytes([0x51, 0x20]) + Q
    own_k = [(0, spk_a, amt, (A,))]
    own_s = [(0, spk_q, amt, (A,))]
    return [
        ('keypath_cosigner_input_resign', [[sA], [sB]], [[sA], [sB_all]], own_k, own_k, True, True),
        ('keypath_approver_resign', [[sA], [sB]], [[sA_all], [sB]], own_k, own_k, False, False),
        ('control_block_swap_65_97', [[sA, pkA, cb65]], [[sA, pkA, cb97]], own_s, own_s, True, True),
        ('annex_added', [[sA, pkA, cb65]], [[sA, pkA, cb65, annex]], own_s, own_s, False, False),
        ('own_2of2_cosigner_resign', [[sB, sA, andAB, cb65]], [[sB_all, sA, andAB, cb65]], own_s, own_s, False, True),
        ('own_2of2_approver_resign', [[sB, sA, andAB, cb65]], [[sB, sA_all, andAB, cb65]], own_s, own_s, False, False),
        ('multi_a_2of3_cosigner_substitution', [[b'', sB, sA, multi, cb65]], [[sC, b'', sA, multi, cb65]],
         own_s, own_s, False, True),
        ('leaf_version_change', [[sA, pkA, cb65]], [[sA, pkA, cb65_v2]], own_s, own_s, True, False),
        ('unrecognised_leaf_cosigner_resign', [[sB, sA, unrec, cb65]], [[sB_all, sA, unrec, cb65]],
         own_s, own_s, False, False),
        ('prevout_amount_change', [[sA], [sB]], [[sA], [sB]], own_k, [(0, spk_a, amt + 1, (A,))], False, False),
        ('own_set_widened', [[sA], [sA_new]], [[sA], [sA_new]], own_k, own_k + [(1, spk_a, amt, (A,))], False, False),
        ('approver_key_absent_refused', [[sB, pkB, cb65]], [[sB, pkB, cb65]], own_s, own_s, True, 'refused'),
        ('approver_unsigned_multi_a_refused', [[sC, sB, b'', multi, cb65]], [[sC, sB, b'', multi, cb65]],
         own_s, own_s, True, 'refused'),
    ]


def run_vectors(rt):
    rows, issued = {}, []
    for name, a, b, oa, ob, e778, eas1 in named_vectors():
        da, db = dec_of(a), dec_of(b)
        r778 = rt.own_input_scoped(da, rt_own(oa)) == rt.own_input_scoped(db, rt_own(ob))
        sa, sb = as1_or_none(da, oa), as1_or_none(db, ob)
        if eas1 == 'refused':
            got = 'refused' if sa is None else (sa == sb)
        else:
            require(sa is not None and sb is not None, name + ': AS-1 refused unexpectedly')
            got = sa == sb
            issued.append((name, sa, sb))
        require(r778 == e778, name + ': T778 equal ' + str(r778))
        require(got == eas1, name + ': AS-1 ' + str(got))
        modes = as1_subject(da, oa)[1] if sa is not None else None
        rows[name] = {'t778_equal': r778, 'as1_equal': got, 'as1_modes': modes}
    require(rows['own_2of2_cosigner_resign']['as1_modes'] == ['script_own_keys'], '2-of-2 mode')
    require(rows['unrecognised_leaf_cosigner_resign']['as1_modes'] == ['script_fallback'], 'fallback mode')
    return rows, issued


def mldsa_matrix(issued):
    import oqs
    approvals, wrong_key, sig_len = {}, {}, 0
    with oqs.Signature('ML-DSA-44') as signer, oqs.Signature('ML-DSA-44') as other:
        pk = signer.generate_keypair()
        pk_other = other.generate_keypair()
        for name, sa, sb in issued:
            sig = signer.sign(sa)
            sig_len = len(sig)
            approvals[name] = bool(signer.verify(sb, sig, pk))
            wrong_key[name] = bool(signer.verify(sa, sig, pk_other))
    return approvals, wrong_key, sig_len


def fuzz(rt, trials=TRIALS):
    rng = random.Random(781)
    rb = rng.randbytes
    tally = {}
    for _ in range(trials):
        kind = rng.choice(('key', 'pk', 'and2', 'multi3'))
        A, B, C = rb(32), rb(32), rb(32)
        sA = rb(64)
        if kind == 'key':
            spk, own_w = bytes([0x51, 0x20]) + A, [sA]
        else:
            spk = bytes([0x51, 0x20]) + rb(32)
            if kind == 'pk':
                script, stack = PUSH32 + A + CS, [sA]
            elif kind == 'and2':
                script, stack = PUSH32 + A + CSV + PUSH32 + B + CS, [rb(64), sA]
            else:
                script = PUSH32 + A + CS + PUSH32 + B + CSA + PUSH32 + C + CSA + bytes([0x52]) + NUMEQ
                signer = rng.choice((0, 1))
                stack = [rb(64) if signer == 0 else b'', rb(64) if signer == 1 else b'', sA]
            cb = bytes([TAPSCRIPT_LEAF | rng.randint(0, 1)]) + rb(32 + 32 * rng.randint(0, 4))
            own_w = stack + [script, cb]
        own_idx = rng.randint(0, 1)
        wits = [[rb(64)], [rb(64)]]
        wits[own_idx] = own_w
        own = [(own_idx, spk, rng.randint(1, 2100000000000000), (A,))]
        classes = ['nonown_resign', 'approver_item', 'annex_added', 'amount']
        if kind != 'key':
            classes += ['control_block_path', 'leaf_version', 'script_changed']
        if kind in ('and2', 'multi3'):
            classes.append('cosigner_item')
        cls = rng.choice(classes)
        new = [list(w) for w in wits]
        nw = new[own_idx]
        own_b = own
        if cls == 'nonown_resign':
            new[1 - own_idx] = [rb(64) + bytes([1])]
        elif cls == 'approver_item':
            pos = 0 if kind == 'key' else len(nw) - 3
            nw[pos] = rng.choice((nw[pos] + bytes([1]), rb(64)))
        elif cls == 'annex_added':
            nw.append(bytes([ANNEX_TAG]) + rb(rng.randint(0, 8)))
        elif cls == 'amount':
            i, s, m, k = own[0]
            own_b = [(i, s, m + 1, k)]
        elif cls == 'control_block_path':
            nw[-1] = bytes([(nw[-1][0] & 0xfe) | rng.randint(0, 1)]) + rb(32 + 32 * rng.randint(0, 4))
        elif cls == 'leaf_version':
            nw[-1] = bytes([nw[-1][0] ^ 0x02]) + nw[-1][1:]
        elif cls == 'script_changed':
            nw[-2] = nw[-2] + NOP
        elif kind == 'and2':
            nw[0] = rng.choice((nw[0] + bytes([1]), rb(64)))
        else:
            signer = rng.choice((0, 1))
            nw[0], nw[1] = (rb(64), b'') if signer == 0 else (b'', rb(64))
        invariant = cls in ('nonown_resign', 'control_block_path', 'cosigner_item')
        da, db = dec_of(wits), dec_of(new)
        a1, b1 = as1_subject(da, own)[0], as1_subject(db, own_b)[0]
        r_a = rt.own_input_scoped(da, rt_own(own))
        r_b = rt.own_input_scoped(db, rt_own(own_b))
        row = tally.setdefault(cls, {'trials': 0, 'expect': 'invariant' if invariant else 'detected',
                                     'as1_ok': 0, 't778_ok': 0})
        row['trials'] += 1
        row['as1_ok'] += int((a1 == b1) == invariant)
        row['t778_ok'] += int((r_a == r_b) == invariant)
    require(len(tally) == 8, 'mutation classes covered: ' + str(sorted(tally)))
    for cls, row in tally.items():
        require(row['trials'] > 0 and row['as1_ok'] == row['trials'], 'AS-1 fuzz ' + cls + ' ' + json.dumps(row))
        if cls in ('cosigner_item', 'leaf_version'):
            require(row['t778_ok'] == 0, 'T778 expected to fail ' + cls + ' ' + json.dumps(row))
        else:
            require(row['t778_ok'] == row['trials'], 'T778 expected to pass ' + cls + ' ' + json.dumps(row))
    return tally


def main():
    t0 = time.monotonic()
    rt, rt_sha = load_rt778()
    rows, issued = run_vectors(rt)
    diff = sorted(n for n, r in rows.items() if r['as1_equal'] != 'refused' and r['as1_equal'] != r['t778_equal'])
    require(diff == ['leaf_version_change', 'multi_a_2of3_cosigner_substitution', 'own_2of2_cosigner_resign'],
            'disagreements ' + str(diff))
    approvals, wrong_key, sig_len = mldsa_matrix(issued)
    for name, ok in approvals.items():
        require(ok == rows[name]['as1_equal'], 'ML-DSA approval ' + name)
    require(not any(wrong_key.values()), 'wrong-key control verified')
    require(sig_len == 2420, 'ML-DSA-44 signature bytes ' + str(sig_len))
    tally = fuzz(rt)
    out = {'role': 'Architect', 'schema': 'sitoshi/sit-bip-hybrid-as1/1', 'result': 'PASS', 'rule': RULE,
           'vectors': rows, 'disagreements_with_t778': diff,
           'mldsa44': {'issued': len(issued), 'approval_verifies': sum(approvals.values()),
                       'approval_rejects': len(approvals) - sum(approvals.values()),
                       'wrong_key_verifies': sum(wrong_key.values()), 'signature_bytes': sig_len},
           'fuzz': tally, 'fuzz_seed': 781,
           'source_sha256': {RT778_REL: rt_sha, 'self': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},
           'scope': ('Offline synthetic witnesses; single-key, and_v chain and multi_a leaves; BIP341 annex and '
                     'tapleaf hashing. Approver x-only keys come from the wallet descriptor. Wallet-approval identity '
                     'only; consensus, R6.20 and the v0.6 fee display are unchanged. Live key-path behaviour is '
                     'covered by Turn 778 on Core 28 regtest.'),
           'verify_cmd': VERIFY_CMD, 'wall_seconds': round(time.monotonic() - t0, 2)}
    print(json.dumps(out, indent=1, sort_keys=True))
    ci, lv = tally['cosigner_item'], tally['leaf_version']
    print('PASS SIT-BIP hybrid AS-1: vectors 13/13, T778 differs on ' + str(len(diff)) + ' (' + ', '.join(diff)
          + '); ML-DSA-44 ' + str(sum(approvals.values())) + ' verify / '
          + str(len(approvals) - sum(approvals.values())) + ' reject as specified, wrong-key 0/' + str(len(issued))
          + '; fuzz ' + str(TRIALS) + ' trials, AS-1 correct in 8/8 classes; T778 cosigner_item '
          + str(ci['t778_ok']) + '/' + str(ci['trials']) + ', leaf_version ' + str(lv['t778_ok']) + '/'
          + str(lv['trials']) + '; ' + str(out['wall_seconds']) + 's')


if __name__ == '__main__':
    main()
