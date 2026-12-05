#!/usr/bin/env python3
'''SIT-BIP-0002 section 6 (R6): transaction-scoped PQ key references.

Normative consensus text plus a self-testing reference validator that closes
three Red-Team blockers in one place:
  * canonical disclosure (Turn 27): exactly one valid key-slot layout per txid;
  * charged weight (Turns 24/32): a byte-free per-check ceiling charge that
    bounds any mixture of ML-DSA-44, Falcon-padded-512 and SLH-DSA-128s
    reference checks to <= 1.2 honest blocks of verification work;
  * registered widths at the reference entry point (Turns 32/35): a Falcon
    signature of any width other than 666 B never reaches the verifier.

Run: python3 specs/drafts/sit_bip_0002_r6_canonical_charge.py
'''
import hashlib
import json
import sys
from fractions import Fraction

RULES = [
    'R6.1 Key commitment. Each PQ check in a 0xc2 leaf names (scheme_id, h) with h = TaggedHash(Sitoshi/PQKey, scheme_id || pk).',
    'R6.2 Registered widths. len(sig) MUST equal the registered signature width; a non-empty key slot MUST equal the registered key width. Both are checked before any verifier is called, at first use and at every reference.',
    'R6.3 Canonical disclosure. Order PQ checks by input index, then script position. The first check naming h MUST carry pk; every later check naming h MUST carry an empty key slot. Any other layout is invalid.',
    'R6.4 Scheme binding. A reference resolves only to a key disclosed under the same scheme_id.',
    'R6.5 Charged weight. An input spending a 0xc2 leaf contributes max(input weight, sum of C[scheme] over its PQ checks) to block weight, with C = ceil(5*4000000/(6*H[scheme])). The block limit stays 4000000 WU. No annex or padding bytes are required.',
    'R6.6 Policy. Mempool virtual size and feerate are computed from the charged weight.',
]

B = 4_000_000
# Council honest-block normalization (Turn 24 / Turn 28 receipts).
H = {'ML-DSA-44': 1024, 'Falcon-padded-512': 2306, 'SLH-DSA-SHA2-128s': 496}
REG = {
    'ML-DSA-44': {'id': 1, 'pk': 1312, 'sig': 2420, 'oqs': 'ML-DSA-44'},
    'Falcon-padded-512': {'id': 2, 'pk': 897, 'sig': 666, 'oqs': 'Falcon-padded-512'},
    'SLH-DSA-SHA2-128s': {'id': 3, 'pk': 32, 'sig': 7856, 'oqs': 'SLH_DSA_PURE_SHA2_128S'},
}
CHARGE = {k: -(-5 * B // (6 * H[k])) for k in H}
ML, FA, SL = 'ML-DSA-44', 'Falcon-padded-512', 'SLH-DSA-SHA2-128s'

# Byte model for one hybrid 0xc2 input (Schnorr + PQ check).
NONWIT_IN_WU = 4 * (36 + 1 + 4)
LEAF_SCRIPT_B = 70
CONTROL_B = 33
SCHNORR_B = 64

FAILURES = []


def check(cond, msg):
    if not cond:
        FAILURES.append(msg)
    return cond


def tagged(tag, data):
    t = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(t + t + data).digest()


def key_commitment(scheme, pk):
    return tagged('Sitoshi/PQKey', bytes([REG[scheme]['id']]) + pk)


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def input_weight(scheme, key_len):
    items = [SCHNORR_B, REG[scheme]['sig'], key_len, LEAF_SCRIPT_B, CONTROL_B]
    return NONWIT_IN_WU + cs(len(items)) + sum(cs(n) + n for n in items)


def input_charge(scheme, key_len):
    return max(input_weight(scheme, key_len), CHARGE[scheme])


class Reject(Exception):
    pass


def validate_tx(inputs, backend, msg_for):
    '''Reference R6 validator. Returns the charged weight of the PQ inputs.'''
    seen = {}
    charged = 0
    for idx, inp in enumerate(inputs):
        s = inp['scheme']
        reg = REG.get(s)
        if reg is None:
            raise Reject('unknown_scheme')
        if len(inp['sig']) != reg['sig']:
            raise Reject('sig_width')
        h, key = inp['commitment'], inp['key']
        if h in seen:
            if seen[h][0] != s:
                raise Reject('scheme_mismatch')
            if len(key) != 0:
                raise Reject('redundant_disclosure')
            pk = seen[h][1]
        else:
            if len(key) == 0:
                raise Reject('first_reference_missing_key')
            if len(key) != reg['pk']:
                raise Reject('key_width')
            if key_commitment(s, key) != h:
                raise Reject('commitment_mismatch')
            seen[h] = (s, key)
            pk = key
        if not backend(s, msg_for(idx), inp['sig'], pk):
            raise Reject('bad_signature')
        charged += input_charge(s, len(key))
    return charged


# ---------------- deterministic structural fixture ----------------

def expand(seed, n):
    out, c = b'', 0
    while len(out) < n:
        out += hashlib.sha256(seed + c.to_bytes(4, 'big')).digest()
        c += 1
    return out[:n]


def mk_key(label, scheme):
    return expand(b'pk|' + label.encode() + b'|' + scheme.encode(), REG[scheme]['pk'])


def msg_for(idx):
    return b'sitoshi-r6-sigmsg|' + idx.to_bytes(4, 'big')


def fake_sign(pk, msg, n):
    return expand(b'sig|' + hashlib.sha256(pk + msg).digest(), n)


def fake_verify(s, msg, sig, pk):
    return sig == fake_sign(pk, msg, REG[s]['sig'])


class CountingBackend:
    def __init__(self, inner):
        self.inner = inner
        self.calls = 0

    def __call__(self, s, msg, sig, pk):
        self.calls += 1
        return self.inner(s, msg, sig, pk)


def inp(scheme, label, disclose, idx, commit=None, key=None, sig=None):
    pk = mk_key(label, scheme)
    return {
        'scheme': scheme,
        'commitment': key_commitment(scheme, pk) if commit is None else commit,
        'key': (pk if disclose else b'') if key is None else key,
        'sig': fake_sign(pk, msg_for(idx), REG[scheme]['sig']) if sig is None else sig,
    }


def vectors():
    fpk = mk_key('f', FA)
    fsig1 = fake_sign(fpk, msg_for(1), 666)
    return [
        ('ok_distinct_keys', [inp(ML, 'a', True, 0), inp(ML, 'b', True, 1)], None, 2),
        ('ok_shared_key', [inp(ML, 'a', True, 0), inp(ML, 'a', False, 1), inp(ML, 'a', False, 2)], None, 3),
        ('ok_shared_slh', [inp(SL, 's', True, 0), inp(SL, 's', False, 1)], None, 2),
        ('ok_mixed_shared', [inp(ML, 'a', True, 0), inp(FA, 'f', True, 1), inp(ML, 'a', False, 2), inp(FA, 'f', False, 3)], None, 4),
        ('turn21_redundant_disclosure', [inp(ML, 'a', True, 0), inp(ML, 'a', True, 1)], 'redundant_disclosure', 1),
        ('moved_disclosure', [inp(ML, 'a', False, 0), inp(ML, 'a', True, 1)], 'first_reference_missing_key', 0),
        ('falcon_665_first_use', [inp(FA, 'f', True, 0, sig=fake_sign(fpk, msg_for(0), 666)[:665])], 'sig_width', 0),
        ('falcon_665_at_reference', [inp(FA, 'f', True, 0), inp(FA, 'f', False, 1, sig=fsig1[:665])], 'sig_width', 1),
        ('falcon_667_at_reference', [inp(FA, 'f', True, 0), inp(FA, 'f', False, 1, sig=fsig1 + bytes([0]))], 'sig_width', 1),
        ('falcon_896_key', [inp(FA, 'f', True, 0, key=fpk[:896])], 'key_width', 0),
        ('falcon_refs_mldsa_key', [inp(ML, 'a', True, 0), inp(FA, 'f', False, 1, commit=key_commitment(ML, mk_key('a', ML)))], 'scheme_mismatch', 1),
        ('wrong_key_for_commitment', [inp(ML, 'a', True, 0, key=mk_key('z', ML))], 'commitment_mismatch', 0),
        ('bad_signature', [inp(ML, 'a', True, 0, sig=fake_sign(mk_key('a', ML), msg_for(9), 2420))], 'bad_signature', 1),
    ]


def run_vectors():
    rows = []
    for name, tx, expect, calls in vectors():
        be = CountingBackend(fake_verify)
        try:
            charged = validate_tx(tx, be, msg_for)
            got = None
        except Reject as e:
            charged, got = None, str(e)
        inline = sum(input_weight(i['scheme'], REG[i['scheme']]['pk']) for i in tx)
        ok = check(got == expect and be.calls == calls,
                   'vector %s: expected %s/%d got %s/%d' % (name, expect, calls, got, be.calls))
        rows.append({'name': name, 'expect': expect, 'got': got, 'backend_calls': be.calls,
                     'charged_WU': charged, 'inline_WU': inline, 'pass': ok})
    return rows


# ---------------- exhaustive canonical-disclosure search ----------------

def rgs(n, kmax):
    def rec(prefix, m):
        if len(prefix) == n:
            yield tuple(prefix)
            return
        for k in range(min(m + 1, kmax)):
            yield from rec(prefix + [k], max(m, k + 1))
    yield from rec([], 0)


def layouts(pattern, cd):
    out = []
    for mask in range(1 << len(pattern)):
        seen, ok = set(), True
        for i, k in enumerate(pattern):
            d = (mask >> i) & 1
            if k in seen:
                if cd and d:
                    ok = False
                    break
            else:
                if not d:
                    ok = False
                    break
                seen.add(k)
        if ok:
            out.append(mask)
    return out


def layout_weight(s, n, mask):
    return sum(input_charge(s, REG[s]['pk'] if (mask >> i) & 1 else 0) for i in range(n))


def exhaustive_cd(nmax=7, kmax=3):
    res = {}
    for s in REG:
        pats = malleable = max_loose = 0
        for n in range(1, nmax + 1):
            for p in rgs(n, kmax):
                pats += 1
                loose = layouts(p, False)
                cdl = layouts(p, True)
                if not check(len(cdl) == 1 and cdl[0] in loose, 'cd not unique %s %s' % (s, p)):
                    continue
                c = cdl[0]
                wc = layout_weight(s, n, c)
                check(all(layout_weight(s, n, m) > wc for m in loose if m != c),
                      'cd not strictly lightest %s %s' % (s, p))
                if len(loose) > 1:
                    malleable += 1
                max_loose = max(max_loose, len(loose))
        res[s] = {'patterns': pats, 'cd_unique_and_lightest': True,
                  'patterns_malleable_without_cd': malleable,
                  'max_layouts_per_txid_without_cd': max_loose}
    return res


# ---------------- verification-work bounds ----------------

def z3_mix(charges):
    import z3
    s = z3.Solver()
    n = {k: z3.Int('n%d' % REG[k]['id']) for k in H}
    for v in n.values():
        s.add(v >= 0)
    s.add(z3.Sum([n[k] * charges[k] for k in H]) <= B)
    work = z3.Sum([z3.ToReal(n[k]) / H[k] for k in H])
    s.push()
    s.add(work > z3.Q(6, 5))
    r = s.check()
    wit = None
    if r == z3.sat:
        m = s.model()
        wit = {k: m[n[k]].as_long() for k in H}
        wit['ratio'] = float(sum(Fraction(wit[k], H[k]) for k in H))
    s.pop()
    s.push()
    s.add(work > 1)
    r1 = s.check()
    s.pop()
    return {'above_1.2': str(r), 'witness': wit, 'above_1.0_control': str(r1), 'z3_version': z3.get_version_string()}


def tight_floor(k):
    c = CHARGE[k]
    while c > 1 and Fraction(B // (c - 1), H[k]) <= Fraction(6, 5):
        c -= 1
    return c


# ---------------- live liboqs Falcon width vector ----------------

def falcon_native():
    try:
        import oqs
    except Exception as e:
        return {'enabled': False, 'reason': 'oqs import failed: %s' % type(e).__name__}
    try:
        with oqs.Signature(REG[FA]['oqs']) as signer:
            pk = signer.generate_keypair()
            sig = stripped = None
            for _ in range(64):
                sig = signer.sign(msg_for(0))
                stripped = sig.rstrip(bytes([0]))
                if len(stripped) < len(sig):
                    break
    except Exception as e:
        return {'enabled': False, 'reason': 'liboqs Falcon unavailable: %s' % type(e).__name__}

    def oqs_verify(s, msg, sg, k):
        with oqs.Signature(REG[s]['oqs']) as v:
            return bool(v.verify(msg, sg, k))

    out = {'enabled': True, 'pk_B': len(pk), 'sig_B': len(sig), 'stripped_B': len(stripped)}
    h = key_commitment(FA, pk)
    full = {'scheme': FA, 'commitment': h, 'key': pk, 'sig': sig}
    be = CountingBackend(oqs_verify)
    try:
        validate_tx([full], be, msg_for)
        out['r6_full_width'] = 'accept'
    except Reject as e:
        out['r6_full_width'] = str(e)
    check(out['r6_full_width'] == 'accept', 'liboqs 666 B Falcon rejected: %s' % out['r6_full_width'])
    if len(stripped) < len(sig):
        try:
            out['native_verifier_accepts_stripped'] = oqs_verify(FA, msg_for(0), stripped, pk)
        except Exception as e:
            out['native_verifier_accepts_stripped'] = 'error:' + type(e).__name__
        for label, tx, calls in [
            ('first_use', [{'scheme': FA, 'commitment': h, 'key': pk, 'sig': stripped}], 0),
            ('reference', [full, {'scheme': FA, 'commitment': h, 'key': b'', 'sig': stripped}], 1),
        ]:
            be = CountingBackend(oqs_verify)
            try:
                validate_tx(tx, be, msg_for)
                got = 'accept'
            except Reject as e:
                got = str(e)
            out['r6_stripped_' + label] = {'result': got, 'backend_calls': be.calls}
            check(got == 'sig_width' and be.calls == calls,
                  'stripped Falcon at %s: %s/%d' % (label, got, be.calls))
    else:
        out['native_verifier_accepts_stripped'] = None
        out['note'] = 'no signature with trailing zero padding in 64 tries'
    return out


def main():
    vec = run_vectors()
    cd = exhaustive_cd()

    lp = {k: Fraction(B, H[k] * CHARGE[k]) for k in H}
    check(max(lp.values()) <= Fraction(6, 5), 'linear bound exceeds 1.2')

    econ = {}
    for k in REG:
        full = input_weight(k, REG[k]['pk'])
        ref_bytes = input_weight(k, 0)
        ref = input_charge(k, 0)
        check(full >= CHARGE[k], 'full-key %s input is surcharged' % k)
        check(B // H[k] >= CHARGE[k], 'council honest-size %s input is surcharged' % k)
        check(full - ref > 0, 'reference saves nothing for %s' % k)
        econ[k] = {'charge_C_WU': CHARGE[k], 'full_key_input_WU': full, 'reference_input_bytes_WU': ref_bytes,
                   'reference_charged_WU': ref, 'virtual_surcharge_WU': ref - ref_bytes,
                   'block_capacity_saved_per_reference_WU': full - ref,
                   'relay_bytes_saved_per_reference': full - ref_bytes,
                   'max_reference_checks_per_block': B // CHARGE[k],
                   'single_scheme_ratio_vs_honest': float(Fraction(B // CHARGE[k], H[k])),
                   'linear_bound': float(lp[k])}

    ceil_z3 = z3_mix(CHARGE)
    check(ceil_z3['above_1.2'] == 'unsat', 'ceiling charges: mixed block above 1.2 is %s' % ceil_z3['above_1.2'])
    check(ceil_z3['above_1.0_control'] == 'sat', 'model vacuous: no block above 1.0 honest')
    tight = {k: tight_floor(k) for k in H}
    tight_z3 = z3_mix(tight)

    native = falcon_native()

    report = {
        'rules': RULES,
        'charges_WU': CHARGE,
        'vectors': vec,
        'canonical_disclosure_search': cd,
        'economics': econ,
        'z3_ceiling_charges': ceil_z3,
        'integer_tight_floors_for_comparison': {'floors': tight, 'z3': tight_z3},
        'falcon_liboqs': native,
        'byte_model': {'nonwitness_per_input_WU': NONWIT_IN_WU, 'leaf_script_B': LEAF_SCRIPT_B,
                       'control_block_B': CONTROL_B, 'schnorr_sig_B': SCHNORR_B},
        'scope': 'Reference validator with deterministic stand-in signatures for structure; liboqs Falcon-padded-512 for the width vector. One PQ check per input. Work normalized to council honest counts H (Turns 24/28). Not yet wired into a bitcoind interpreter.',
        'failures': FAILURES,
    }
    print(json.dumps(report, indent=1, default=str))
    for r in vec:
        print('[VEC] %-28s expect=%-28s got=%-28s calls=%d charged=%s inline=%d' % (
            r['name'], r['expect'], r['got'], r['backend_calls'], r['charged_WU'], r['inline_WU']))
    for k, e in econ.items():
        print('[R6.5] %-18s C=%d surcharge=%d saved=%d WU relay_saved=%d B ratio=%.5f' % (
            k, e['charge_C_WU'], e['virtual_surcharge_WU'], e['block_capacity_saved_per_reference_WU'],
            e['relay_bytes_saved_per_reference'], e['single_scheme_ratio_vs_honest']))
    print('[Z3] ceiling', ceil_z3['above_1.2'], '| tight floors', tight, tight_z3['above_1.2'], tight_z3['witness'])
    print('[FALCON]', json.dumps(native, default=str))
    if FAILURES:
        print('[FAIL]', FAILURES)
        sys.exit(1)
    print('[PASS] R6.2-R6.5: vectors, CD unique+lightest, ceiling charge UNSAT above 1.2x, width guard before verifier')


if __name__ == '__main__':
    main()
