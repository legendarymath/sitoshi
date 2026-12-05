#!/usr/bin/env python3
'''SIT-BIP-0002 rule R6.7 (normative draft): key identifiers bind alg_id, and
key references inherit the alg_id of their disclosure.

R6.7.1 A 0xc2 leaf commits to (alg_id, key_id) where
       key_id = TaggedHash('SitoshiPQKey/v0', alg_id || pk).
       alg_id (1 byte) is part of the leaf script, so the tapleaf hash and the
       BIP-341 sighash already cover it. No witness field carries alg_id, so
       R6.7 adds 0 witness bytes.
R6.7.2 First use (non-empty key slot): after the R7 check
       len(pk) == REG[alg_id].pk_len, recompute key_id from the leaf alg_id and
       the slot bytes. If it differs from the leaf key_id, the input fails.
R6.7.3 Reference (empty key slot): the input resolves to the earlier disclosure
       in the same transaction whose key_id equals the leaf key_id, and it
       inherits that disclosure's alg_id. If the leaf alg_id differs from the
       inherited alg_id, the input fails. Resolution never consults key or
       signature widths.
R6.7.4 A leaf whose alg_id is unregistered at the current height succeeds
       unconditionally (upgrade hook; nonstandard by policy). Its slot never
       enters the disclosure table, so no later input can reference it. A
       future soft fork that registers the alg_id therefore cannot change the
       meaning of any reference that is valid today.
Per-input order: R6.7.4, R7 pk width, R6.7.2 or R6.7.3, R6.3 canonical
disclosure, R7 sig width, R6.5 charge, backend verify. The backend is called
only after every byte-level rule has passed.

The counterfactual validator commits to pk alone, reads alg_id from the
witness, and keeps only Turn 40's width guard. TEST-LAX-897 is a hypothetical
future scheme with Falcon's widths and a verifier that accepts every
signature. It models a registered scheme that is later broken and exists for
testing only.
'''
import hashlib, itertools, json, sys

try:
    import oqs
except Exception as exc:
    print('[FAIL] liboqs python binding unavailable:', exc)
    sys.exit(1)
from z3 import Int, Solver, Sum, ToReal, RealVal, Q

MAX_BLOCK_WU = 4_000_000
REF_OVERHEAD_WU = 339  # Turn 41 byte model: reference input = len(sig) + 339 WU


def tagged_hash(tag, data):
    t = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(t + t + data).digest()


def key_id(alg, pk):
    return tagged_hash('SitoshiPQKey/v0', bytes([alg]) + pk)


def pk_only_hash(pk):
    return tagged_hash('SitoshiPQKeyNoAlg/counterfactual', pk)


def cs_len(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def ceil_charge(honest_checks):
    return -(-5 * MAX_BLOCK_WU // (6 * honest_checks))


def ref_wu(sig_len):
    return sig_len + REF_OVERHEAD_WU


def full_wu(sig_len, pk_len):
    return ref_wu(sig_len) + cs_len(pk_len) + pk_len - 1


def msg(tag, i):
    return hashlib.sha256(f'SIT-BIP-0002/R6.7/{tag}/{i}'.encode()).digest()


class OqsBackend:
    def __init__(self, mech):
        self.mech, self.calls, self.v = mech, 0, oqs.Signature(mech)

    def verify(self, m, sig, pk):
        self.calls += 1
        return bool(self.v.verify(m, sig, pk))


class LaxTestBackend:
    mech = 'TEST-LAX (accepts every signature; test only)'

    def __init__(self):
        self.calls = 0

    def verify(self, m, sig, pk):
        self.calls += 1
        return True


class Scheme:
    def __init__(self, alg, name, pk_len, sig_len, honest_checks, backend):
        self.alg, self.name, self.pk_len, self.sig_len = alg, name, pk_len, sig_len
        self.honest_checks, self.backend = honest_checks, backend
        self.charge = ceil_charge(honest_checks)


class Inp:
    def __init__(self, leaf_alg, commit, slot, sig, m, wit_alg=None):
        self.leaf_alg, self.commit, self.slot = leaf_alg, commit, slot
        self.sig, self.msg, self.wit_alg = sig, m, wit_alg


ENABLED = set(oqs.get_enabled_sig_mechanisms())


def pick(*names):
    for n in names:
        if n in ENABLED:
            return n
    return None


ML = pick('ML-DSA-44', 'Dilithium2')
FAL = pick('Falcon-padded-512')
SLH = pick('SLH_DSA_PURE_SHA2_128S', 'SPHINCS+-SHA2-128s-simple')
if not ML or not FAL:
    print('[FAIL] ML-DSA-44 or Falcon-padded-512 not enabled in liboqs')
    sys.exit(1)

REG = {
    0x01: Scheme(0x01, 'ML-DSA-44', 1312, 2420, 1024, OqsBackend(ML)),
    0x02: Scheme(0x02, 'Falcon-padded-512', 897, 666, 2306, OqsBackend(FAL)),
    0x03: Scheme(0x03, 'SLH-DSA-SHA2-128s', 32, 7856, 496, OqsBackend(SLH) if SLH else None),
    0x7F: Scheme(0x7F, 'TEST-LAX-897 (hypothetical)', 897, 666, 2306, LaxTestBackend()),
}


def total_calls():
    return sum(s.backend.calls for s in REG.values() if s.backend)


class Tally:
    def __init__(self):
        self.start = self.inp_start = total_calls()
        self.weight = 0

    def begin(self):
        self.inp_start = total_calls()

    def out(self, result, i=None):
        now = total_calls()
        return {'result': result, 'failing_input': i,
                'backend_calls_tx': now - self.start,
                'backend_calls_failing_input': (now - self.inp_start) if i is not None else 0,
                'charged_wu': self.weight if result == 'accept' else None}


def check_and_verify(t, i, s, x, pk, is_ref):
    if len(x.sig) != s.sig_len:
        return t.out('sig_width', i)
    if s.backend is None:
        return t.out('backend_unavailable', i)
    w = max(ref_wu(len(x.sig)), s.charge) if is_ref else full_wu(len(x.sig), len(pk))
    if not s.backend.verify(x.msg, x.sig, pk):
        return t.out('bad_signature', i)
    t.weight += w
    return None


def validate_r67(inputs):
    t, table = Tally(), {}
    for i, x in enumerate(inputs):
        t.begin()
        s = REG.get(x.leaf_alg)
        if s is None:  # R6.7.4 upgrade hook: succeeds, never enters the table
            t.weight += full_wu(len(x.sig), len(x.slot)) if x.slot else ref_wu(len(x.sig))
            continue
        if x.slot:
            if len(x.slot) != s.pk_len:
                return t.out('pk_width', i)
            if key_id(x.leaf_alg, x.slot) != x.commit:
                return t.out('key_mismatch', i)
            if x.commit in table:
                return t.out('redundant_disclosure', i)
            table[x.commit] = (x.leaf_alg, x.slot)
            pk, is_ref = x.slot, False
        else:
            if x.commit not in table:
                return t.out('missing_disclosure', i)
            inherited_alg, pk = table[x.commit]
            if inherited_alg != x.leaf_alg or key_id(x.leaf_alg, pk) != x.commit:
                return t.out('alg_mismatch', i)
            is_ref = True
        r = check_and_verify(t, i, s, x, pk, is_ref)
        if r:
            return r
    return t.out('accept')


def validate_pk_only(inputs):
    t, table = Tally(), {}
    for i, x in enumerate(inputs):
        t.begin()
        s = REG.get(x.wit_alg)
        if s is None:
            return t.out('unknown_alg', i)
        if x.slot:
            if len(x.slot) != s.pk_len:
                return t.out('pk_width', i)
            if pk_only_hash(x.slot) != x.commit:
                return t.out('key_mismatch', i)
            if x.commit in table:
                return t.out('redundant_disclosure', i)
            table[x.commit] = x.slot
            pk, is_ref = x.slot, False
        else:
            if x.commit not in table:
                return t.out('missing_disclosure', i)
            pk, is_ref = table[x.commit], True
            if len(pk) != s.pk_len:  # Turn 40 width-only guard
                return t.out('pk_width', i)
        r = check_and_verify(t, i, s, x, pk, is_ref)
        if r:
            return r
    return t.out('accept')


def keypair(mech):
    signer = oqs.Signature(mech)
    return signer, signer.generate_keypair()


def exhaustive(fal, F):
    k2, k7 = key_id(0x02, F), key_id(0x7F, F)
    bound = {k2: 0x02, k7: 0x7F}
    leaves = [(0x02, k2), (0x7F, k7), (0x7F, k2), (0x02, k7)]
    sigs = [(msg('exh', i), fal.sign(msg('exh', i))) for i in range(4)]
    total = accepted = violations = 0
    for n in range(1, 5):
        for combo in itertools.product(range(4), (True, False), repeat=n):
            inputs = []
            for i in range(n):
                alg, commit = leaves[combo[2 * i]]
                m, sg = sigs[i]
                inputs.append(Inp(alg, commit, F if combo[2 * i + 1] else b'',
                                  sg if alg == 0x02 else bytes(666), m))
            total += 1
            if validate_r67(inputs)['result'] != 'accept':
                continue
            accepted += 1
            seen = set()
            for x in inputs:
                if x.leaf_alg != bound[x.commit]:
                    violations += 1
                if bool(x.slot) == (x.commit in seen):
                    violations += 1
                seen.add(x.commit)
    hF = pk_only_hash(F)
    cf_total = cf_accepted = cf_downgrades = 0
    for n in range(1, 5):
        for combo in itertools.product((0x02, 0x7F), (True, False), repeat=n):
            inputs = []
            for i in range(n):
                alg = combo[2 * i]
                m, sg = sigs[i]
                inputs.append(Inp(None, hF, F if combo[2 * i + 1] else b'',
                                  sg if alg == 0x02 else bytes(666), m, wit_alg=alg))
            cf_total += 1
            if validate_pk_only(inputs)['result'] == 'accept':
                cf_accepted += 1
                cf_downgrades += sum(1 for x in inputs if x.wit_alg == 0x7F)
    return {'r67_txs': total, 'r67_accepted': accepted, 'r67_invariant_violations': violations,
            'counterfactual_txs': cf_total, 'counterfactual_accepted': cf_accepted,
            'counterfactual_downgrade_inputs_accepted': cf_downgrades}


def z3_bound():
    s = Solver()
    n = {a: Int(f'n_{a}') for a in REG}
    for v in n.values():
        s.add(v >= 0)
    s.add(Sum([n[a] * REG[a].charge for a in REG]) <= MAX_BLOCK_WU)
    s.add(Sum([ToReal(n[a]) / RealVal(REG[a].honest_checks) for a in REG]) > Q(6, 5))
    return str(s.check())


def main():
    report, failures = {'registry': {}, 'vectors': [], 'counterfactual': []}, []
    for alg, s in REG.items():
        fw, rw = full_wu(s.sig_len, s.pk_len), max(ref_wu(s.sig_len), s.charge)
        report['registry'][f'0x{alg:02x}'] = {
            'name': s.name, 'pk_B': s.pk_len, 'sig_B': s.sig_len,
            'honest_checks': s.honest_checks, 'charge_wu': s.charge, 'full_wu': fw,
            'ref_wu': rw, 'saved_wu_per_ref': fw - rw,
            'single_scheme_ratio': (MAX_BLOCK_WU // s.charge) / s.honest_checks}
    for alg, c in ((0x01, 3256), (0x02, 1446), (0x03, 6721)):
        if REG[alg].charge != c:
            failures.append(f'charge 0x{alg:02x} {REG[alg].charge} != {c}')

    fal, F = keypair(FAL)
    mld, M = keypair(ML)
    if len(F) != 897 or len(M) != 1312:
        print('[FAIL] unexpected key widths', len(F), len(M))
        sys.exit(1)
    kF, kM, k50 = key_id(0x02, F), key_id(0x01, M), key_id(0x50, F)
    hF, hM = pk_only_hash(F), pk_only_hash(M)
    Z = bytes(666)

    def fs(tag, i):
        m = msg(tag, i)
        return m, fal.sign(m)

    def ms(tag, i):
        m = msg(tag, i)
        return m, mld.sign(m)

    stripped = None
    for j in range(256):
        m = msg('strip', j)
        sg = fal.sign(m)
        if len(sg) == 666 and sg[-1] == 0:
            stripped = (m, sg.rstrip(b'\x00'))
            break
    if stripped is None:
        print('[FAIL] no Falcon-padded signature with trailing zero padding found')
        sys.exit(1)
    try:
        native_stripped = bool(REG[0x02].backend.v.verify(stripped[0], stripped[1], F))
    except Exception:
        native_stripped = False
    report['stripped_falcon'] = {'stripped_B': len(stripped[1]), 'native_verifier_accepts': native_stripped}

    a0, s0 = fs('v', 0)
    a1, s1 = fs('v', 1)
    b0, t0 = ms('v', 0)
    b1, t1 = ms('v', 1)
    b2, t2 = ms('v', 2)
    for sg in (s0, s1):
        if len(sg) != 666:
            failures.append('falcon sig width')
    for sg in (t0, t1, t2):
        if len(sg) != 2420:
            failures.append('mldsa sig width')

    V = [
        ('falcon_disclose_then_reference', [Inp(2, kF, F, s0, a0), Inp(2, kF, b'', s1, a1)], 'accept', None, 2, 3350),
        ('mldsa_disclose_then_two_references', [Inp(1, kM, M, t0, b0), Inp(1, kM, b'', t1, b1), Inp(1, kM, b'', t2, b2)], 'accept', None, 3, 10585),
        ('downgrade_at_disclosure', [Inp(0x7F, kF, F, Z, a0)], 'key_mismatch', 0, 0, None),
        ('downgrade_at_reference', [Inp(2, kF, F, s0, a0), Inp(0x7F, kF, b'', Z, a1)], 'alg_mismatch', 0, 1, None),
        ('mldsa_key_under_falcon_leaf', [Inp(1, kM, M, t0, b0), Inp(2, kM, b'', Z, a1)], 'alg_mismatch', 0, 1, None),
        ('stripped_falcon_first_use', [Inp(2, kF, F, stripped[1], stripped[0])], 'sig_width', 0, 0, None),
        ('stripped_falcon_reference', [Inp(2, kF, F, s0, a0), Inp(2, kF, b'', stripped[1], stripped[0])], 'sig_width', 0, 1, None),
        ('redundant_disclosure', [Inp(2, kF, F, s0, a0), Inp(2, kF, F, s1, a1)], 'redundant_disclosure', 0, 1, None),
        ('reference_before_disclosure', [Inp(2, kF, b'', s0, a0), Inp(2, kF, F, s1, a1)], 'missing_disclosure', 0, 0, None),
        ('short_falcon_key', [Inp(2, kF, F[:-1], s0, a0)], 'pk_width', 0, 0, None),
        ('bad_signature', [Inp(2, kF, F, s0, msg('other', 0))], 'bad_signature', 1, 1, None),
        ('unregistered_alg_hook', [Inp(0x50, k50, F, Z, a0), Inp(0x50, k50, b'', Z, a1)], 'accept', None, 0, 2909),
        ('registered_reference_to_unregistered_disclosure', [Inp(0x50, k50, F, Z, a0), Inp(2, k50, b'', s1, a1)], 'missing_disclosure', 0, 0, None),
    ]
    if REG[0x03].backend is not None:
        slh, S = keypair(SLH)
        kS = key_id(0x03, S)
        c0, c1 = msg('slh', 0), msg('slh', 1)
        V.append(('slhdsa_disclose_then_reference', [Inp(3, kS, S, slh.sign(c0), c0), Inp(3, kS, b'', slh.sign(c1), c1)], 'accept', None, 2, 16422))
    else:
        report['slh_note'] = 'SLH-DSA not enabled in liboqs; SLH vector skipped'

    for name, inputs, exp, exp_fail_calls, exp_tx_calls, exp_wu in V:
        r = validate_r67(inputs)
        ok = r['result'] == exp and r['backend_calls_tx'] == exp_tx_calls
        if exp_fail_calls is not None:
            ok = ok and r['backend_calls_failing_input'] == exp_fail_calls
        if exp_wu is not None:
            ok = ok and r['charged_wu'] == exp_wu
        report['vectors'].append(dict(name=name, expect=exp, ok=ok, **r))
        print(f"[R6.7] {name:48s} expect={exp:20s} got={r['result']:20s} tx_calls={r['backend_calls_tx']} offending_input_calls={r['backend_calls_failing_input']} charged={r['charged_wu']}")
        if not ok:
            failures.append(name)

    CF = [
        ('downgrade_at_disclosure', [Inp(None, hF, F, Z, a0, wit_alg=0x7F)], 'accept'),
        ('downgrade_at_reference', [Inp(None, hF, F, s0, a0, wit_alg=0x02), Inp(None, hF, b'', Z, a1, wit_alg=0x7F)], 'accept'),
        ('mldsa_key_under_falcon_alg', [Inp(None, hM, M, t0, b0, wit_alg=0x01), Inp(None, hM, b'', Z, a1, wit_alg=0x02)], 'pk_width'),
    ]
    for name, inputs, exp in CF:
        r = validate_pk_only(inputs)
        ok = r['result'] == exp
        report['counterfactual'].append(dict(name=name, expect=exp, ok=ok, **r))
        print(f"[PK-ONLY] {name:45s} expect={exp:12s} got={r['result']:12s} (accept here = gap R6.7 closes)")
        if not ok:
            failures.append('cf_' + name)

    ex = exhaustive(fal, F)
    report['exhaustive'] = ex
    print('[EXH]', json.dumps(ex))
    if ex['r67_invariant_violations'] != 0:
        failures.append('r67 invariant violation')
    if ex['counterfactual_downgrade_inputs_accepted'] == 0:
        failures.append('counterfactual gap not reproduced')

    z = z3_bound()
    report['z3_mixed_4_schemes_above_1_2'] = z
    print('[Z3] mixed block over 4 registered schemes (incl. TEST-LAX) > 1.2x honest work:', z)
    if z != 'unsat':
        failures.append('z3 bound')

    for a, e in report['registry'].items():
        print(f"[R6.5] {a} {e['name']:30s} C={e['charge_wu']} full={e['full_wu']} ref={e['ref_wu']} saved={e['saved_wu_per_ref']} ratio={e['single_scheme_ratio']:.5f}")
    print(json.dumps(report, indent=1, default=str)[:4000])
    if failures:
        print('[FAIL]', failures)
        sys.exit(1)
    print('[PASS] R6.7: key_id binds alg_id; references inherit it independent of widths; 0 extra bytes; CD/R7/R6.5 on same txs; Z3 unsat')


if __name__ == '__main__':
    main()
