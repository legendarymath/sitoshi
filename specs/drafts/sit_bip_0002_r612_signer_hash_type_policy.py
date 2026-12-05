#!/usr/bin/env python3
# SIT-BIP-0002 R6.12: signer hash-type policy for OP_CHECKSIGPQ (R6.10 SigMsg).
#
# Consensus is unchanged: all seven BIP-341 hash types and both annex states stay valid.
# This file specifies the signer rule that closes the Turn 297 display gap and checks it:
#   1. Z3 symbolic proof that no adversary beats the closed-form gain/loss bound (28 cases).
#   2. Broken-label controls (Turn 293 style: treat every approved output as committed) must be sat.
#   3. Z3 optimization: the closed form is attained on a base fixture and 32 random fixtures.
#   4. 14 named signer-policy vectors and annex independence across all 14 cells.

import hashlib
import json
import random
import sys

import z3

HASH_TYPES = (0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83)

RULE_TEXT = (
    'R6.12 (signer policy; consensus unchanged). OP_CHECKSIGPQ keeps all seven BIP-341 hash types '
    'and both annex states. A conforming signer computes U = own_input_amount - sum(approved outputs '
    'committed by hash_type), where ALL commits every approved output, SINGLE commits only the output '
    'at the signed input index, and NONE commits none. It signs only if U <= A, the owner-approved fee '
    'cap. NONE and ACP|NONE additionally require an explicit release acknowledgement. SINGLE with input '
    'index >= output count is refused because BIP-341 makes that signature invalid. The verdict ignores '
    'the annex.'
)

CORRECTED_TURN293_LABELS = {
    '0x00': 'exact transaction fee; every input amount and output is bound',
    '0x01': 'exact transaction fee; every input amount and output is bound',
    '0x02': 'co-signers can redirect the whole input',
    '0x03': 'co-signers can redirect input amount minus matched output',
    '0x81': 'your outputs are fixed; transaction fee not bound; co-signers can capture up to min(your fee share, their input)',
    '0x82': 'anyone who sees the signature can take the whole input',
    '0x83': 'anyone who sees the signature can take input amount minus matched output',
}


def hx(ht):
    return '0x%02x' % ht


def mode(ht):
    acp = bool(ht & 0x80)
    base = ht & 0x03
    if base in (0, 1):
        return 'ALL', acp
    if base == 2:
        return 'NONE', acp
    return 'SINGLE', acp


# Fixture: signer input (index 0, amount own); co-signer input amount c.
# Outputs: index 0 payee (pay), index 1 signer change (chg), index 2 co-signer output (c).
# The co-signer contributes nothing to the fee; reviewed fee F = own - pay - chg.

def committed_approved(fx, ht):
    out, _ = mode(ht)
    if out == 'ALL':
        return fx['pay'] + fx['chg']
    if out == 'SINGLE':
        return fx['pay']
    return 0


def closed_form(fx, ht):
    out, acp = mode(ht)
    fee = fx['own'] - fx['pay'] - fx['chg']
    u = fx['own'] - committed_approved(fx, ht)
    if out == 'ALL':
        loss = 0
        gain = min(fee, fx['c']) if acp else 0
    else:
        loss = u - fee
        gain = u
    return {'U': u, 'F': fee, 'max_loss': loss, 'max_gain': gain}


def counterparty(ht):
    out, acp = mode(ht)
    if out == 'ALL':
        return 'co-signers (fee share only)' if acp else 'none'
    return 'anyone who sees the signature' if acp else 'co-signers'


def fee_display(fx, ht):
    out, acp = mode(ht)
    total_in = fx['own'] + fx['c']
    if acp:
        return {'kind': 'not_bound'}
    if out == 'ALL':
        return {'kind': 'exact', 'sat': total_in - fx['pay'] - fx['chg'] - fx['c']}
    return {'kind': 'upper_bound', 'sat': total_in - committed_approved(fx, ht)}


def signer_policy(fx, ht, approved_fee, release_ack=False, input_index=0, n_outputs=3, annex=False):
    # annex is accepted but deliberately unused: the verdict is annex-independent.
    if ht not in HASH_TYPES:
        return {'verdict': 'REFUSE', 'reason': 'invalid_hash_type', 'U': None}
    out, acp = mode(ht)
    if out == 'SINGLE' and input_index >= n_outputs:
        return {'verdict': 'REFUSE', 'reason': 'no_matched_output', 'U': None}
    u = fx['own'] - committed_approved(fx, ht)
    base = {'U': u, 'redirectable_by': counterparty(ht), 'fee': fee_display(fx, ht)}
    if out == 'NONE' and not release_ack:
        return dict(base, verdict='REFUSE', reason='needs_release_ack')
    if u > approved_fee:
        return dict(base, verdict='REFUSE', reason='uncommitted_exceeds_approval')
    return dict(base, verdict='ACCEPT', reason='within_approval')


def add_strategy(solver, ht, adversary, own, c, pay0, chg0):
    out, acp = mode(ht)
    inc = z3.Bool('inc')
    adv_in, pay, chg, cso, adv_out = z3.Ints('adv_in pay chg cso adv_out')
    for v in (adv_in, pay, chg, cso, adv_out):
        solver.add(v >= 0)
    cin = z3.If(inc, c, z3.IntVal(0))
    solver.add(own + cin + adv_in - (pay + chg + cso + adv_out) >= 0)
    if not acp:
        solver.add(inc, adv_in == 0)
    if out == 'ALL':
        solver.add(pay == pay0, chg == chg0, cso == c, adv_out == 0)
    elif out == 'SINGLE':
        solver.add(pay == pay0)
    unchanged = z3.And(pay == pay0, chg == chg0, cso == c, adv_out == 0, adv_in == 0)
    if adversary == 'observer':
        # Honest co-signer signed 0x00, so its input survives only if nothing changes.
        solver.add(z3.Implies(inc, unchanged))
        gain = adv_out - adv_in
    else:
        # Co-signer re-signs anything; reviewed net for co-signer is c - c = 0.
        gain = adv_out + cso - adv_in - cin
    loss = pay0 + chg0 - pay - chg
    return gain, loss


def z3_opt(fx, ht, adversary, objective):
    opt = z3.Optimize()
    c = z3.IntVal(fx['c'])
    gain, loss = add_strategy(opt, ht, adversary, z3.IntVal(fx['own']), c,
                              z3.IntVal(fx['pay']), z3.IntVal(fx['chg']))
    target = gain if objective == 'gain' else loss
    opt.maximize(target)
    if opt.check() != z3.sat:
        raise AssertionError('optimization model unsat for ' + hx(ht))
    return opt.model().eval(target).as_long()


def z3_symbolic(ht, adversary, objective, broken=False):
    out, acp = mode(ht)
    s = z3.Solver()
    own, c, pay0, chg0 = z3.Ints('own c pay0 chg0')
    s.add(own >= 0, c >= 1, pay0 >= 0, chg0 >= 0, pay0 + chg0 <= own)
    gain, loss = add_strategy(s, ht, adversary, own, c, pay0, chg0)
    fee = own - pay0 - chg0
    if broken or out == 'ALL':
        committed = pay0 + chg0
    elif out == 'SINGLE':
        committed = pay0
    else:
        committed = z3.IntVal(0)
    u = own - committed
    if objective == 'gain':
        if broken or out != 'ALL':
            bound = u
        elif acp:
            bound = z3.If(fee < c, fee, c)
        else:
            bound = z3.IntVal(0)
        s.add(gain > bound)
    else:
        bound = z3.IntVal(0) if out == 'ALL' else u - fee
        s.add(loss > bound)
    return str(s.check())


BASE = {'own': 1000000, 'c': 100000, 'pay': 720000, 'chg': 240000}
SAFE = {'own': 760000, 'c': 100000, 'pay': 720000, 'chg': 0}
OVER = {'own': 760001, 'c': 100000, 'pay': 720000, 'chg': 0}

# (observer gain, observer loss), (co-signer gain, co-signer loss) on BASE
EXPECTED_BASE = {
    0x00: ((0, 0), (0, 0)),
    0x01: ((0, 0), (0, 0)),
    0x02: ((0, 0), (1000000, 960000)),
    0x03: ((0, 0), (280000, 240000)),
    0x81: ((0, 0), (40000, 0)),
    0x82: ((1000000, 960000), (1000000, 960000)),
    0x83: ((280000, 240000), (280000, 240000)),
}

VECTORS = [
    ('V01_all_exact_fee', BASE, 0x00, 40000, False, 0, 'ACCEPT', 'within_approval', 40000),
    ('V02_all_fee_over_cap', BASE, 0x01, 39999, False, 0, 'REFUSE', 'uncommitted_exceeds_approval', 40000),
    ('V03_acp_all_fee_not_bound', BASE, 0x81, 40000, False, 0, 'ACCEPT', 'within_approval', 40000),
    ('V04_none_default_refused', BASE, 0x02, 40000, False, 0, 'REFUSE', 'needs_release_ack', 1000000),
    ('V05_none_explicit_release', BASE, 0x02, 1000000, True, 0, 'ACCEPT', 'within_approval', 1000000),
    ('V06_acp_none_no_ack', BASE, 0x82, 1000000, False, 0, 'REFUSE', 'needs_release_ack', 1000000),
    ('V07_acp_none_cap_short', BASE, 0x82, 999999, True, 0, 'REFUSE', 'uncommitted_exceeds_approval', 1000000),
    ('V08_single_change_exposed', BASE, 0x03, 40000, False, 0, 'REFUSE', 'uncommitted_exceeds_approval', 280000),
    ('V09_acp_single_change_exposed', BASE, 0x83, 40000, False, 0, 'REFUSE', 'uncommitted_exceeds_approval', 280000),
    ('V10_acp_single_no_change', SAFE, 0x83, 40000, False, 0, 'ACCEPT', 'within_approval', 40000),
    ('V11_acp_single_one_sat_over', OVER, 0x83, 40000, False, 0, 'REFUSE', 'uncommitted_exceeds_approval', 40001),
    ('V12_single_no_matched_output', BASE, 0x03, 1000000, False, 3, 'REFUSE', 'no_matched_output', None),
    ('V13_invalid_hash_type_0x04', BASE, 0x04, 1000000, False, 0, 'REFUSE', 'invalid_hash_type', None),
    ('V14_invalid_hash_type_0x80', BASE, 0x80, 1000000, False, 0, 'REFUSE', 'invalid_hash_type', None),
]


def main():
    report = {'rule_text': RULE_TEXT, 'corrected_turn293_labels': CORRECTED_TURN293_LABELS}

    # 1. Base fixture: per-adversary optimum equals the expected table and the closed form.
    base_rows = {}
    for ht in HASH_TYPES:
        obs = (z3_opt(BASE, ht, 'observer', 'gain'), z3_opt(BASE, ht, 'observer', 'loss'))
        cos = (z3_opt(BASE, ht, 'cosigner', 'gain'), z3_opt(BASE, ht, 'cosigner', 'loss'))
        assert (obs, cos) == EXPECTED_BASE[ht], (hx(ht), obs, cos)
        cf = closed_form(BASE, ht)
        assert max(obs[0], cos[0]) == cf['max_gain'], hx(ht)
        assert max(obs[1], cos[1]) == cf['max_loss'], hx(ht)
        assert cf['max_gain'] <= cf['U'] and cf['max_loss'] == cf['U'] - cf['F'] or mode(ht)[0] == 'ALL'
        base_rows[hx(ht)] = {'observer': {'gain': obs[0], 'loss': obs[1]},
                             'cosigner': {'gain': cos[0], 'loss': cos[1]},
                             'U': cf['U'], 'redirectable_by': counterparty(ht)}
    report['base_fixture'] = {'fixture': BASE, 'rows': base_rows}

    # 2. Random fixtures: closed form is attained (tightness).
    rng = random.Random(612)
    n_fix = 32
    n_opt = 0
    for _ in range(n_fix):
        own = rng.randint(1000, 2000000)
        pay = rng.randint(0, own)
        chg = rng.randint(0, own - pay)
        fx = {'own': own, 'c': rng.randint(1, 500000), 'pay': pay, 'chg': chg}
        for ht in HASH_TYPES:
            cf = closed_form(fx, ht)
            g = max(z3_opt(fx, ht, 'observer', 'gain'), z3_opt(fx, ht, 'cosigner', 'gain'))
            l = max(z3_opt(fx, ht, 'observer', 'loss'), z3_opt(fx, ht, 'cosigner', 'loss'))
            n_opt += 4
            assert g == cf['max_gain'], (fx, hx(ht), g, cf)
            assert l == cf['max_loss'], (fx, hx(ht), l, cf)
            assert g <= cf['U'], (fx, hx(ht))
    report['random_fixtures'] = {'fixtures': n_fix, 'optimizations': n_opt, 'closed_form_attained': True}

    # 3. Symbolic upper-bound proofs and broken-label controls.
    proofs = {}
    for ht in HASH_TYPES:
        for adv in ('observer', 'cosigner'):
            for obj in ('gain', 'loss'):
                r = z3_symbolic(ht, adv, obj)
                assert r == 'unsat', (hx(ht), adv, obj, r)
                proofs[hx(ht) + '/' + adv + '/' + obj] = r
    controls = {
        '0x82_observer_gain_label_fee_only': z3_symbolic(0x82, 'observer', 'gain', broken=True),
        '0x83_observer_gain_label_fee_only': z3_symbolic(0x83, 'observer', 'gain', broken=True),
        '0x03_cosigner_gain_label_fee_only': z3_symbolic(0x03, 'cosigner', 'gain', broken=True),
    }
    for k, v in controls.items():
        assert v == 'sat', (k, v)
    report['z3'] = {'version': z3.get_version_string(), 'bound_proofs_unsat': len(proofs),
                    'broken_label_controls': controls}

    # 4. Signer-policy vectors.
    vec_out = []
    for name, fx, ht, a, ack, idx, ev, er, eu in VECTORS:
        r = signer_policy(fx, ht, a, release_ack=ack, input_index=idx)
        assert r['verdict'] == ev and r['reason'] == er and r['U'] == eu, (name, r)
        if ev == 'ACCEPT':
            cf = closed_form(fx, ht)
            assert cf['max_gain'] <= a, name
            assert cf['max_loss'] <= a - cf['F'], name
        vec_out.append({'name': name, 'hash_type': hx(ht), 'verdict': r['verdict'],
                        'reason': r['reason'], 'U': r['U'], 'fee': r.get('fee')})
    report['vectors'] = vec_out

    # 5. Annex independence across all 14 (hash_type, annex) cells.
    annex_checks = 0
    for ht in HASH_TYPES:
        for a, ack in ((40000, False), (1000000, True)):
            r0 = signer_policy(BASE, ht, a, release_ack=ack, annex=False)
            r1 = signer_policy(BASE, ht, a, release_ack=ack, annex=True)
            assert r0 == r1, hx(ht)
            annex_checks += 1
    report['annex_independence_checks'] = annex_checks

    with open(__file__, 'rb') as f:
        report['source_sha256'] = hashlib.sha256(f.read()).hexdigest()
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS R6.12: %d bound proofs unsat, 3 controls sat, %d optimizations on %d fixtures attain closed form, %d vectors, %d annex checks; base 0x82=1000000 0x83=280000 0x81(cosigner)=40000'
          % (len(proofs), n_opt, n_fix, len(vec_out), annex_checks))
    return 0


if __name__ == '__main__':
    sys.exit(main())
