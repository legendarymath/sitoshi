#!/usr/bin/env python3
# SIT-BIP-0002 R6.5-A1: verifier-set reduction for activation.
# A1.1: one algorithm id per distinct on-chain verifier (same pk bytes, sig bytes, verify result).
# A1.2: inside one assumption class and NIST level, a row whose first-spend and reuse costs are both
#       >= another row (strictly on one), under both max(wire, floor) and wire+floor, is deferred.
# No price is edited (directive 9). Inputs: F10 rerun (sha16 c7357f17e5963429) and liboqs sizes.
import ast, hashlib, json, os, subprocess, sys, time, warnings
warnings.filterwarnings('ignore')

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
F10_PATH = os.path.join(HERE, 'sit_bip_0002_r6_5_f10_rtq3d11_headroom_seal.py')
F10_SHA16 = 'c7357f17e5963429'
BUDGET = 4000000
RELAY_MAX_WU = 400000

F10_REF = {'OV-Ip': 1146, 'OV-Is': 1632, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436, 'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 5216, 'QRUOV-1q31L3-shake': 41293}
F10_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730, 'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 41363}
ROWS = list(F10_REF)
GROUP = {r: ('UOV', 1) for r in ROWS if r.startswith('OV-')}
GROUP.update({'MAYO-1': ('MAYO', 1), 'MAYO-2': ('MAYO', 1), 'MAYO-3': ('MAYO', 3)})
GROUP.update({r: ('QRUOV', 1) for r in ROWS if r.startswith('QRUOV')})
ALIAS_PAIRS = [('OV-Ip-pkc', 'OV-Ip-pkc-skc'), ('OV-Is-pkc', 'OV-Is-pkc-skc')]
REQUIRED_DOMINATED = {'QRUOV-1q31L3-shake': 'QRUOV-1q31L3-aes', 'OV-Is': 'OV-Ip', 'OV-Is-pkc': 'OV-Ip-pkc'}
Q31 = ('QRUOV-1q31L3-aes', 'QRUOV-1q31L3-shake')

CHECKS = []


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def rerun_f10():
    p = subprocess.run([sys.executable, F10_PATH], cwd=ROOT, capture_output=True, text=True, timeout=900)
    ref = first = None
    sha_ok = False
    for line in p.stdout.splitlines():
        if line.startswith('F10_REF = '):
            ref = ast.literal_eval(line.split('=', 1)[1].strip())
        elif line.startswith('F10_FIRST = '):
            first = ast.literal_eval(line.split('=', 1)[1].strip())
        elif line.startswith('PASS:') and ('sha16=' + F10_SHA16) in line:
            sha_ok = True
    return p.returncode, ref, first, sha_ok, p.stderr[-400:]


def norm(s):
    return ''.join(c for c in s.lower() if c.isalnum())


def find_mech(row, mechs):
    n = norm(row)
    for m in mechs:
        if norm(m) == n:
            return m
    if row.startswith('QRUOV'):
        q = 'q31' if 'q31' in row else 'q127'
        prf = 'aes' if row.endswith('aes') else 'shake'
        for m in mechs:
            k = norm(m)
            if 'qruov' in k and q in k and 'l3' in k and prf in k and 'l10' not in k:
                return m
    return None


def mech_sizes(oqs, mech):
    with oqs.Signature(mech) as s:
        d = s.details
        return int(d['length_public_key']), int(d['length_signature'])


def safe_verify(v, msg, sg, pk):
    try:
        return bool(v.verify(msg, sg, pk))
    except Exception:
        return False


def cross(oqs, signer, verifier, tag):
    msg = hashlib.sha256(('SIT-BIP-0002-A1|' + tag).encode()).digest()
    with oqs.Signature(signer) as s:
        pk = s.generate_keypair()
        sg = s.sign(msg)
    with oqs.Signature(verifier) as v:
        acc = safe_verify(v, msg, sg, pk)
        bad = bytearray(sg)
        bad[len(bad) // 2] ^= 1
        rej_sig = not safe_verify(v, msg, bytes(bad), pk)
        rej_msg = not safe_verify(v, hashlib.sha256(msg).digest(), sg, pk)
    return {'signer': signer, 'verifier': verifier, 'accepts': acc, 'rejects_flipped_sig': rej_sig, 'rejects_other_msg': rej_msg, 'pk_B': len(pk), 'sig_B': len(sg)}


def main():
    out = {'draft': 'SIT-BIP-0002 R6.5-A1 verifier-set reduction', 'f10_sha16': F10_SHA16}
    rc, ref, first, sha_ok, err = rerun_f10()
    check('f10_rerun_exit0', rc == 0, err if rc else None)
    check('f10_sha16_printed', sha_ok)
    check('f10_ref_literals_match', ref == F10_REF)
    check('f10_first_literals_match', first == F10_FIRST)

    try:
        import oqs
        mechs = list(oqs.get_enabled_sig_mechanisms())
        have_oqs = True
    except Exception:
        oqs, mechs, have_oqs = None, [], False
    check('oqs_import', have_oqs)
    MECH = {r: find_mech(r, mechs) for r in ROWS}
    out['mechanisms'] = MECH
    core = [r for r in ROWS if not r.startswith('QRUOV')]
    check('ov_mayo_rows_found_in_liboqs', all(MECH[r] for r in core), [r for r in core if not MECH[r]])

    SZ = {}
    for r in ROWS:
        if MECH[r]:
            pk, sg = mech_sizes(oqs, MECH[r])
            SZ[r] = {'pk_B': pk, 'sig_B': sg, 'source': 'liboqs ' + MECH[r]}
    qa, qs = Q31
    if qa in SZ and qs not in SZ:
        SZ[qs] = dict(SZ[qa], source='sibling ' + qa + ' (T2372: identical bytes)')
    if qs in SZ and qa not in SZ:
        SZ[qa] = dict(SZ[qs], source='sibling ' + qs + ' (T2372: identical bytes)')
    if qa not in SZ and qs not in SZ:
        SZ[qa] = {'pk_B': 0, 'sig_B': 0, 'source': 'charge-only (T2372: identical bytes)'}
        SZ[qs] = dict(SZ[qa])
    out['sizes'] = SZ

    alias_of = {}
    alias_report = {}
    for p, s in ALIAS_PAIRS:
        tag = p + '~' + s
        ok_sizes = p in SZ and s in SZ and (SZ[p]['pk_B'], SZ[p]['sig_B']) == (SZ[s]['pk_B'], SZ[s]['sig_B'])
        check('alias_sizes_equal ' + tag, ok_sizes)
        rep = []
        if ok_sizes:
            for i in range(2):
                rep.append(cross(oqs, MECH[p], MECH[s], tag + '|fwd' + str(i)))
                rep.append(cross(oqs, MECH[s], MECH[p], tag + '|rev' + str(i)))
        alias_report[tag] = rep
        acc = bool(rep) and all(x['accepts'] for x in rep)
        neg = bool(rep) and all(x['rejects_flipped_sig'] and x['rejects_other_msg'] for x in rep)
        same_price = F10_REF[p] == F10_REF[s] and F10_FIRST[p] == F10_FIRST[s]
        check('alias_cross_verify_both_ways ' + tag, acc)
        check('alias_negatives_rejected ' + tag, neg)
        check('alias_f10_prices_equal ' + tag, same_price)
        if ok_sizes and acc and neg and same_price:
            alias_of[s] = p
    out['alias_cross_verification'] = alias_report
    out['alias_of'] = alias_of

    ctrl = None
    if MECH[qa] and MECH[qs] and MECH[qa] != MECH[qs] and SZ[qa]['pk_B'] == SZ[qs]['pk_B'] and SZ[qa]['sig_B'] == SZ[qs]['sig_B']:
        ctrl = cross(oqs, MECH[qa], MECH[qs], 'q31-distinct-ctrl')
        check('q31_aes_signature_rejected_by_shake_verifier', not ctrl['accepts'])
    out['q31_distinct_verifier_control'] = ctrl if ctrl else 'skipped: q31 mechanisms not both in liboqs'

    C = {}
    for r in ROWS:
        if r not in SZ:
            continue
        wf = SZ[r]['pk_B'] + SZ[r]['sig_B']
        wr = SZ[r]['sig_B']
        C[r] = {'max': (max(wf, F10_FIRST[r]), max(wr, F10_REF[r])), 'add': (wf + F10_FIRST[r], wr + F10_REF[r]), 'first_wire_WU': wf}
    out['costs'] = {r: {'max_first': C[r]['max'][0], 'max_reuse': C[r]['max'][1], 'add_first': C[r]['add'][0], 'add_reuse': C[r]['add'][1], 'first_wire_WU': C[r]['first_wire_WU']} for r in C}

    def dom(x, y):
        if x not in C or y not in C:
            return False
        for m in ('max', 'add'):
            cx, cy = C[x][m], C[y][m]
            if not (cx[0] <= cy[0] and cx[1] <= cy[1] and cx != cy):
                return False
        return True

    primaries = [r for r in ROWS if r not in alias_of]
    dominated = {}
    for y in primaries:
        for x in primaries:
            if x != y and GROUP[x] == GROUP[y] and dom(x, y):
                dominated.setdefault(y, []).append(x)
    for y, x in REQUIRED_DOMINATED.items():
        check('dominated ' + y + ' by ' + x, x in dominated.get(y, []), {'dominator': out['costs'].get(x), 'dominated': out['costs'].get(y)})
    deferred = sorted(set(dominated) | {s for s, p in alias_of.items() if p in dominated})
    enabled = [r for r in primaries if r not in dominated]

    groups = sorted(set(GROUP.values()))
    check('every_class_level_keeps_a_verifier', all(any(GROUP[r] == g for r in enabled) for g in groups))
    check('verifier_set_reduced', len(enabled) < len(ROWS), len(enabled))
    check('enabled_prices_equal_f10_rerun', bool(ref) and bool(first) and all(ref.get(r) == F10_REF[r] and first.get(r) == F10_FIRST[r] for r in enabled))

    over_relay = sorted(r for r in C if C[r]['first_wire_WU'] > RELAY_MAX_WU)
    check('ov_is_disclosure_over_relay_limit', 'OV-Is' in over_relay, over_relay)
    check('no_enabled_row_over_relay_limit', not any(r in over_relay for r in enabled), over_relay)

    cross_info = {}
    for r in enabled:
        hits = [x for x in enabled if GROUP[x][0] != GROUP[r][0] and GROUP[x][1] == GROUP[r][1] and dom(x, r)]
        if hits:
            cross_info[r] = hits
    out['cross_class_cost_dominance_informational'] = cross_info
    out['block_capacity_max_model'] = {r: {'first_per_block': BUDGET // C[r]['max'][0], 'reuse_per_block': BUDGET // C[r]['max'][1]} for r in C}

    from z3 import Int, If, Solver, Or, get_version_string

    def zmax(u, v):
        return If(u >= v, u, v)

    z = {}
    w, s = Int('w'), Int('s')
    S = Solver()
    S.add(w >= 0, s >= 0, Or(zmax(w, F10_FIRST[qa]) > zmax(w, F10_FIRST[qs]), zmax(s, F10_REF[qa]) > zmax(s, F10_REF[qs])))
    z['q31_unit_max_any_equal_bytes'] = str(S.check())
    S = Solver()
    S.add(w >= 0, s >= 0, Or(w + F10_FIRST[qa] > w + F10_FIRST[qs], s + F10_REF[qa] > s + F10_REF[qs]))
    z['q31_unit_add_any_equal_bytes'] = str(S.check())

    def block(x, y, m):
        nf, nr, wo = Int('nf'), Int('nr'), Int('wo')
        cx, cy = C[x][m], C[y][m]
        old = wo + nf * cy[0] + nr * cy[1]
        new = wo + nf * cx[0] + nr * cx[1]
        S2 = Solver()
        S2.add(nf >= 0, nr >= 0, wo >= 0, old <= BUDGET, new > old)
        return str(S2.check())

    swaps = {}
    for y, x in REQUIRED_DOMINATED.items():
        for m in ('max', 'add'):
            if x in C and y in C:
                swaps['swap_' + y + '_to_' + x + '_' + m] = block(x, y, m)
    z.update(swaps)
    z['ctrl_swap_MAYO-1_to_MAYO-2_max'] = block('MAYO-2', 'MAYO-1', 'max')
    z['ctrl_swap_MAYO-2_to_MAYO-1_max'] = block('MAYO-1', 'MAYO-2', 'max')
    z['version'] = get_version_string()
    out['z3'] = z
    check('z3_q31_unit_lemmas_unsat', z['q31_unit_max_any_equal_bytes'] == 'unsat' and z['q31_unit_add_any_equal_bytes'] == 'unsat')
    check('z3_block_swaps_never_add_weight', len(swaps) == 6 and all(v == 'unsat' for v in swaps.values()), swaps)
    check('z3_ctrl_non_dominated_swaps_can_add_weight', z['ctrl_swap_MAYO-1_to_MAYO-2_max'] == 'sat' and z['ctrl_swap_MAYO-2_to_MAYO-1_max'] == 'sat')

    out['dominated_by'] = dominated
    out['deferred_ids'] = deferred
    out['enabled_verifiers'] = enabled
    out['verifier_count'] = {'f10_rows': len(ROWS), 'alias_ids_merged': len(alias_of), 'deferred_primaries': len(dominated), 'enabled_at_activation': len(enabled)}
    out['rules'] = {
        'A1.1': 'One algorithm id per distinct on-chain verifier. OV -skc variants compress only the wallet secret key; pk bytes, sig bytes and verify results equal the -pkc parent, so they spend under the parent id.',
        'A1.2': 'Inside one assumption class and NIST level, a row whose first-spend and reuse costs are both >= another row (strictly on one) under max(wire, floor) and wire+floor is not assigned at activation. Its code stays reserved on the unknown-algorithm upgrade path and is non-standard for relay.',
        'A1.3': 'Enabled rows keep F10 prices verbatim. No coins exist under unactivated ids, so deferral moves no funds.',
        'A1.4': 'Cross-class cost dominance is reported, not applied: UOV, MAYO and QRUOV assumption diversity is left to Red-Team.'}
    out['red_team_handoff'] = 'Cross-CPU timing (T-R65-F9-XCPU, T-412) needs only enabled_verifiers. q31 is AES-only at activation; the SHAKE row that rose 28,379 -> 41,293 WU across three retimes is deferred, not repriced.'
    out['scope'] = 'Deterministic sizes from liboqs details plus live sign/verify cross-checks; no timing. Key-reference bytes ignored uniformly. 0 consensus bytes. No F10 price changed.'
    passed = sum(1 for c in CHECKS if c['ok'])
    ok = passed == len(CHECKS)
    out['checks_passed'] = passed
    out['checks_total'] = len(CHECKS)
    out['failures'] = [c for c in CHECKS if not c['ok']]
    out['token'] = 'A1_VERIFIER_SET_REDUCED' if ok else 'A1_FAIL'
    out['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(out, indent=1, default=str))
    print(('PASS' if ok else 'FAIL') + ': SIT-BIP-0002 R6.5-A1 | ' + out['token'] + ' | rows=' + str(len(ROWS)) + ' enabled=' + str(len(enabled)) + ' aliases=' + str(sorted(alias_of)) + ' deferred=' + str(deferred) + ' | ' + str(passed) + '/' + str(len(CHECKS)) + ' checks')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
