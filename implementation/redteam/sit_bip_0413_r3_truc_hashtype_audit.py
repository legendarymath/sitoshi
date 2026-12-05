#!/usr/bin/env python3
# Red-Team audit of SIT-BIP-0413 R3 (Turn 963): TRUC-bound hash type 0x41.
# A: does 0x41 close OTS-PIN-1 (v3 -> v2 downgrade, 0x41 -> 0x40 relabel)?
# B: does R3 close OTS-P1-GAP (OTS input + unsigned P2A input, nLockTime malleation)?
# C: pin-clearing economics, reproducing the Turn 960/963 numbers, plus P-1R3 sponsor cost.
# D: TRUC child-size limit for one-time PQ owners.
# Z3: 0x41 validity scope, economic saving, and the relay-policy gap.
# Signatures are modelled as HMAC-SHA256 under a secret per-input key. This tests
# digest binding (which transaction fields a signature commits to), not PQ unforgeability.
import copy, hashlib, hmac, json, random, sys

SEED = 4134
TRIALS = 2000
OTS, OTS_TRUC, DEFAULT = 0x40, 0x41, 0x00
P2A_SPK = bytes.fromhex('51024e73')
P2TR_PREFIX = bytes.fromhex('5120')
TRUC_PARENT_VB, TRUC_CHILD_VB, V2_PKG_VB = 10000, 1000, 101000
TRUC_PKG_VB = TRUC_PARENT_VB + TRUC_CHILD_VB
FAILURES = []


def check(name, cond):
    if not cond:
        FAILURES.append(name)


def sha(b):
    return hashlib.sha256(b).digest()


def tagged(tag, msg):
    t = sha(tag.encode())
    return sha(t + t + msg)


def u32(x):
    return x.to_bytes(4, 'little')


def u64(x):
    return x.to_bytes(8, 'little')


def cs(b):
    assert len(b) < 253
    return bytes([len(b)]) + b


def ser_out(o):
    return u64(o['value']) + cs(o['spk'])


def ser_prev(i):
    return i['prev'][0] + u32(i['prev'][1])


def txid(tx):
    b = u32(tx['version']) + bytes([len(tx['vin'])])
    for i in tx['vin']:
        b += ser_prev(i) + bytes(1) + u32(i['seq'])
    b += bytes([len(tx['vout'])])
    for o in tx['vout']:
        b += ser_out(o)
    b += u32(tx['locktime'])
    return sha(sha(b))[::-1]


def ots_msg(tx, i, ht):
    # R2/R3 digest: hash type, own outpoint/amount/spk/sequence, paired output i.
    # Omits nVersion, nLockTime and every other input and output.
    if i >= len(tx['vout']):
        return None
    inp = tx['vin'][i]
    m = bytes([ht]) + ser_prev(inp) + u64(inp['value']) + cs(inp['spk']) + u32(inp['seq']) + ser_out(tx['vout'][i])
    return tagged('SitoshiOTS/R3', m)


def bip341_msg(tx, i):
    vin = tx['vin']
    m = bytes([DEFAULT]) + u32(tx['version']) + u32(tx['locktime'])
    m += sha(b''.join(ser_prev(x) for x in vin))
    m += sha(b''.join(u64(x['value']) for x in vin))
    m += sha(b''.join(cs(x['spk']) for x in vin))
    m += sha(b''.join(u32(x['seq']) for x in vin))
    m += sha(b''.join(ser_out(o) for o in tx['vout']))
    m += u32(i)
    return tagged('TapSighash', m)


def digest(tx, i):
    inp = tx['vin'][i]
    if inp['kind'] == 'ots':
        return ots_msg(tx, i, inp['ht'])
    if inp['kind'] == 'keypath':
        return bip341_msg(tx, i)
    return None


def mac(key, d):
    return hmac.new(key, d, hashlib.sha256).digest()


def sign_missing(tx):
    for i, inp in enumerate(tx['vin']):
        if inp['kind'] in ('ots', 'keypath') and inp['sig'] is None:
            d = digest(tx, i)
            assert d is not None
            inp['sig'] = mac(inp['key'], d)
    return tx


def input_valid(tx, i):
    inp = tx['vin'][i]
    if inp['kind'] == 'p2a':
        return True
    if inp['kind'] == 'ots':
        ht = inp['ht']
        if ht not in (OTS, OTS_TRUC):
            return False
        if ht == OTS_TRUC and tx['version'] != 3:
            return False
        if ht == OTS and tx['version'] < 2:
            return False
    d = digest(tx, i)
    if d is None or inp['sig'] is None:
        return False
    return hmac.compare_digest(inp['sig'], mac(inp['key'], d))


def all_valid(tx):
    return all(input_valid(tx, i) for i in range(len(tx['vin'])))


def p1_as_written(tx):
    # R2/R3 P-1: reject only transactions whose inputs are all OTS-signed.
    return not all(x['kind'] == 'ots' for x in tx['vin'])


def p1_r3(tx):
    # Proposed P-1R3: at least one input signature commits nVersion and nLockTime.
    return any(x['kind'] == 'keypath' for x in tx['vin'])


def new_in(rng, kind, ht=None):
    if kind == 'p2a':
        return dict(prev=(rng.randbytes(32), 0), value=240, spk=P2A_SPK, seq=0xFFFFFFFD,
                    kind='p2a', key=None, ht=None, sig=None)
    return dict(prev=(rng.randbytes(32), rng.randrange(4)), value=rng.randrange(10000, 10 ** 8),
                spk=P2TR_PREFIX + rng.randbytes(32), seq=0xFFFFFFFD, kind=kind,
                key=rng.randbytes(32), ht=ht, sig=None)


def new_out(rng):
    return dict(value=rng.randrange(546, 10 ** 8), spk=P2TR_PREFIX + rng.randbytes(32))


def rebuild(rng, owner, paired, version, n_other, slot, locktime):
    vin = [new_in(rng, 'keypath') for _ in range(n_other)]
    vout = [new_out(rng) for _ in range(n_other)]
    vin.insert(slot, copy.deepcopy(owner))
    vout.insert(slot, copy.deepcopy(paired))
    return sign_missing(dict(version=version, locktime=locktime, vin=vin, vout=vout))


def ots_index(tx):
    return next(i for i, x in enumerate(tx['vin']) if x['kind'] == 'ots')


def owner_ok(tx):
    return input_valid(tx, ots_index(tx))


def alt(rng, owner, paired, version, locktime):
    m = rng.randrange(0, 6)
    return owner_ok(rebuild(rng, owner, paired, version, m, rng.randrange(m + 1), locktime))


def section_a(rng):
    keys = ['positive', 'rebuild_v3_new_slot_locktime_valid', 'downgrade_v2_valid', 'downgrade_v1_valid',
            'relabel_0x40_in_v2_valid', 'relabel_0x40_in_v3_valid', 'paired_value_changed_valid',
            'paired_spk_changed_valid', 'control_0x40_in_v2_valid', 'control_0x40_in_v3_valid']
    c = dict((k, 0) for k in keys)
    for _ in range(TRIALS):
        n = rng.randrange(0, 4)
        lt = rng.randrange(0, 900000)
        tx = rebuild(rng, new_in(rng, 'ots', OTS_TRUC), new_out(rng), 3, n, rng.randrange(n + 1), lt)
        s = ots_index(tx)
        owner, paired = tx['vin'][s], tx['vout'][s]
        c['positive'] += all_valid(tx)
        c['rebuild_v3_new_slot_locktime_valid'] += alt(rng, owner, paired, 3, lt + 1 + rng.randrange(1000))
        c['downgrade_v2_valid'] += alt(rng, owner, paired, 2, lt)
        c['downgrade_v1_valid'] += alt(rng, owner, paired, 1, lt)
        rel = copy.deepcopy(owner)
        rel['ht'] = OTS
        c['relabel_0x40_in_v2_valid'] += alt(rng, rel, paired, 2, lt)
        c['relabel_0x40_in_v3_valid'] += alt(rng, rel, paired, 3, lt)
        pv = dict(paired)
        pv['value'] = paired['value'] - 1
        c['paired_value_changed_valid'] += alt(rng, owner, pv, 3, lt)
        ps = dict(paired)
        ps['spk'] = P2TR_PREFIX + rng.randbytes(32)
        c['paired_spk_changed_valid'] += alt(rng, owner, ps, 3, lt)
        t0 = rebuild(rng, new_in(rng, 'ots', OTS), new_out(rng), 2, n, rng.randrange(n + 1), lt)
        s0 = ots_index(t0)
        c['control_0x40_in_v2_valid'] += alt(rng, t0['vin'][s0], t0['vout'][s0], 2, lt + 7)
        c['control_0x40_in_v3_valid'] += alt(rng, t0['vin'][s0], t0['vout'][s0], 3, lt + 7)
    T = TRIALS
    check('A positive', c['positive'] == T)
    check('A rebuild v3', c['rebuild_v3_new_slot_locktime_valid'] == T)
    for k in ('downgrade_v2_valid', 'downgrade_v1_valid', 'relabel_0x40_in_v2_valid',
              'relabel_0x40_in_v3_valid', 'paired_value_changed_valid', 'paired_spk_changed_valid'):
        check('A ' + k, c[k] == 0)
    check('A control 0x40 v2', c['control_0x40_in_v2_valid'] == T)
    check('A control 0x40 v3', c['control_0x40_in_v3_valid'] == T)
    return c


def section_b(rng):
    keys = ['parent_valid', 'locktime_malleated_valid', 'version_malleated_valid', 'txid_changed',
            'child_orphaned', 'child_rebind_needs_second_sig', 'p1_as_written_admits_ots_p2a',
            'p1_r3_admits_ots_p2a', 'p1_as_written_admits_all_ots', 'sponsored_valid',
            'sponsored_locktime_malleated_valid', 'p1_r3_admits_sponsored', 'responsor_owner_sig_survives']
    c = dict((k, 0) for k in keys)
    for _ in range(TRIALS):
        lt = rng.randrange(0, 900000)
        k2_out = new_out(rng)
        parent = sign_missing(dict(version=3, locktime=lt,
                                   vin=[new_in(rng, 'ots', OTS_TRUC), new_in(rng, 'p2a')], vout=[k2_out]))
        c['parent_valid'] += all_valid(parent)
        child_in = dict(prev=(txid(parent), 0), value=k2_out['value'], spk=k2_out['spk'], seq=0xFFFFFFFD,
                        kind='ots', key=rng.randbytes(32), ht=OTS_TRUC, sig=None)
        child = sign_missing(dict(version=3, locktime=0, vin=[child_in], vout=[new_out(rng)]))
        mal = copy.deepcopy(parent)
        mal['locktime'] = lt + 1 + rng.randrange(1000)
        ok = all_valid(mal)
        c['locktime_malleated_valid'] += ok
        vm = copy.deepcopy(parent)
        vm['version'] = 2
        c['version_malleated_valid'] += all_valid(vm)
        if ok and txid(mal) != txid(parent):
            c['txid_changed'] += 1
            c['child_orphaned'] += child['vin'][0]['prev'][0] != txid(mal)
            rb = copy.deepcopy(child)
            rb['vin'][0]['prev'] = (txid(mal), 0)
            c['child_rebind_needs_second_sig'] += not all_valid(rb)
        c['p1_as_written_admits_ots_p2a'] += p1_as_written(parent)
        c['p1_r3_admits_ots_p2a'] += p1_r3(parent)
        allots = sign_missing(dict(version=3, locktime=0,
                                   vin=[new_in(rng, 'ots', OTS_TRUC), new_in(rng, 'ots', OTS_TRUC)],
                                   vout=[new_out(rng), new_out(rng)]))
        c['p1_as_written_admits_all_ots'] += p1_as_written(allots)
        sp = rebuild(rng, new_in(rng, 'ots', OTS_TRUC), new_out(rng), 3, 1, 0, lt)
        c['sponsored_valid'] += all_valid(sp)
        m2 = copy.deepcopy(sp)
        m2['locktime'] = lt + 1
        c['sponsored_locktime_malleated_valid'] += all_valid(m2)
        c['p1_r3_admits_sponsored'] += p1_r3(sp)
        rs = rebuild(rng, sp['vin'][0], sp['vout'][0], 3, 1, 1, lt)
        c['responsor_owner_sig_survives'] += all_valid(rs)
    T = TRIALS
    for k in ('parent_valid', 'locktime_malleated_valid', 'txid_changed', 'child_orphaned',
              'child_rebind_needs_second_sig', 'p1_as_written_admits_ots_p2a', 'sponsored_valid',
              'p1_r3_admits_sponsored', 'responsor_owner_sig_survives'):
        check('B ' + k, c[k] == T)
    for k in ('version_malleated_valid', 'p1_r3_admits_ots_p2a', 'p1_as_written_admits_all_ots',
              'sponsored_locktime_malleated_valid'):
        check('B ' + k, c[k] == 0)
    return c


def unpin(ov, rate, pkg):
    pin_rate = rate - 1
    attacker = pkg * pin_rate
    fee = attacker + ov
    return dict(pin_package_vsize=pkg, attacker_fee_at_risk_sat=attacker,
                owner_unpin_fee_sat=fee, owner_extra_sat=fee - ov * rate)


PROFILES = (('SLH-DSA-SHA2-128s', 2178), ('WOTS+ n16 w16 size model', 482))


def section_c():
    rows = []
    for name, ov in PROFILES:
        for rate in (10, 20, 50, 100):
            rows.append(dict(profile=name, owner_vsize=ov, inclusion_sat_per_vb=rate,
                             r3_0x40_v2_pin=unpin(ov, rate, V2_PKG_VB),
                             r3_0x41_truc_pin=unpin(ov, rate, TRUC_PKG_VB)))
    slh10, w100 = rows[0], rows[7]
    check('C slh10 v2 889398', slh10['r3_0x40_v2_pin']['owner_extra_sat'] == 889398)
    check('C slh10 0x41 79398', slh10['r3_0x41_truc_pin']['owner_extra_sat'] == 79398)
    check('C wots100 v2 9951282', w100['r3_0x40_v2_pin']['owner_extra_sat'] == 9951282)
    check('C wots100 0x41 1041282', w100['r3_0x41_truc_pin']['owner_extra_sat'] == 1041282)
    sponsor = dict(sponsor_input_wu=4 * (36 + 1 + 4) + (1 + 1 + 64), sponsor_change_output_wu=4 * (8 + 1 + 34))
    check('C sponsor input 230 WU', sponsor['sponsor_input_wu'] == 230)
    return dict(rows=rows, headline_slh_10=slh10, p1r3_sponsor_cost=sponsor)


def section_d():
    out = {}
    for name, ov in PROFILES:
        out[name] = dict(owner_vsize=ov, fits_truc_child=ov <= TRUC_CHILD_VB, fits_truc_parent=ov <= TRUC_PARENT_VB)
    check('D slh cannot be TRUC child', not out['SLH-DSA-SHA2-128s']['fits_truc_child'])
    check('D wots fits TRUC child', out['WOTS+ n16 w16 size model']['fits_truc_child'])
    return out


def z3_checks():
    try:
        import z3
    except ImportError:
        check('z3 available', False)
        return {'available': False}
    res = {}
    v, ht = z3.Ints('v ht')
    valid = z3.Or(z3.And(ht == OTS_TRUC, v == 3), z3.And(ht == OTS, v >= 2))
    s = z3.Solver()
    s.add(valid, ht == OTS_TRUC, v != 3)
    res['0x41_valid_outside_v3'] = str(s.check())
    r, ov = z3.Ints('r ov')
    e41 = TRUC_PKG_VB * (r - 1) + ov - ov * r
    ev2 = V2_PKG_VB * (r - 1) + ov - ov * r
    base = [r >= 2, r <= 100000, ov >= 1, ov <= TRUC_PARENT_VB]
    s = z3.Solver()
    s.add(*base)
    s.add(e41 >= ev2)
    res['0x41_extra_ge_v2_extra'] = str(s.check())
    s = z3.Solver()
    s.add(*base)
    s.add(ev2 - e41 != (V2_PKG_VB - TRUC_PKG_VB) * (r - 1))
    res['saving_not_90000_per_sat_vb'] = str(s.check())
    k = z3.Ints('k0 k1 k2')  # 0 = OTS, 1 = P2A (unsigned), 2 = BIP-341 key path
    dom = [z3.And(x >= 0, x <= 2) for x in k]
    malleable = z3.And(*[x != 2 for x in k])
    p1w = z3.Not(z3.And(*[x == 0 for x in k]))
    p1r3 = z3.Or(*[x == 2 for x in k])
    s = z3.Solver()
    s.add(*dom)
    s.add(p1w, malleable, z3.Or(*[x == 0 for x in k]))
    res['p1_as_written_admits_malleable_ots_tx'] = str(s.check())
    if res['p1_as_written_admits_malleable_ots_tx'] == 'sat':
        mdl = s.model()
        res['gap_counterexample_kinds'] = [mdl.eval(x).as_long() for x in k]
    s = z3.Solver()
    s.add(*dom)
    s.add(p1r3, malleable)
    res['p1_r3_admits_malleable_tx'] = str(s.check())
    for key in ('0x41_valid_outside_v3', '0x41_extra_ge_v2_extra', 'saving_not_90000_per_sat_vb',
                'p1_r3_admits_malleable_tx'):
        check('Z3 ' + key, res[key] == 'unsat')
    check('Z3 gap reproduced', res['p1_as_written_admits_malleable_ots_tx'] == 'sat')
    return res


def main():
    rng = random.Random(SEED)
    a = section_a(rng)
    b = section_b(rng)
    c = section_c()
    d = section_d()
    z = z3_checks()
    pin_closed = a['downgrade_v2_valid'] == 0 and a['relabel_0x40_in_v2_valid'] == 0
    gap_open = b['p1_as_written_admits_ots_p2a'] > 0 and b['locktime_malleated_valid'] > 0
    findings = {
        'OTS-PIN-1': 'CLOSED by R3 hash type 0x41' if pin_closed else 'OPEN',
        'OTS-P1-GAP': 'OPEN in R3: OTS + unsigned P2A parent passes P-1 and its txid is malleable via nLockTime' if gap_open else 'CLOSED',
        'fix_P-1R3': 'relay an OTS (0x40/0x41) transaction only if at least one input carries a signature committing nVersion and nLockTime; cost one 230 WU key-path sponsor input; fee bumps re-sponsor without a new OTS signature',
        'W-TRUC-CHILD': 'a 2,178 vB SLH-DSA-128s OTS spend exceeds the 1,000 vB TRUC child cap, so it can only be a TRUC parent',
    }
    out = dict(audit='SIT-BIP-0413 R3 (Turn 963)', seed=SEED, trials=TRIALS,
               scope='HMAC stand-in for one-time signatures; tests digest field binding and relay policy, not PQ unforgeability',
               A_ots_pin_1=a, B_ots_p1_gap=b, C_economics=c, D_truc_child=d, z3=z,
               findings=findings, failures=FAILURES, status='PASS' if not FAILURES else 'FAIL')
    print(json.dumps(out, indent=1, sort_keys=True))
    sys.exit(0 if not FAILURES else 1)


if __name__ == '__main__':
    main()
