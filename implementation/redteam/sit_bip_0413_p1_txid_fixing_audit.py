#!/usr/bin/env python3
"""Red-Team audit of the SIT-BIP-0413 R3 relay fix proposed in Turn 970.

Turn 970 proposed P-1R3: relay an OTS (0x40/0x41) transaction only if at
least one input carries a signature committing nVersion and nLockTime.
Every BIP-341 signature commits both fields, so P-1R3 also admits sponsors
signing with NONE, SINGLE or ANYONECANPAY. Those do not fix the input set,
the output set or other inputs' nSequence, so a third party can still change
the txid and orphan a pre-signed one-time-key child.

Three relay rules are compared on identical parents:
  P-1    (R2/R3 as written): at least one non-OTS input
  P-1R3  (Turn 970):         at least one BIP-341 signature
  P-1TX  (this audit):       at least one BIP-341 signature with hash type
                             0x00 or 0x01, and every scriptSig empty

Signatures are an HMAC stand-in. The audit tests which transaction fields
each signature commits to and which txid changes a third party can make with
no secret except its own key. It does not test PQ unforgeability.
"""
import hashlib
import hmac
import json
import random
import struct
import sys

SEED = 4135
TRIALS = 2000
DUST_P2TR = 330
P2A_VALUE = 240
P2A_SPK = bytes([0x51, 0x02, 0x4e, 0x73])
OTS_TYPES = (0x40, 0x41)
BIP341_TYPES = (0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83)
TXID_FIXING = (0x00, 0x01)
FEE_ADDING = {'add_fee_input', 'add_input_output_pair'}
FAILS = []


def require(cond, msg):
    if not cond and msg not in FAILS:
        FAILS.append(msg)


def sha256d(b):
    return hashlib.sha256(hashlib.sha256(b).digest()).digest()


def p2tr(rng):
    return b'\x51\x20' + rng.randbytes(32)


def rand_prev(rng):
    return (rng.randbytes(32), rng.randrange(4))


def ser_prev(p):
    return p[0] + struct.pack('<I', p[1])


def ser_out(o):
    return struct.pack('<q', o[0]) + bytes([len(o[1])]) + o[1]


def in_fields(i):
    return (ser_prev(i['prev']) + struct.pack('<q', i['amount']) + bytes([len(i['spk'])])
            + i['spk'] + struct.pack('<I', i['seq']))


def txid(tx):
    b = struct.pack('<i', tx['version']) + bytes([len(tx['vin'])])
    for i in tx['vin']:
        b += ser_prev(i['prev']) + bytes([len(i['script_sig'])]) + i['script_sig'] + struct.pack('<I', i['seq'])
    b += bytes([len(tx['vout'])]) + b''.join(ser_out(o) for o in tx['vout'])
    return sha256d(b + struct.pack('<I', tx['locktime']))


def clone(tx):
    return {'version': tx['version'], 'locktime': tx['locktime'],
            'vin': [dict(i) for i in tx['vin']], 'vout': list(tx['vout'])}


def fee(tx):
    return sum(i['amount'] for i in tx['vin']) - sum(o[0] for o in tx['vout'])


def sighash(tx, idx, ht):
    vin = tx['vin'][idx]
    if ht in OTS_TYPES:
        # R3: own outpoint, amount, spk, nSequence and paired output i; no nVersion/nLockTime.
        if idx >= len(tx['vout']):
            return None
        return b'SIT/OTS-R3' + bytes([ht]) + in_fields(vin) + ser_out(tx['vout'][idx])
    if ht not in BIP341_TYPES:
        return None
    acp, base = ht & 0x80, ht & 0x03
    m = b'TapSighash' + bytes([ht]) + struct.pack('<iI', tx['version'], tx['locktime'])
    if acp:
        m += in_fields(vin)
    else:
        m += b''.join(in_fields(x) for x in tx['vin']) + struct.pack('<I', idx)
    if base in (0, 1):
        m += b''.join(ser_out(o) for o in tx['vout'])
    elif base == 3:
        if idx >= len(tx['vout']):
            return None
        m += ser_out(tx['vout'][idx])
    return m


def sign_input(tx, idx):
    i = tx['vin'][idx]
    m = sighash(tx, idx, i['ht'])
    i['sig'] = None if m is None else hmac.new(i['key'], m, hashlib.sha256).digest()


def consensus_valid(tx):
    if sum(i['amount'] for i in tx['vin']) < sum(o[0] for o in tx['vout']):
        return False
    for idx, i in enumerate(tx['vin']):
        if i['script_sig']:
            return False
        if i['kind'] == 'p2a':
            if i['sig'] is not None:
                return False
            continue
        ht = i['ht']
        if ht == 0x41 and tx['version'] != 3:
            return False
        if ht == 0x40 and tx['version'] < 2:
            return False
        m = sighash(tx, idx, ht)
        if m is None or i['sig'] is None:
            return False
        if not hmac.compare_digest(i['sig'], hmac.new(i['key'], m, hashlib.sha256).digest()):
            return False
    return True


def standard(tx):
    if tx['version'] not in (1, 2, 3):
        return False
    nulldata = 0
    for value, spk in tx['vout']:
        if spk[:1] == b'\x6a':
            nulldata += 1
        elif value < DUST_P2TR:
            return False
    return nulldata <= 1


def bip341_types(tx):
    return [i['ht'] for i in tx['vin'] if i['kind'] in ('kp', 'att')]


def p1(tx):
    return any(i['kind'] != 'ots' for i in tx['vin'])


def p1r3(tx):
    return bool(bip341_types(tx))


def p1tx(tx):
    return (any(h in TXID_FIXING for h in bip341_types(tx))
            and all(not i['script_sig'] for i in tx['vin']))


POLICIES = {'P-1': p1, 'P-1R3': p1r3, 'P-1TX': p1tx}


def sponsor_input(rng, amount, ht):
    return {'kind': 'kp', 'prev': rand_prev(rng), 'amount': amount, 'spk': p2tr(rng),
            'seq': 0xfffffffd, 'ht': ht, 'key': rng.randbytes(32), 'script_sig': b'', 'sig': None}


def build(rng, sponsor_ht, with_p2a, version, ots_ht):
    amt = rng.randrange(100_000, 10_000_000)
    vin = [{'kind': 'ots', 'prev': rand_prev(rng), 'amount': amt, 'spk': p2tr(rng),
            'seq': rng.choice([0, 0xfffffffd, 0xffffffff]), 'ht': ots_ht,
            'key': rng.randbytes(32), 'script_sig': b'', 'sig': None}]
    vout = [(amt - rng.randrange(1_000, 5_000), p2tr(rng))]
    if sponsor_ht is not None:
        s_amt = rng.randrange(20_000, 1_000_000)
        vin.append(sponsor_input(rng, s_amt, sponsor_ht))
        vout.append((s_amt - rng.randrange(2_000, 10_000), p2tr(rng)))
    if with_p2a:
        vin.append({'kind': 'p2a', 'prev': rand_prev(rng), 'amount': P2A_VALUE, 'spk': P2A_SPK,
                    'seq': rng.choice([0xfffffffd, 0xfffffffe, 0xffffffff]), 'ht': None,
                    'key': None, 'script_sig': b'', 'sig': None})
    tx = {'version': version, 'locktime': rng.randrange(0, 900_000), 'vin': vin, 'vout': vout}
    for idx, i in enumerate(vin):
        if i['kind'] != 'p2a':
            sign_input(tx, idx)
    return tx


def attacker_input(rng, amount):
    return {'kind': 'att', 'prev': rand_prev(rng), 'amount': amount, 'spk': p2tr(rng),
            'seq': 0xfffffffd, 'ht': 0x00, 'key': rng.randbytes(32), 'script_sig': b'', 'sig': None}


def resign_attacker(tx):
    for idx, i in enumerate(tx['vin']):
        if i['kind'] == 'att':
            sign_input(tx, idx)


def mutations(tx, rng):
    """Third-party edits using only published signatures and the attacker's own key."""
    out = []
    t = clone(tx)
    t['locktime'] = (t['locktime'] + 1 + rng.randrange(1000)) % 500_000_000
    out.append(('locktime', t))
    t = clone(tx)
    t['version'] = 2 if tx['version'] == 3 else 3
    out.append(('version', t))
    for idx, i in enumerate(tx['vin']):
        if i['kind'] == 'p2a':
            t = clone(tx)
            t['vin'][idx]['seq'] = 0xfffffffe if i['seq'] != 0xfffffffe else 0xfffffffd
            out.append(('p2a_sequence', t))
    t = clone(tx)
    t['vout'].append((0, b'\x6a\x04' + rng.randbytes(4)))
    out.append(('append_op_return', t))
    if len(tx['vout']) > 1:
        t = clone(tx)
        t['vout'][1] = (t['vout'][1][0], p2tr(rng))
        out.append(('redirect_change', t))
    t = clone(tx)
    t['vin'].append(attacker_input(rng, 5_000))
    resign_attacker(t)
    out.append(('add_fee_input', t))
    t = clone(tx)
    t['vin'].append(attacker_input(rng, 60_000))
    t['vout'].append((55_000, p2tr(rng)))
    resign_attacker(t)
    out.append(('add_input_output_pair', t))
    return out


def evaluate(tx, rng):
    base_id = txid(tx)
    base_ok = consensus_valid(tx) and standard(tx)
    muts = [(n, t, consensus_valid(t) and standard(t) and txid(t) != base_id) for n, t in mutations(tx, rng)]
    res = {}
    for pname, pol in POLICIES.items():
        admitted = base_ok and pol(tx)
        hits = [n for n, t, ok in muts if admitted and ok and pol(t)]
        made = [n for n, t, ok in muts if base_ok and not admitted and ok and pol(t)]
        res[pname] = (admitted, hits, made)
    return base_ok, res


def keypath_input_wu(ht):
    nonwitness = 32 + 4 + 1 + 4
    sig = 64 if ht == 0x00 else 65
    return nonwitness * 4 + 1 + 1 + sig


def sponsor_resign_residual(rng):
    n = 0
    for _ in range(TRIALS):
        tx = build(rng, 0x00, True, 3, 0x41)
        t = clone(tx)
        t['locktime'] = (t['locktime'] + 1) % 500_000_000
        sign_input(t, 1)
        if consensus_valid(t) and standard(t) and p1tx(t) and txid(t) != txid(tx):
            n += 1
    return n


def responsor_fee_bump(rng):
    n = 0
    for _ in range(TRIALS):
        tx = build(rng, 0x00, False, 3, 0x41)
        t = clone(tx)
        new_amt = rng.randrange(50_000, 2_000_000)
        t['vin'][1] = sponsor_input(rng, new_amt, 0x00)
        owner_part = tx['vin'][0]['amount'] - tx['vout'][0][0]
        target = fee(tx) + 10_000
        t['vout'][1] = (new_amt - (target - owner_part), p2tr(rng))
        sign_input(t, 1)
        if (consensus_valid(t) and standard(t) and p1tx(t)
                and t['vin'][0]['sig'] == tx['vin'][0]['sig']
                and fee(t) == target and txid(t) != txid(tx)):
            n += 1
    return n


def z3_check(agg):
    try:
        import z3
    except ImportError:
        FAILS.append('z3 unavailable')
        return {}
    fields = ('version', 'locktime', 'input_set', 'sequences', 'output_set')
    commits = {
        '0x00': set(fields), '0x01': set(fields),
        '0x02': {'version', 'locktime', 'input_set', 'sequences'},
        '0x03': {'version', 'locktime', 'input_set', 'sequences'},
        '0x81': {'version', 'locktime', 'output_set'},
        '0x82': {'version', 'locktime'}, '0x83': {'version', 'locktime'},
        '0x40': set(), '0x41': {'version'}, 'p2a': set(),
    }
    present = {h: z3.Bool('has_' + h) for h in commits}
    bip341 = [f'{h:#04x}' for h in BIP341_TYPES]
    open_field = z3.Or([z3.And([z3.Not(present[h]) for h in commits if f in commits[h]]) for f in fields])
    policies = {
        'P-1': z3.Or([present[h] for h in commits if h not in ('0x40', '0x41')]),
        'P-1R3': z3.Or([present[h] for h in bip341]),
        'P-1TX': z3.Or(present['0x00'], present['0x01']),
    }
    out = {}
    for name, pol in policies.items():
        s = z3.Solver()
        s.add(z3.Or(present['0x40'], present['0x41']), pol, open_field)
        r = s.check()
        out[name + '_admits_open_txid_field'] = str(r)
        if r == z3.sat:
            m = s.model()
            out[name + '_example_types'] = sorted(h for h in commits if z3.is_true(m.eval(present[h], model_completion=True)))
    mismatches = []
    for h in BIP341_TYPES:
        key = f'{h:#04x}'
        s = z3.Solver()
        for k in commits:
            s.add(present[k] == (k in ('0x41', key)))
        s.add(open_field)
        z_open = s.check() == z3.sat
        sim_open = agg[f'ots+sponsor_{key}']['P-1R3']['malleable'] > 0
        if z_open != sim_open:
            mismatches.append(key)
    out['commit_table_vs_simulation_mismatches'] = mismatches
    return out


def main():
    rng = random.Random(SEED)
    scenarios = [('ots+p2a', None, True, 3, 0x41)]
    for with_p2a in (False, True):
        for h in BIP341_TYPES:
            scenarios.append((f'ots+sponsor_{h:#04x}' + ('+p2a' if with_p2a else ''), h, with_p2a, 3, 0x41))
    scenarios.append(('ots0x40_v2+sponsor_0x00', 0x00, False, 2, 0x40))
    scenarios.append(('ots0x40_v2+sponsor_0x00+p2a', 0x00, True, 2, 0x40))

    agg = {}
    for name, sponsor, with_p2a, ver, ots_ht in scenarios:
        row = {p: {'admitted': 0, 'malleable': 0, 'fee_adding_malleable': 0, 'change_redirect': 0,
                   'made_admissible_by_third_party': 0, 'kinds': {}} for p in POLICIES}
        for _ in range(TRIALS):
            tx = build(rng, sponsor, with_p2a, ver, ots_ht)
            base_ok, res = evaluate(tx, rng)
            require(base_ok, f'{name}: original parent invalid')
            for p, (adm, hits, made) in res.items():
                r = row[p]
                r['admitted'] += int(adm)
                if hits:
                    r['malleable'] += 1
                if FEE_ADDING & set(hits):
                    r['fee_adding_malleable'] += 1
                if 'redirect_change' in hits:
                    r['change_redirect'] += 1
                if made:
                    r['made_admissible_by_third_party'] += 1
                for k in hits:
                    r['kinds'][k] = r['kinds'].get(k, 0) + 1
        agg[name] = row

    require(agg['ots+p2a']['P-1']['malleable'] == TRIALS, 'P-1 OTS+P2A gap not reproduced')
    require(agg['ots+p2a']['P-1R3']['admitted'] == 0, 'P-1R3 admitted OTS+P2A')
    require(agg['ots+p2a']['P-1TX']['admitted'] == 0, 'P-1TX admitted OTS+P2A')
    p1r3_open = []
    for h in BIP341_TYPES:
        key = f'{h:#04x}'
        for suf in ('', '+p2a'):
            r = agg[f'ots+sponsor_{key}{suf}']
            require(r['P-1R3']['admitted'] == TRIALS, f'P-1R3 did not admit sponsor {key}{suf}')
            if h in TXID_FIXING:
                require(r['P-1R3']['malleable'] == 0, f'sponsor {key}{suf} malleable under P-1R3')
                require(r['P-1TX']['admitted'] == TRIALS, f'P-1TX did not admit sponsor {key}{suf}')
            else:
                require(r['P-1R3']['malleable'] == TRIALS, f'sponsor {key}{suf} not malleable under P-1R3')
                require(r['P-1TX']['admitted'] == 0, f'P-1TX admitted sponsor {key}{suf}')
        if agg[f'ots+sponsor_{key}']['P-1R3']['malleable'] == TRIALS:
            p1r3_open.append(key)
    p1tx_admitted = sum(r['P-1TX']['admitted'] for r in agg.values())
    p1tx_malleable = sum(r['P-1TX']['malleable'] for r in agg.values())
    p1tx_made = sum(r['P-1TX']['made_admissible_by_third_party'] for r in agg.values())
    require(p1tx_malleable == 0, 'P-1TX admitted parent was malleated')
    require(p1tx_admitted == 6 * TRIALS, 'P-1TX admitted count != 6 scenarios x TRIALS')
    require(p1tx_made > 0, 'expected third-party ALL input to make non-admitted originals admissible')

    residual = sponsor_resign_residual(rng)
    rebump = responsor_fee_bump(rng)
    require(residual == TRIALS, 'sponsor re-sign residual not reproduced')
    require(rebump == TRIALS, 'owner OTS signature did not survive re-sponsor')

    wu = {f'{h:#04x}': keypath_input_wu(h) for h in BIP341_TYPES}
    require(wu['0x00'] == 230, 'key-path 0x00 sponsor input != 230 WU')
    cheapest_p1r3 = min(wu.values())
    cheapest_p1tx = min(wu[f'{h:#04x}'] for h in TXID_FIXING)
    require(cheapest_p1tx == cheapest_p1r3, 'P-1TX costs more than P-1R3')

    z = z3_check(agg)
    require(z.get('P-1_admits_open_txid_field') == 'sat', 'Z3: P-1 should admit an open field')
    require(z.get('P-1R3_admits_open_txid_field') == 'sat', 'Z3: P-1R3 should admit an open field')
    require(z.get('P-1TX_admits_open_txid_field') == 'unsat', 'Z3: P-1TX should fix every txid field')
    require(z.get('commit_table_vs_simulation_mismatches') == [], 'Z3 commit table disagrees with simulation')

    report = {
        'audit': 'SIT-BIP-0413 R3 relay policy: Turn 970 P-1R3 vs P-1TX',
        'seed': SEED,
        'trials': TRIALS,
        'headline': {
            'p1_ots_p2a_malleable': agg['ots+p2a']['P-1']['malleable'],
            'p1r3_sponsor_types_with_open_txid': p1r3_open,
            'p1r3_sponsor_types_total': len(BIP341_TYPES),
            'p1tx_admitted_parents': p1tx_admitted,
            'p1tx_admitted_parents_malleated': p1tx_malleable,
            'p1tx_nonadmitted_originals_made_admissible_by_attacker_all_input': p1tx_made,
            'sponsor_keyholder_resign_malleable': residual,
            'responsor_fee_bump_owner_sig_survives': rebump,
            'sponsor_input_wu_cheapest_p1r3': cheapest_p1r3,
            'sponsor_input_wu_cheapest_p1tx': cheapest_p1tx,
        },
        'sponsor_input_wu': wu,
        'scenarios': agg,
        'z3': z,
        'findings': {
            'OTS-P1R3-GAP': 'Turn 970 P-1R3 admits sponsors signing 0x02/0x03/0x81/0x82/0x83; a third party appends OP_RETURN, adds a fee input or changes the P2A nSequence and re-txids the parent',
            'fix_P-1TX': 'relay an OTS (0x40/0x41) transaction only if at least one input carries a BIP-341 signature with hash type 0x00 or 0x01 and every input has an empty scriptSig',
            'W-OTS-CHAIN-2': 'judge P-1TX on the original parent; pre-sign a one-time-key child only if the 0x00/0x01 signer is controlled by the owner, because that keyholder can always re-sign',
        },
        'scope': 'HMAC stand-in for one-time and Schnorr signatures; tests digest field coverage, txid malleability and relay policy, not PQ unforgeability or BIP-125 fee rules',
        'failures': FAILS,
        'status': 'PASS' if not FAILS else 'FAIL',
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    return 0 if not FAILS else 1


if __name__ == '__main__':
    sys.exit(main())
