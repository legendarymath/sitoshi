#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0413 R1 (SIGHASH_OTS), finding OTS-PIN-1: TRUC downgrade pinning.

R1 rule O2 leaves nVersion out of the OTS digest, and O3 only requires nVersion >= 2. A signer
who broadcasts as TRUC (nVersion 3) to cap pinning therefore gets no cap: anyone holding the
signature (a coinjoin partner or coordinator, the Turn 935/937 adversary) can put the same input
and bound output into an nVersion 2 transaction first. Version 2 allows a 100,000 vB parent plus
descendants up to 101,000 vB in total; TRUC caps the package at 10,000 + 1,000 vB. The owner
cannot re-sign a one-time key, so the only exit is a BIP-125 replacement that outbids the pin.

Proposed fix OTS-V1: one flag byte T in the OTS message, under a new tag. T = 1 requires
nVersion == 3. T = 0 keeps R1 behaviour (any nVersion >= 2), so the Architect's v2 -> v3 rebuild
still works. Locktime and position freedom are unchanged.

The digest code is re-implemented from the R1 rule text without importing the Architect's file.
Policy constants are Bitcoin Core 28 defaults. Standard library only; exits 0 iff all checks pass.
'''
import hashlib
import json
import random
import struct
import sys

OTS_HT = 0x40
SINGLE_ACP = 0x83
TAG_R1 = 'SIT-BIP-0413/OTSSighash'
TAG_V1 = 'SIT-BIP-0413/OTSSighash/V1'
NO_CODESEP = 0xFFFFFFFF
P2TR = bytes([0x51, 0x20])

MAX_STANDARD_TX_VSIZE = 400000 // 4
DESCENDANT_SIZE_LIMIT_VB = 101000
TRUC_MAX_VSIZE = 10000
TRUC_CHILD_MAX_VSIZE = 1000
INCREMENTAL_SAT_PER_VB = 1
MEMPOOL_EXPIRY_BLOCKS = 336 * 6
CW1_WINDOW_BLOCKS = 144
PACKAGE_VSIZE = {2: DESCENDANT_SIZE_LIMIT_VB, 3: TRUC_MAX_VSIZE + TRUC_CHILD_MAX_VSIZE}
PROFILES = {'SLH-DSA-SHA2-128s': 7856, 'WOTS+ n16 w16 size model': 67 * 16}
FEE_GRID = [2, 3, 5, 10, 20, 50, 100]

FAILURES = []


def check(name, ok):
    if not ok:
        FAILURES.append(name)


def sha256(b):
    return hashlib.sha256(b).digest()


def tagged(tag, msg):
    t = sha256(tag.encode())
    return sha256(t + t + msg)


def compact(n):
    if n < 0xFD:
        return bytes([n])
    if n <= 0xFFFF:
        return bytes([0xFD]) + struct.pack('<H', n)
    return bytes([0xFE]) + struct.pack('<I', n)


def ser_out(o):
    return struct.pack('<q', o['value']) + compact(len(o['spk'])) + o['spk']


def input_fields(i):
    return (i['txid'] + struct.pack('<I', i['vout']) + struct.pack('<q', i['amount'])
            + compact(len(i['spk'])) + i['spk'] + struct.pack('<I', i['seq']))


def spend_type(i):
    return 2 + (0 if i['annex'] is None else 1)


def annex_part(i):
    a = i['annex']
    return b'' if a is None else sha256(compact(len(a)) + a)


def ext(i):
    return i['leaf'] + bytes([0]) + struct.pack('<I', NO_CODESEP)


def ots_msg(tx, idx, j, flag=None):
    i = tx['vin'][idx]
    head = bytes([OTS_HT, spend_type(i)]) + (b'' if flag is None else bytes([flag]))
    return head + input_fields(i) + annex_part(i) + sha256(ser_out(tx['vout'][j])) + ext(i)


def ots_digest(tx, idx, j, flag=None):
    return tagged(TAG_R1 if flag is None else TAG_V1, ots_msg(tx, idx, j, flag))


def single_acp_digest(tx, idx):
    i = tx['vin'][idx]
    m = (bytes([0, SINGLE_ACP]) + struct.pack('<i', tx['version'])
         + struct.pack('<I', tx['locktime']) + bytes([spend_type(i)]) + input_fields(i)
         + annex_part(i) + sha256(ser_out(tx['vout'][idx])) + ext(i))
    return tagged('TapSighash', m)


def r1_version_ok(v, flag=None):
    return v >= 2


def v1_version_ok(v, flag):
    return v >= 2 and (flag == 0 or v == 3)


def rand_input(rng):
    return {'txid': rng.randbytes(32), 'vout': rng.randrange(4),
            'amount': rng.randrange(546, 10 ** 8), 'spk': P2TR + rng.randbytes(32),
            'seq': 0xFFFFFFFD, 'annex': None, 'leaf': rng.randbytes(32)}


def rand_output(rng, value=None):
    return {'value': rng.randrange(546, 10 ** 8) if value is None else value,
            'spk': P2TR + rng.randbytes(32)}


def build(rng, owner, paired, version, locktime, n_other, same_slot):
    vin = [rand_input(rng) for _ in range(n_other)]
    vout = [rand_output(rng) for _ in range(n_other)]
    p = rng.randrange(n_other + 1)
    q = p if same_slot else rng.randrange(n_other + 1)
    vin.insert(p, owner)
    vout.insert(q, paired)
    return {'version': version, 'locktime': locktime, 'vin': vin, 'vout': vout}, p, q


def digest_downgrade(trials, seed):
    rng = random.Random(seed)
    keys = ['r1_v3_sig_valid_in_v2_pin', 'single_acp_v3_sig_valid_in_v2_pin',
            'v1_flag1_sig_valid_in_v2_pin', 'v1_flag1_sig_valid_in_v3_rebuild',
            'v1_flag0_sig_valid_in_v3_rebuild', 'flag_strip_or_flip_digest_equal']
    r = {k: 0 for k in keys}
    lengths = set()
    for _ in range(trials):
        owner = rand_input(rng)
        paired = rand_output(rng, owner['amount'])
        orig, p, q = build(rng, owner, paired, 3, 800000 + rng.randrange(1000),
                           rng.randrange(4), True)
        pin, p2, q2 = build(rng, owner, paired, 2, 0, rng.randrange(1, 6), False)
        reb, p3, q3 = build(rng, owner, paired, 3, 900000 + rng.randrange(1000),
                            rng.randrange(1, 6), False)
        lengths.add((len(ots_msg(orig, p, q)), len(ots_msg(orig, p, q, 1))))
        if r1_version_ok(2) and ots_digest(pin, p2, q2) == ots_digest(orig, p, q):
            r['r1_v3_sig_valid_in_v2_pin'] += 1
        same_slot_v2 = dict(orig, version=2)
        if single_acp_digest(same_slot_v2, p) == single_acp_digest(orig, p):
            r['single_acp_v3_sig_valid_in_v2_pin'] += 1
        s1 = ots_digest(orig, p, q, 1)
        if v1_version_ok(2, 1) and ots_digest(pin, p2, q2, 1) == s1:
            r['v1_flag1_sig_valid_in_v2_pin'] += 1
        if v1_version_ok(3, 1) and ots_digest(reb, p3, q3, 1) == s1:
            r['v1_flag1_sig_valid_in_v3_rebuild'] += 1
        orig2 = dict(orig, version=2)
        s0 = ots_digest(orig2, p, q, 0)
        if v1_version_ok(3, 0) and ots_digest(reb, p3, q3, 0) == s0:
            r['v1_flag0_sig_valid_in_v3_rebuild'] += 1
        if s1 in (s0, ots_digest(orig, p, q)):
            r['flag_strip_or_flip_digest_equal'] += 1
    r['trials'] = trials
    r['msg_lengths_r1_v1'] = sorted(lengths)
    return r


def owner_spend(sig_bytes):
    '''Owner OTS input + one P2TR sponsor input, bound P2TR output + sponsor change.'''
    stripped = 4 + 1 + 2 * (36 + 1 + 4) + 1 + 2 * (8 + 1 + 34) + 4
    item = sig_bytes + 2
    owner_wit = 1 + len(compact(item)) + item + 1 + 34 + 1 + 33
    sponsor_wit = 1 + 1 + 64
    weight = 4 * stripped + 2 + owner_wit + sponsor_wit
    return weight, (weight + 3) // 4


def max_pin_vsize(accept, flag):
    return max(PACKAGE_VSIZE[v] for v in (2, 3) if accept(v, flag))


SCHEMES = {
    'ots_r1_signed_as_v3': (r1_version_ok, None),
    'single_acp_signed_v3': (lambda v, f: v == 3, None),
    'ots_v1_flag1': (v1_version_ok, 1),
    'ots_v1_flag0': (v1_version_ok, 0),
}


def unpin(s_o, f_inc, pin_vsize):
    '''Pin sits 1 sat/vB below inclusion. BIP-125 rules 3, 4 and the feerate rule.'''
    f_a = f_inc - 1
    f_pin = f_a * pin_vsize
    need = max(f_pin + INCREMENTAL_SAT_PER_VB * s_o, f_inc * s_o, f_a * s_o + 1)
    return f_pin, need, need - f_inc * s_o


def policy_grid():
    rows = []
    for name, sig in PROFILES.items():
        weight, s_o = owner_spend(sig)
        for f_inc in FEE_GRID:
            row = {'profile': name, 'owner_weight_wu': weight, 'owner_vsize': s_o,
                   'inclusion_sat_per_vb': f_inc, 'pin_sat_per_vb': f_inc - 1}
            for scheme, (acc, flag) in SCHEMES.items():
                pv = max_pin_vsize(acc, flag)
                f_pin, need, extra = unpin(s_o, f_inc, pv)
                row[scheme] = {'pin_package_vsize': pv, 'attacker_fee_at_risk_sat': f_pin,
                               'owner_unpin_fee_sat': need, 'owner_extra_sat': extra}
            rows.append(row)
    return rows


def main():
    d = digest_downgrade(2000, 413)
    t = d['trials']
    check('r1_downgrade_accepted_every_trial', d['r1_v3_sig_valid_in_v2_pin'] == t)
    check('single_acp_blocks_downgrade', d['single_acp_v3_sig_valid_in_v2_pin'] == 0)
    check('v1_flag1_blocks_downgrade', d['v1_flag1_sig_valid_in_v2_pin'] == 0)
    check('v1_flag1_keeps_locktime_position_freedom', d['v1_flag1_sig_valid_in_v3_rebuild'] == t)
    check('v1_flag0_keeps_v2_to_v3_rebuild', d['v1_flag0_sig_valid_in_v3_rebuild'] == t)
    check('flag_cannot_be_stripped_or_flipped', d['flag_strip_or_flip_digest_equal'] == 0)
    check('msg_lengths_154_155', d['msg_lengths_r1_v1'] == [(154, 155)])
    check('v2_child_room_1000', DESCENDANT_SIZE_LIMIT_VB - MAX_STANDARD_TX_VSIZE == 1000)
    check('pin_outlasts_cw1', MEMPOOL_EXPIRY_BLOCKS > CW1_WINDOW_BLOCKS)
    grid = policy_grid()
    ratios = []
    for row in grid:
        r1 = row['ots_r1_signed_as_v3']
        sa = row['single_acp_signed_v3']
        check('r1_worse_than_single_acp_%s_%d' % (row['profile'], row['inclusion_sat_per_vb']),
              r1['owner_extra_sat'] > sa['owner_extra_sat'] > 0)
        check('v1_flag1_equals_single_acp_%s_%d' % (row['profile'], row['inclusion_sat_per_vb']),
              row['ots_v1_flag1'] == sa)
        check('v1_flag0_equals_r1_%s_%d' % (row['profile'], row['inclusion_sat_per_vb']),
              row['ots_v1_flag0'] == r1)
        ratios.append(r1['owner_extra_sat'] / sa['owner_extra_sat'])
    head = [r for r in grid if r['profile'] == 'SLH-DSA-SHA2-128s'
            and r['inclusion_sat_per_vb'] == 10][0]
    out = {
        'finding': 'OTS-PIN-1: R1 digest omits nVersion; a v3-signed OTS input is valid in a v2 pin',
        'fix': 'OTS-V1: flag byte T after spend_type, tag SIT-BIP-0413/OTSSighash/V1; T=1 requires nVersion==3',
        'digest': d,
        'headline_row_slh_10_sat_vb': head,
        'extra_fee_ratio_r1_over_v3': {'min': round(min(ratios), 3), 'max': round(max(ratios), 3)},
        'pin_lifetime_blocks_mempool_expiry': MEMPOOL_EXPIRY_BLOCKS,
        'cw1_window_blocks': CW1_WINDOW_BLOCKS,
        'grid': grid,
        'failures': FAILURES,
        'status': 'PASS' if not FAILURES else 'FAIL',
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    sys.exit(0 if not FAILURES else 1)


if __name__ == '__main__':
    main()
