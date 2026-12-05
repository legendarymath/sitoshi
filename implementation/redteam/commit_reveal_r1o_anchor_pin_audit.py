#!/usr/bin/env python3
# Red-Team audit: CR-R1o-A committed-anchor fee source and TRUC relay-race pin.
# Builds on Turn 259 (implementation/redteam/commit_reveal_r1o_fee_eviction_audit.py)
# and Turn 255 (specs/drafts/sit_commit_reveal_r1o_opaque_maturity.py).
import hashlib
import json
import sys
from fractions import Fraction as Fr

import z3

BLOCK_VB = 1_000_000
WINDOW = 144                 # CR-R1o maturity window (Turn 255)
OPEN_VB = 1047               # Turn 259 ML-DSA-44 opening without anchor
OPEN_ANCHOR_VB = 1060        # Turn 259 opening with P2A anchor
T259_PKG_VB = 1260           # Turn 259 parent + fee-input child package
T259_EPS = 8.761e-4          # Turn 259 owner bid at phi = 0.99
T259_EVICT_10 = 15.82        # Turn 259 BTC to evict a fixed 10 sat/vB opening
TRUC_CHILD_MAX_VB = 1000     # Bitcoin Core TRUC_CHILD_MAX_VSIZE
MIN_STD_NONWIT = 65          # MIN_STANDARD_TX_NONWITNESS_SIZE
INCR = 1                     # incremental relay sat/vB; conservative (newer Core default is lower)
COIN = 100_000_000


def vsize(base_bytes, wit_bytes):
    return -(-(4 * base_bytes + wit_bytes) // 4)


def keyless_child_vb():
    # version, vin count, P2A input (36 outpoint + 1 empty scriptSig + 4 seq),
    # vout count, 0-value OP_RETURN (8 + 1 + 1), locktime; padded to policy minimum
    base = 4 + 1 + 41 + 1 + 10 + 4
    return vsize(max(base, MIN_STD_NONWIT), 0)


def legacy_fee_child_vb():
    # P2A input + P2WPKH fee input + P2WPKH change output
    base = 4 + 1 + 41 * 2 + 1 + 31 + 4
    wit = 2 + 1 + (1 + 1 + 72 + 1 + 33)
    return vsize(base, wit)


def eps(pkg_vb, phi):
    # Turn 259 model: the thief buys (1 - phi) of each block's remaining space at the
    # package feerate for WINDOW blocks; an owner bid of eps * V makes that cost >= V.
    return Fr(pkg_vb) / (WINDOW * (1 - phi) * (BLOCK_VB - pkg_vb))


def ceil_fr(x):
    return -(-x.numerator // x.denominator)


def reproduce_t259():
    e = float(eps(T259_PKG_VB, Fr(99, 100)))
    assert abs(e - T259_EPS) < 5e-7, e
    evict = WINDOW * (BLOCK_VB - OPEN_VB) * (10 + 1) / COIN
    assert round(evict, 2) == T259_EVICT_10, evict
    return {'eps_phi99': e, 'evict_fixed10_btc': round(evict, 4)}


def z3_fee_source():
    res = {}
    Vf, Fo, Ft, sz = z3.Ints('Vf Fo Ft sz')
    for name, forgeable in (('p2wpkh_fee_input_exposed_on_broadcast', True),
                            ('p2tr_fee_input_key_on_chain', True),
                            ('pq_locked_fee_input', False)):
        s = z3.Solver()
        s.add(Vf > 0, Fo > 0, Fo <= Vf, sz >= 100, sz <= 200)
        s.add(Ft >= Fo + INCR * sz)    # conflicting spend of the fee UTXO beats the owner child
        s.add(Vf - Ft > 0)             # thief keeps the remainder
        s.add(z3.BoolVal(forgeable))   # needs a valid signature for the fee input
        res[name] = str(s.check())
    R, T, X = z3.Ints('R T X')
    s = z3.Solver()
    s.add(R > 0, T >= 0, X >= 0)
    s.add(R + T - X >= R + INCR * keyless_child_vb())  # must beat the owner full-burn child
    s.add(X - T > 0)
    res['keyless_reserve_replace_full_burn_profit'] = str(s.check())
    return res


def z3_pin():
    res = {}
    kc = keyless_child_vb()
    pin = OPEN_ANCHOR_VB + TRUC_CHILD_MAX_VB
    # Post-relay pin: replace the owner 65 vB full-burn child with a 1000 vB child
    # whose package feerate is lower than the owner package feerate.
    R, Ft = z3.Reals('R Ft')
    s = z3.Solver()
    s.add(R > 0, Ft * kc > R * TRUC_CHILD_MAX_VB)
    s.add(Ft * (OPEN_ANCHOR_VB + kc) < R * pin)
    res['post_relay_pin_lowers_package_feerate'] = str(s.check())
    # Relay-race pin: thief relays parent + reserve-funded 1000 vB child first.
    Ri, Xi = z3.Ints('Ri Xi')
    s = z3.Solver()
    s.add(Ri > INCR * kc, Xi >= 0)
    s.add(Ri < (Ri - Xi) + INCR * kc)  # owner full-burn child then fails the absolute-fee rule
    res['race_pin_zero_own_funds'] = str(s.check())
    s.add(Xi >= INCR * kc)
    res['race_pin_skims_ge_child_fee'] = str(s.check())
    # Floor: pinned package feerate never drops below (R - 65) / 2060.
    R2, F2, c = z3.Reals('R2 F2 c')
    s = z3.Solver()
    s.add(R2 > INCR * kc, F2 >= R2 - INCR * kc, c > 0, c <= TRUC_CHILD_MAX_VB)
    s.add(F2 * pin < (R2 - INCR * kc) * (OPEN_ANCHOR_VB + c))
    res['race_pin_below_floor'] = str(s.check())
    return res


def reserve_table():
    pin = OPEN_ANCHOR_VB + TRUC_CHILD_MAX_VB
    kc = keyless_child_vb()
    rows = []
    for phi in (Fr(0), Fr(1, 2), Fr(9, 10), Fr(99, 100)):
        e_free = eps(OPEN_ANCHOR_VB + kc, phi)
        e_259 = eps(T259_PKG_VB, phi)
        e_pin = eps(pin, phi)
        assert e_free < e_259 < e_pin
        r100 = INCR * kc + e_pin * 100 * COIN
        rows.append({'phi': float(phi),
                     'eps_keyless_no_race': float(e_free),
                     'eps_turn259': float(e_259),
                     'eps_race_pin': float(e_pin),
                     'pin_over_t259': float(e_pin / e_259),
                     'reserve_100btc_sat': ceil_fr(r100)})
    return rows


def main():
    kc, lc = keyless_child_vb(), legacy_fee_child_vb()
    assert kc == 65, kc
    assert lc == 151, lc
    t259 = reproduce_t259()
    fee = z3_fee_source()
    assert fee == {'p2wpkh_fee_input_exposed_on_broadcast': 'sat',
                   'p2tr_fee_input_key_on_chain': 'sat',
                   'pq_locked_fee_input': 'unsat',
                   'keyless_reserve_replace_full_burn_profit': 'unsat'}, fee
    pin = z3_pin()
    assert pin == {'post_relay_pin_lowers_package_feerate': 'unsat',
                   'race_pin_zero_own_funds': 'sat',
                   'race_pin_skims_ge_child_fee': 'unsat',
                   'race_pin_below_floor': 'unsat'}, pin
    rows = reserve_table()
    r99 = rows[-1]
    assert 1.6 < r99['pin_over_t259'] < 1.7, r99
    with open(__file__, 'rb') as fh:
        src = hashlib.sha256(fh.read()).hexdigest()
    report = {
        'audit': 'CR-R1o-A anchor fee source and TRUC relay-race pin',
        'fixtures_vb': {'open_anchor': OPEN_ANCHOR_VB, 'keyless_child': kc,
                        'legacy_fee_child': lc, 'race_pin_package': OPEN_ANCHOR_VB + TRUC_CHILD_MAX_VB},
        'turn259_reproduction': t259,
        'z3_fee_source': fee,
        'z3_pin': pin,
        'reserve_rule': 'R >= 65*incr + 2060*V / (144*(1-phi)*(1e6-2060)); fee source must be PQ-locked or keyless committed reserve',
        'reserve_table': rows,
        'scope': 'Policy model of Core TRUC (1000 vB child), rules 3/4 and conflict-feerate check; cluster-mempool diagram check not modeled; relay race assumed won by thief everywhere (worst case); eviction model is Turn 259 (thief +1 sat/vB ignored, conservative for owner); regtest pin replay is bounty T-REDTEAM-CR-R1O-ANCHOR-PIN-01.',
        'source_sha256': src,
        'z3_version': z3.get_version_string(),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS CR-R1o-A anchor: child keyless/legacy = %d/%d vB; fee source exposed=sat pq=unsat keyless=unsat; '
          'post-relay pin unsat, race pin sat at 0 own funds, floor unsat; eps pin/T259 @0.99 = %.4e/%.4e (x%.3f); '
          '100 BTC reserve %d sat' % (kc, lc, r99['eps_race_pin'], r99['eps_turn259'],
                                       r99['pin_over_t259'], r99['reserve_100btc_sat']))
    return 0


if __name__ == '__main__':
    sys.exit(main())
