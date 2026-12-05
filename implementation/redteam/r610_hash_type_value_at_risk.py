#!/usr/bin/env python3
'''Red-Team (Agent 04): value released by each R6.10 hash type.

Turn 293 labels 0x81, 0x82 and 0x83 alike as 'reviewed transaction fee only'.
This file builds an independent R6.10 SigMsg (BIP-341 with ext_flag=2 plus the
70-byte PQ extension). For every (hash_type, annex) cell it constructs
digest-preserving rewrites of a reviewed 2-input transaction and measures how
much signer-reviewed value can be redirected. Z3 checks that each rewrite is
the worst case of an abstract value-flow model. Every check is a hard assertion.
'''
import hashlib
import json
import struct
from dataclasses import dataclass

import z3


def sha(b):
    return hashlib.sha256(b).digest()


def tagged(tag, msg):
    t = sha(tag.encode())
    return sha(t + t + msg)


def vbytes(b):
    assert len(b) < 0xfd
    return bytes([len(b)]) + b


@dataclass(frozen=True)
class TxIn:
    txid: bytes
    vout: int
    amount: int
    spk: bytes
    sequence: int = 0xfffffffd

    def outpoint(self):
        return self.txid + struct.pack('<I', self.vout)


@dataclass(frozen=True)
class TxOut:
    value: int
    spk: bytes

    def ser(self):
        return struct.pack('<q', self.value) + vbytes(self.spk)


@dataclass(frozen=True)
class Tx:
    version: int
    locktime: int
    vin: tuple
    vout: tuple


VALID = (0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83)


def out_type(ht):
    return (ht & 3) or 1


def sigmsg(tx, idx, ht, annex, ctx):
    if ht not in VALID:
        raise ValueError('bad_hash_type')
    acp = bool(ht & 0x80)
    ot = out_type(ht)
    if ot == 3 and idx >= len(tx.vout):
        raise ValueError('single_no_output')
    m = bytes([ht]) + struct.pack('<i', tx.version) + struct.pack('<I', tx.locktime)
    if not acp:
        m += sha(b''.join(i.outpoint() for i in tx.vin))
        m += sha(b''.join(struct.pack('<q', i.amount) for i in tx.vin))
        m += sha(b''.join(vbytes(i.spk) for i in tx.vin))
        m += sha(b''.join(struct.pack('<I', i.sequence) for i in tx.vin))
    if ot == 1:
        m += sha(b''.join(o.ser() for o in tx.vout))
    m += bytes([2 * 2 + (1 if annex is not None else 0)])
    if acp:
        i = tx.vin[idx]
        m += i.outpoint() + struct.pack('<q', i.amount) + vbytes(i.spk) + struct.pack('<I', i.sequence)
    else:
        m += struct.pack('<I', idx)
    if annex is not None:
        m += sha(vbytes(annex))
    if ot == 3:
        m += sha(tx.vout[idx].ser())
    m += ctx['tapleaf'] + b'\x00' + struct.pack('<I', ctx['codesep'])
    m += bytes([ctx['alg_id']]) + ctx['pk_commit']
    return m


def digest(tx, idx, ht, annex, ctx):
    return tagged('TapSighash', b'\x00' + sigmsg(tx, idx, ht, annex, ctx))


# Turn 292 lengths, including the 0x00 epoch byte.
EXPECTED_LEN = {}
for _h, _l in ((0x00, 245), (0x01, 245), (0x02, 213), (0x03, 245), (0x81, 196), (0x82, 164), (0x83, 196)):
    EXPECTED_LEN[f'0x{_h:02x}/annex=0'] = _l
    EXPECTED_LEN[f'0x{_h:02x}/annex=1'] = _l + 32


def p2tr(tag):
    return b'\x51\x20' + sha(tag.encode())


S, C, M, A, T = (p2tr(x) for x in ('signer', 'cosigner', 'merchant', 'attacker', 'third'))
s_in = TxIn(sha(b'prev-s'), 0, 1_000_000, S)
c_in = TxIn(sha(b'prev-c'), 1, 500_000, C)
t_big = TxIn(sha(b'prev-t1'), 0, 600_000, T)
t_exact = TxIn(sha(b'prev-t2'), 0, 460_000, T)
BASE = Tx(2, 0, (s_in, c_in), (TxOut(700_000, M), TxOut(280_000, S), TxOut(480_000, C)))
BENEF = (M, S)
RELAY_FEE = 200
CTX = {'tapleaf': sha(b'leaf'), 'codesep': 0xffffffff, 'alg_id': 0x01, 'pk_commit': sha(b'pk')}
ANNEXES = (None, b'\x50\x01\x02')

T293 = {
    '0x00': 'signature binds exact fee',
    '0x01': 'signature binds exact fee',
    '0x02': 'upper bound: all inputs',
    '0x03': 'upper bound: all inputs less matched output',
    '0x81': 'reviewed transaction fee only',
    '0x82': 'reviewed transaction fee only',
    '0x83': 'reviewed transaction fee only',
}

WALLET_RULE = {
    '0x00': 'show exact fee',
    '0x01': 'show exact fee',
    '0x02': 'warn: co-signers may send every input anywhere',
    '0x03': 'warn: co-signers may send input value above the matched output anywhere',
    '0x81': 'show own outflow; transaction fee is set by other inputs',
    '0x82': 'refuse by default: anyone who sees the signature can take this whole input',
    '0x83': 'refuse unless input amount minus matched output is within the approved fee',
}


def fee(tx):
    return sum(i.amount for i in tx.vin) - sum(o.value for o in tx.vout)


def benef(tx):
    return sum(o.value for o in tx.vout if o.spk in BENEF)


def to_attacker(tx):
    return sum(o.value for o in tx.vout if o.spk == A)


def rewrites(ht):
    acp = bool(ht & 0x80)
    ot = out_type(ht)
    if ot == 1 and not acp:
        return []
    if ot == 1:
        return [('third_party_overpays', Tx(2, 0, (s_in, t_big), BASE.vout), 'any observer'),
                ('third_party_zero_fee', Tx(2, 0, (s_in, t_exact), BASE.vout), 'any observer')]
    ins = BASE.vin if not acp else (s_in,)
    who = 'co-signer' if not acp else 'any observer'
    total = sum(i.amount for i in ins)
    if ot == 2:
        outs = (TxOut(total - RELAY_FEE, A),)
    else:
        outs = (BASE.vout[0], TxOut(total - BASE.vout[0].value - RELAY_FEE, A))
    return [('redirect', Tx(2, 0, ins, outs), who)]


def controls(ht):
    acp = bool(ht & 0x80)
    ot = out_type(ht)
    o = list(BASE.vout)
    fee_shift = Tx(2, 0, BASE.vin, (o[0], o[1], TxOut(o[2].value - 1, C)))
    own_amt = Tx(2, 0, (TxIn(s_in.txid, s_in.vout, s_in.amount + 1, S), c_in), BASE.vout)
    matched = Tx(2, 0, BASE.vin, (TxOut(o[0].value - 1, M), o[1], o[2]))
    other_amt = Tx(2, 0, (s_in, TxIn(c_in.txid, c_in.vout, c_in.amount + 1, C)), BASE.vout)
    own_seq = Tx(2, 0, (TxIn(s_in.txid, s_in.vout, s_in.amount, S, 0xfffffffe), c_in), BASE.vout)
    return [('fee_shift_unmatched_output', fee_shift, ot == 1),
            ('own_amount', own_amt, True),
            ('matched_output', matched, ot in (1, 3)),
            ('other_input_amount', other_amt, not acp),
            ('own_sequence', own_seq, True)]


def z3_bounds(ht):
    acp = bool(ht & 0x80)
    ot = out_type(ht)
    fixed = list(BASE.vout) if ot == 1 else ([BASE.vout[0]] if ot == 3 else [])
    ft = sum(x.value for x in fixed)
    fb = sum(x.value for x in fixed if x.spk in BENEF)
    b, a, e, f = z3.Ints('b a e f')
    cons = [b >= 0, a >= 0, e >= 0, f >= 0, e <= 10 ** 9]
    if ot == 1:
        cons += [b == 0, a == 0]
    if not acp:
        cons += [e == 0]
    inputs = (s_in.amount + c_in.amount) if not acp else (s_in.amount + e)
    cons.append(ft + b + a + f == inputs)

    def opt(expr, maximize):
        o = z3.Optimize()
        o.add(*cons)
        if maximize:
            o.maximize(expr)
        else:
            o.minimize(expr)
        assert o.check() == z3.sat
        return o.model().eval(expr).as_long()

    return {'min_benef_sat': opt(fb + b, False), 'fee_min_sat': opt(f, False), 'fee_max_sat': opt(f, True)}


def main():
    base_benef = benef(BASE)
    assert base_benef == 980_000 and fee(BASE) == 40_000
    cells = {}
    per_ht = {}
    for ht in VALID:
        h = f'0x{ht:02x}'
        best = {'loss_sat': 0, 'adversary': None, 'attacker_out_sat': 0, 'rewrite': None, 'fees_sat': []}
        for annex in ANNEXES:
            key = f'{h}/annex={int(annex is not None)}'
            mlen = len(sigmsg(BASE, 0, ht, annex, CTX)) + 1
            assert mlen == EXPECTED_LEN[key], (key, mlen)
            d0 = digest(BASE, 0, ht, annex, CTX)
            n_rw = 0
            for name, tx, who in rewrites(ht):
                assert tx.vin[0] == s_in
                assert fee(tx) >= 0 and all(x.value >= 0 for x in tx.vout)
                assert digest(tx, 0, ht, annex, CTX) == d0, (key, name)
                n_rw += 1
                loss = base_benef - benef(tx)
                if annex is None:
                    best['fees_sat'].append(fee(tx))
                    if best['rewrite'] is None or loss > best['loss_sat']:
                        best.update(loss_sat=loss, adversary=who, attacker_out_sat=to_attacker(tx), rewrite=name)
            n_ctl = 0
            for cname, tx, must_change in controls(ht):
                changed = digest(tx, 0, ht, annex, CTX) != d0
                assert changed == must_change, (key, cname, changed)
                n_ctl += 1
            cells[key] = {'sigmsg_len': mlen, 'digest_preserving_rewrites': n_rw, 'controls': n_ctl}
        zb = z3_bounds(ht)
        assert base_benef - zb['min_benef_sat'] == best['loss_sat'], (h, zb, best)
        best['z3'] = zb
        best['fee_bounded'] = zb['fee_max_sat'] < 10 ** 8
        best['turn293_label'] = T293[h]
        best['wallet_rule'] = WALLET_RULE[h]
        per_ht[h] = best

    losses = {h: per_ht[h]['loss_sat'] for h in per_ht}
    assert losses == {'0x00': 0, '0x01': 0, '0x02': 980_000, '0x03': 280_000,
                      '0x81': 0, '0x82': 980_000, '0x83': 280_000}, losses
    for h in ('0x00', '0x01'):
        assert per_ht[h]['z3']['fee_min_sat'] == per_ht[h]['z3']['fee_max_sat'] == 40_000
    assert per_ht['0x81']['fees_sat'] == [140_000, 0]
    assert per_ht['0x82']['attacker_out_sat'] == 999_800
    observer = sorted(h for h in per_ht if per_ht[h]['adversary'] == 'any observer' and losses[h] > 0)
    mislabeled = sorted(h for h in per_ht if losses[h] > 0 and 'upper bound' not in T293[h])
    assert observer == ['0x82', '0x83'] and mislabeled == ['0x82', '0x83']
    assert len(cells) == 14

    report = {
        'fixture': {'signer_input_sat': s_in.amount, 'cosigner_input_sat': c_in.amount,
                    'reviewed_beneficiary_sat': base_benef, 'reviewed_fee_sat': fee(BASE),
                    'attacker_relay_fee_sat': RELAY_FEE},
        'cells': cells,
        'per_hash_type': per_ht,
        'observer_exploitable': observer,
        'turn293_mislabeled': mislabeled,
        'verdict': 'wallet display gap, not a consensus flaw: R6.10 inherits BIP-341 hash-type semantics',
        'z3_version': z3.get_version_string(),
        'source_sha256': hashlib.sha256(open(__file__, 'rb').read()).hexdigest(),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS r610 value-at-risk: 14 cells; losses 0x02=980000 0x03=280000 0x82=980000 0x83=280000; '
          '0x82 observer takes 999800; 0x81 fee 0..140000; z3 optimum matches; mislabeled=' + ','.join(mislabeled))


if __name__ == '__main__':
    main()
