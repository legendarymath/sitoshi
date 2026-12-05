#!/usr/bin/env python3
'''SIT-BIP-0413 R1: position-free one-signature hash type (SIGHASH_OTS) for one-time PQ keys.

Problem (Red-Team Turns 934, 935, 937): a one-time hash-based key gives away forgery power once
it signs two different digests. OT-1-prime answers with BIP-341 SIGHASH_SINGLE|ANYONECANPAY and
a zero-surplus paired output. That digest still commits to nVersion and nLockTime, and SINGLE
ties the paired output to the same position as the input. A coordinator that rebuilds after a
withheld input reshuffles positions, Bitcoin Core anti-fee-sniping sets nLockTime to the current
tip height, and switching to TRUC (nVersion 3) for a CPFP child changes nVersion. Each of these
forces a second signature, or i filler pairs (Turn 937: 402 WU each) to restore the position.

Consensus rules (SIT-BIP-0002 PQ tapleaf only; other leaf versions unchanged, so soft fork):
  O1  A one-time-key check whose signature item ends in hash type 0x40 uses SIGHASH_OTS.
      Item = sig || 0x40 || CompactSize(j), j minimal-encoded, the index of the bound output.
  O2  M = 0x40 || spend_type || outpoint(36) || amount(8) || CompactSize(len spk) || spk ||
      nSequence(4) || [sha256(CompactSize(len annex) || annex) if annex present] ||
      sha256(serialized output j) || tapleaf_hash(32) || key_version 0x00 || codesep_pos(4).
      digest = TaggedHash(SIT-BIP-0413/OTSSighash, M).
      Not committed: nVersion, nLockTime, input index, j, every other input and output.
  O3  A transaction with any SIGHASH_OTS input must have nVersion >= 2, so BIP-68 always
      applies to the committed nSequence.
  O4  Canonical binding. Process SIGHASH_OTS inputs in input order with claimed set C:
      require j < len(vout), j not in C, and no unclaimed k < j whose serialized output is
      byte-identical to output j; then add j to C. Distinctness stops one output paying two
      signers; the lowest-unclaimed clause leaves exactly one valid j, so the witness cannot
      be malleated.
Wallet policy OT-1-double-prime: sign exactly once per one-time key. Surplus = amount minus
value(output j) is the most any party that sees the signature can redirect; keep it at 0 and
pay fees with sponsor inputs or a CPFP/TRUC child. Each one-time key still guards one coin.

Standard library only. Prints JSON; exits 0 only if every check passes.
'''
import hashlib
import itertools
import json
import random
import struct
import sys

OTS_HT = 0x40
SINGLE_ACP = 0x83
TAG_OTS = 'SIT-BIP-0413/OTSSighash'
NO_CODESEP = 0xFFFFFFFF
BASE_LOCKTIME = 800000
P2TR_PREFIX = bytes([0x51, 0x20])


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
    if n <= 0xFFFFFFFF:
        return bytes([0xFE]) + struct.pack('<I', n)
    return bytes([0xFF]) + struct.pack('<Q', n)


def ser_bytes(b):
    return compact(len(b)) + b


def ser_out(o):
    return struct.pack('<q', o['value']) + ser_bytes(o['spk'])


def input_fields(i):
    return (i['txid'] + struct.pack('<I', i['vout']) + struct.pack('<q', i['amount'])
            + ser_bytes(i['spk']) + struct.pack('<I', i['seq']))


def spend_type(i):
    return 2 + (0 if i.get('annex') is None else 1)


def annex_part(i):
    a = i.get('annex')
    return b'' if a is None else sha256(ser_bytes(a))


def ext(i):
    return i['leaf'] + bytes([0]) + struct.pack('<I', i.get('codesep', NO_CODESEP))


def bip341_msg(tx, idx):
    '''BIP-341 SigMsg for SIGHASH_SINGLE|ANYONECANPAY, script path (ext_flag 1), with epoch.'''
    if idx >= len(tx['vout']):
        return None
    i = tx['vin'][idx]
    return (bytes([0, SINGLE_ACP]) + struct.pack('<i', tx['version'])
            + struct.pack('<I', tx['locktime']) + bytes([spend_type(i)]) + input_fields(i)
            + annex_part(i) + sha256(ser_out(tx['vout'][idx])) + ext(i))


def bip341_digest(tx, idx):
    m = bip341_msg(tx, idx)
    return None if m is None else tagged('TapSighash', m)


def ots_msg(i, out):
    return (bytes([OTS_HT, spend_type(i)]) + input_fields(i) + annex_part(i)
            + sha256(ser_out(out)) + ext(i))


def ots_digest(i, out):
    return tagged(TAG_OTS, ots_msg(i, out))


def validate_ots(tx, claims, rule='canonical'):
    '''claims: (input_index, j, signed_digest). Digest equality stands in for signature checks.'''
    if tx['version'] < 2:
        return False, 'version'
    vout = tx['vout']
    claimed = set()
    for idx, j, signed in sorted(claims, key=lambda c: c[0]):
        if not 0 <= j < len(vout):
            return False, 'j_range'
        if ots_digest(tx['vin'][idx], vout[j]) != signed:
            return False, 'digest'
        if rule in ('distinct', 'canonical') and j in claimed:
            return False, 'j_reused'
        if rule == 'canonical':
            sj = ser_out(vout[j])
            for k in range(j):
                if k not in claimed and ser_out(vout[k]) == sj:
                    return False, 'j_not_canonical'
        claimed.add(j)
    return True, 'ok'


def canonical_assign(vout, paired):
    claimed, js = set(), []
    for out in paired:
        s = ser_out(out)
        j = next(k for k in range(len(vout)) if k not in claimed and ser_out(vout[k]) == s)
        claimed.add(j)
        js.append(j)
    return js


def rand_input(rng, amount=None):
    return {'txid': rng.randbytes(32), 'vout': rng.randrange(4),
            'amount': rng.randrange(546, 10 ** 8) if amount is None else amount,
            'spk': P2TR_PREFIX + rng.randbytes(32),
            'seq': rng.choice([0xFFFFFFFD, 0xFFFFFFFE, 0xFFFFFFFF]),
            'annex': None, 'leaf': rng.randbytes(32)}


def rand_output(rng, value=None):
    return {'value': rng.randrange(546, 10 ** 8) if value is None else value,
            'spk': P2TR_PREFIX + rng.randbytes(32)}


def rebuild_experiment(rng, n, trials):
    res = {}
    for kind in ('drop_partner', 'shuffle', 'new_locktime', 'version_3'):
        b341 = ots = 0
        for _ in range(trials):
            vin = [rand_input(rng) for _ in range(n)]
            vout = [rand_output(rng, x['amount']) for x in vin]
            tx = {'version': 2, 'locktime': BASE_LOCKTIME, 'vin': vin, 'vout': vout}
            o = rng.randrange(n)
            own_in, own_out = vin[o], vout[o]
            s341 = bip341_digest(tx, o)
            sots = ots_digest(own_in, own_out)
            drop = rng.choice([k for k in range(n) if k != o])
            nin = [vin[k] for k in range(n) if k != drop]
            nout = [vout[k] for k in range(n) if k != drop]
            ver, lt = 2, BASE_LOCKTIME
            if kind == 'shuffle':
                rng.shuffle(nin)
                rng.shuffle(nout)
            elif kind == 'new_locktime':
                lt = BASE_LOCKTIME + rng.randrange(1, 145)
            elif kind == 'version_3':
                ver = 3
            ntx = {'version': ver, 'locktime': lt, 'vin': nin, 'vout': nout}
            ni = next(k for k, x in enumerate(nin) if x is own_in)
            nj = next(k for k, x in enumerate(nout) if x is own_out)
            if bip341_digest(ntx, ni) == s341:
                b341 += 1
            if validate_ots(ntx, [(ni, nj, sots)])[0]:
                ots += 1
        res[kind] = {'trials': trials, 'single_acp_still_valid': b341, 'ots_still_valid': ots}
    return res


def sharing_exhaustive(rng):
    v = 5_000_000_000
    template = rand_output(rng, v)
    signers = [rand_input(rng, v) for _ in range(3)]
    digs = [ots_digest(s, template) for s in signers]
    res = {}
    for n_out in (3, 2):
        tx = {'version': 2, 'locktime': 0, 'vin': signers,
              'vout': [dict(template) for _ in range(n_out)]}
        row = {}
        for rule in ('none', 'distinct', 'canonical'):
            acc = unpaired = max_lost = 0
            for js in itertools.product(range(n_out), repeat=3):
                if validate_ots(tx, [(k, js[k], digs[k]) for k in range(3)], rule)[0]:
                    acc += 1
                    lost = (3 - len(set(js))) * v
                    unpaired += 1 if lost else 0
                    max_lost = max(max_lost, lost)
            row[rule] = {'assignments': n_out ** 3, 'accepted': acc,
                         'accepted_with_unpaired_signer': unpaired, 'max_sat_lost': max_lost}
        res['identical_outputs_%d' % n_out] = row
    return res


def invariance_grid(rng):
    owner = rand_input(rng)
    paired = rand_output(rng, owner['amount'])
    fill_in = [rand_input(rng) for _ in range(4)]
    fill_out = [rand_output(rng) for _ in range(4)]
    base = {'version': 2, 'locktime': 0, 'vin': [owner] + fill_in, 'vout': [paired] + fill_out}
    s341 = bip341_digest(base, 0)
    sots = ots_digest(owner, paired)
    combos = ots_ok = b341_ok = v1_rejected = 0
    for ver in (1, 2, 3):
        for lt in (0, BASE_LOCKTIME, 500000001):
            for ni in range(5):
                for nj in range(5):
                    vin = fill_in[:]
                    vin.insert(ni, owner)
                    vout = fill_out[:]
                    vout.insert(nj, paired)
                    tx = {'version': ver, 'locktime': lt, 'vin': vin, 'vout': vout}
                    combos += 1
                    ok, why = validate_ots(tx, [(ni, nj, sots)])
                    if ok:
                        ots_ok += 1
                    elif ver == 1 and why == 'version':
                        v1_rejected += 1
                    if bip341_digest(tx, ni) == s341:
                        b341_ok += 1
    return {'layouts': combos, 'ots_valid': ots_ok, 'ots_rejected_version_1': v1_rejected,
            'single_acp_valid': b341_ok}


def flip(b):
    return b[:-1] + bytes([b[-1] ^ 1])


def field_sensitivity(rng):
    i = rand_input(rng)
    i['annex'] = bytes([0x50, 0x01])
    out = rand_output(rng)
    base = ots_digest(i, out)

    def mi(key, val):
        j = dict(i)
        j[key] = val
        return ots_digest(j, out)

    def mo(key, val):
        o = dict(out)
        o[key] = val
        return ots_digest(i, o)

    muts = {'txid': mi('txid', flip(i['txid'])), 'vout': mi('vout', i['vout'] + 1),
            'amount': mi('amount', i['amount'] + 1), 'spk': mi('spk', flip(i['spk'])),
            'sequence': mi('seq', i['seq'] ^ 1), 'annex': mi('annex', bytes([0x50, 0x02])),
            'annex_removed': mi('annex', None), 'leaf': mi('leaf', flip(i['leaf'])),
            'codesep': mi('codesep', 7), 'out_value': mo('value', out['value'] + 1),
            'out_spk': mo('spk', flip(out['spk']))}
    return {k: v != base for k, v in muts.items()}


def replay_test(rng, trials):
    collisions = replays = 0
    for _ in range(trials):
        a = rand_input(rng)
        b = rand_input(rng, a['amount'])
        b['leaf'], b['spk'], b['seq'] = a['leaf'], a['spk'], a['seq']
        out = rand_output(rng, a['amount'])
        da = ots_digest(a, out)
        if ots_digest(b, out) == da:
            collisions += 1
        tx = {'version': 2, 'locktime': 0, 'vin': [a, b], 'vout': [out, dict(out)]}
        if validate_ots(tx, [(1, 0, da)])[0]:
            replays += 1
    return {'pairs': trials, 'digest_collisions': collisions,
            'replayed_signatures_accepted': replays}


def malleation_test(rng, trials):
    honest_ok = tested = alt_canonical = alt_distinct = 0
    for _ in range(trials):
        m = rng.randrange(2, 6)
        contents = [rand_output(rng) for _ in range(rng.randrange(1, m + 1))]
        signers = []
        for _ in range(m):
            c = rng.choice(contents)
            signers.append((rand_input(rng, c['value']), c))
        vout = [dict(c) for _, c in signers]
        vout += [dict(rng.choice(contents)) for _ in range(rng.randrange(0, 3))]
        vout += [rand_output(rng) for _ in range(rng.randrange(0, 3))]
        rng.shuffle(vout)
        tx = {'version': 2, 'locktime': 0, 'vin': [s for s, _ in signers], 'vout': vout}
        digs = [ots_digest(s, c) for s, c in signers]
        js = canonical_assign(vout, [c for _, c in signers])
        claims = [(k, js[k], digs[k]) for k in range(m)]
        if validate_ots(tx, claims)[0]:
            honest_ok += 1
        for k in range(m):
            for alt in range(len(vout)):
                if alt == js[k]:
                    continue
                c2 = list(claims)
                c2[k] = (k, alt, digs[k])
                tested += 1
                if validate_ots(tx, c2, 'canonical')[0]:
                    alt_canonical += 1
                if validate_ots(tx, c2, 'distinct')[0]:
                    alt_distinct += 1
    return {'transactions': trials, 'honest_canonical_accepted': honest_ok,
            'alternate_j_tested': tested, 'alternate_j_accepted_canonical': alt_canonical,
            'alternate_j_accepted_distinct_only': alt_distinct}


def main():
    rng = random.Random(413)
    failures = []

    def check(name, cond):
        if not cond:
            failures.append(name)

    i = rand_input(rng)
    out = rand_output(rng)
    one = {'version': 2, 'locktime': 0, 'vin': [i], 'vout': [out]}
    lens = {'single_acp_sigmsg_bytes': len(bip341_msg(one, 0)),
            'ots_sigmsg_bytes': len(ots_msg(i, out)),
            'extra_witness_bytes_vs_single_acp_j_lt_253': len(bytes([OTS_HT]) + compact(0)) - 1}
    check('len_single_acp_163', lens['single_acp_sigmsg_bytes'] == 163)
    check('len_ots_154', lens['ots_sigmsg_bytes'] == 154)
    check('witness_extra_1', lens['extra_witness_bytes_vs_single_acp_j_lt_253'] == 1)

    trials = 2000
    rebuild = {}
    for n in (3, 6, 11):
        r = rebuild_experiment(rng, n, trials)
        r['shuffle']['expected_single_acp_rate'] = round(1.0 / (n - 1), 4)
        rebuild['inputs_%d_drop_1' % n] = r
        for kind in r:
            check('ots_survives_%s_%d' % (kind, n), r[kind]['ots_still_valid'] == trials)
        check('single_acp_drop_ok_%d' % n, r['drop_partner']['single_acp_still_valid'] == trials)
        check('single_acp_shuffle_breaks_%d' % n, r['shuffle']['single_acp_still_valid'] < trials)
        check('single_acp_locktime_breaks_%d' % n, r['new_locktime']['single_acp_still_valid'] == 0)
        check('single_acp_v3_breaks_%d' % n, r['version_3']['single_acp_still_valid'] == 0)

    sh = sharing_exhaustive(rng)
    s3, s2 = sh['identical_outputs_3'], sh['identical_outputs_2']
    check('share3_none', (s3['none']['accepted'], s3['none']['accepted_with_unpaired_signer'],
                          s3['none']['max_sat_lost']) == (27, 21, 10_000_000_000))
    check('share3_distinct', (s3['distinct']['accepted'], s3['distinct']['accepted_with_unpaired_signer']) == (6, 0))
    check('share3_canonical', (s3['canonical']['accepted'], s3['canonical']['accepted_with_unpaired_signer']) == (1, 0))
    check('share2_none', (s2['none']['accepted'], s2['none']['accepted_with_unpaired_signer']) == (8, 8))
    check('share2_distinct', s2['distinct']['accepted'] == 0)
    check('share2_canonical', s2['canonical']['accepted'] == 0)

    grid = invariance_grid(rng)
    check('grid', (grid['layouts'], grid['ots_valid'], grid['ots_rejected_version_1'],
                   grid['single_acp_valid']) == (225, 150, 75, 5))

    sens = field_sensitivity(rng)
    check('field_sensitivity', all(sens.values()))

    rep = replay_test(rng, 10000)
    check('replay', rep['digest_collisions'] == 0 and rep['replayed_signatures_accepted'] == 0)

    mal = malleation_test(rng, 2000)
    check('mall_honest', mal['honest_canonical_accepted'] == mal['transactions'])
    check('mall_canonical_zero', mal['alternate_j_accepted_canonical'] == 0)
    check('mall_distinct_shows_gap', mal['alternate_j_accepted_distinct_only'] > 0)

    report = {'proposal': 'SIT-BIP-0413 R1 SIGHASH_OTS', 'message_lengths': lens,
              'rebuild_survival': rebuild, 'output_sharing_exhaustive': sh,
              'invariance_grid': grid, 'field_sensitivity_changed': sens,
              'cross_input_replay': rep, 'witness_malleation': mal,
              'filler_pairs_needed_after_reposition': {'single_acp': 'i x 402 WU (Turn 937, hand)',
                                                       'sighash_ots': 0},
              'failures': failures, 'status': 'PASS' if not failures else 'FAIL'}
    print(json.dumps(report, indent=1, sort_keys=True))
    sys.exit(0 if not failures else 1)


if __name__ == '__main__':
    main()
