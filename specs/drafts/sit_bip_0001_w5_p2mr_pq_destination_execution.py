#!/usr/bin/env python3
'''SIT-BIP-0001 W5: execute a complete quantum-safe P2MR (BIP-360, witness v2) destination.

Closes the open item on bip-360-p2qrh: 'Execution of a complete quantum-safe destination under
P2MR remains open.' The earlier carrier file (sit_bip_0002_carrier_p2mr.py) used size placeholders
and never verified a payment.

This gate:
  1. builds a 4-leaf P2MR script tree committing to SHA-256(pk) for Falcon-padded-512, ML-DSA-44,
     SLH-DSA-SHA2-128s and a second (backup) Falcon key, all real liboqs keys;
  2. spends the output through each scheme with a real liboqs signature over the BIP-341
     script-path sighash (ext_flag=1, SIGHASH_DEFAULT, tapleaf hash, key_version 0, codesep 0xffffffff);
  3. validates every spend with an independent fixture verifier: witness v2 program, no key path,
     control block = 1 header byte (leaf_version|1) + 32*m path bytes (no internal key),
     Merkle root, key commitment, PQ signature;
  4. requires 10 negative controls per scheme (30 total) to reject;
  5. reports exact serialized weight, the v1.2 R6.5 charge, the per-block count, and the P2TR delta.

Fixture assumptions (stated, not consensus): leaf script = PUSH32 SHA256(pk) || OP_PQ, where
OP_PQ is an OP_SUCCESS placeholder byte per scheme (0xbb FA, 0xbc ML, 0xbd SLH), leaf version 0xc0.
Charge model (SIT-BIP-0002 R6.5 floor debit): charged = weight + max(0, C_alg - check_bytes),
where check_bytes are the serialized sig and pk witness items. Frozen v1.2: FA 1471, ML 3907, SLH 28105.
0 charges and 0 consensus bytes changed.
'''
import hashlib, json, statistics, sys, time

try:
    import oqs
except Exception as e:  # pragma: no cover
    print(json.dumps({'status': 'FAIL', 'error': 'oqs import: %s' % e}))
    print('FAIL: W5 | oqs unavailable')
    sys.exit(1)

FROZEN = {'FA': 1471, 'ML': 3907, 'SLH': 28105}
CANDS = {'FA': ['Falcon-padded-512'],
         'ML': ['ML-DSA-44'],
         'SLH': ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple']}
EXPECT = {'FA': (666, 897), 'ML': (2420, 1312), 'SLH': (7856, 32)}
OPC = {'FA': 0xbb, 'ML': 0xbc, 'SLH': 0xbd}
ALG_OF = {v: k for k, v in OPC.items()}
LEAF_VER = 0xc0
BLOCK = 4_000_000
T0 = time.time()


def log(m):
    print('[w5 %7.2fs] %s' % (time.time() - T0, m), file=sys.stderr)


def sha(b):
    return hashlib.sha256(b).digest()


def th(tag, msg):
    t = sha(tag.encode())
    return sha(t + t + msg)


def cs(n):
    if n < 253:
        return bytes([n])
    if n <= 0xffff:
        return b'\xfd' + n.to_bytes(2, 'little')
    return b'\xfe' + n.to_bytes(4, 'little')


def ser_wit(items):
    return cs(len(items)) + b''.join(cs(len(x)) + x for x in items)


def leaf_script(alg, pk):
    return bytes([0x20]) + sha(pk) + bytes([OPC[alg]])


def leaf_hash(script, ver=LEAF_VER):
    return th('TapLeaf', bytes([ver]) + cs(len(script)) + script)


def branch(a, b):
    return th('TapBranch', min(a, b) + max(a, b))


def build_levels(leaves):
    levels = [leaves]
    while len(levels[-1]) > 1:
        l = levels[-1]
        levels.append([branch(l[j], l[j + 1]) for j in range(0, len(l), 2)])
    return levels


def path_for(levels, idx):
    p = []
    for l in levels[:-1]:
        p.append(l[idx ^ 1])
        idx //= 2
    return p


def ser_out(v, spk):
    return v.to_bytes(8, 'little') + cs(len(spk)) + spk


def sighash(tx, tapleaf):
    po = tx['txid'] + tx['vout'].to_bytes(4, 'little')
    m = b'\x00' + b'\x00'  # epoch, hash_type = SIGHASH_DEFAULT
    m += tx['version'].to_bytes(4, 'little') + tx['locktime'].to_bytes(4, 'little')
    m += sha(po)
    m += sha(tx['in_amount'].to_bytes(8, 'little'))
    m += sha(cs(len(tx['in_spk'])) + tx['in_spk'])
    m += sha(tx['sequence'].to_bytes(4, 'little'))
    m += sha(b''.join(ser_out(v, s) for v, s in tx['outputs']))
    m += bytes([2])  # spend_type: ext_flag=1, no annex
    m += (0).to_bytes(4, 'little')  # input index
    m += tapleaf + b'\x00' + b'\xff\xff\xff\xff'
    return th('TapSighash', m)


def ser_tx(tx, wit=None):
    b = tx['version'].to_bytes(4, 'little')
    if wit is not None:
        b += b'\x00\x01'
    b += cs(1) + tx['txid'] + tx['vout'].to_bytes(4, 'little') + b'\x00' + tx['sequence'].to_bytes(4, 'little')
    b += cs(len(tx['outputs'])) + b''.join(ser_out(v, s) for v, s in tx['outputs'])
    if wit is not None:
        b += ser_wit(wit)
    return b + tx['locktime'].to_bytes(4, 'little')


def weight(tx, wit):
    s = len(ser_tx(tx))
    t = len(ser_tx(tx, wit))
    return 3 * s + t, s, t


class Reject(Exception):
    pass


def verify_p2mr(tx, wit, names):
    spk = tx['in_spk']
    if not (len(spk) == 34 and spk[0] == 0x52 and spk[1] == 0x20):
        raise Reject('not_p2mr_v2')
    root = spk[2:]
    if len(wit) < 2:
        raise Reject('p2mr_has_no_key_path')
    cb, script, args = wit[-1], wit[-2], wit[:-2]
    if len(cb) < 1 or (len(cb) - 1) % 32 or (len(cb) - 1) // 32 > 128:
        raise Reject('control_block_length')
    if cb[0] != (LEAF_VER | 1):
        raise Reject('control_byte')
    h = leaf_hash(script)
    for i in range(1, len(cb), 32):
        h = branch(h, cb[i:i + 32])
    if h != root:
        raise Reject('merkle_root')
    if len(script) != 34 or script[0] != 0x20:
        raise Reject('unknown_leaf')
    alg = ALG_OF.get(script[33])
    if alg is None:
        raise Reject('unknown_opcode')
    if len(args) != 2:
        raise Reject('stack_shape')
    sig, pk = args
    if sha(pk) != script[1:33]:
        raise Reject('key_commitment')
    msg = sighash(tx, leaf_hash(script))
    try:
        with oqs.Signature(names[alg]) as v:
            ok = v.verify(msg, sig, pk)
    except Exception:
        ok = False
    if not ok:
        raise Reject('pq_signature')
    return alg


def rejects(tx, wit, names):
    try:
        verify_p2mr(tx, wit, names)
        return False, 'ACCEPTED'
    except Reject as r:
        return True, str(r)


def main():
    rc = {'spec': 'SIT-BIP-0001 W5: complete P2MR (witness v2) PQ destination executed with real liboqs signatures; 0 consensus bytes'}
    checks, fails = {}, []

    def need(k, c):
        checks[k] = bool(c)
        if not c:
            fails.append(k)

    enabled = set(oqs.get_enabled_sig_mechanisms())
    names = {}
    for a, c in CANDS.items():
        hit = [n for n in c if n in enabled]
        if hit:
            names[a] = hit[0]
    need('S0_three_mechanisms_enabled', len(names) == 3)
    if len(names) != 3:
        rc.update(checks=checks, fails=fails, status='FAIL', mechanisms=names)
        print(json.dumps(rc, indent=1))
        print('FAIL: W5 | mechanisms missing %s' % fails)
        return 1
    rc['mechanisms'] = names

    signers, pks = {}, {}
    order = ['FA', 'ML', 'SLH', 'FA2']
    for k in order:
        a = 'FA' if k == 'FA2' else k
        s = oqs.Signature(names[a])
        pks[k] = s.generate_keypair()
        signers[k] = s
    scripts = [leaf_script('FA' if k == 'FA2' else k, pks[k]) for k in order]
    lh = [leaf_hash(s) for s in scripts]
    levels = build_levels(lh)
    root = levels[-1][0]
    in_spk = b'\x52\x20' + root
    rcpt = b'\x52\x20' + sha(b'sitoshi-w5-recipient-p2mr-root')
    base = {'version': 2, 'locktime': 0, 'txid': sha(b'sitoshi-w5-funding'), 'vout': 0,
            'sequence': 0xfffffffd, 'in_amount': 100_000, 'in_spk': in_spk,
            'outputs': [(99_000, rcpt)]}
    need('S1_output_is_hash_only_no_ec_point', len(in_spk) == 34 and in_spk[2:] == root)

    spends, negatives, timing = {}, {}, {}
    for idx, k in enumerate(order[:3]):
        alg = k
        cb = bytes([LEAF_VER | 1]) + b''.join(path_for(levels, idx))
        msg = sighash(base, lh[idx])
        sig = signers[k].sign(msg)
        wit = [sig, pks[k], scripts[idx], cb]
        es, ep = EXPECT[alg]
        need('A_%s_sizes_match_fips' % alg, len(sig) == es and len(pks[k]) == ep)
        try:
            got = verify_p2mr(base, wit, names)
        except Reject as r:
            got = 'REJECT:' + str(r)
        need('A_%s_valid_spend_accepted' % alg, got == alg)
        w, s, t = weight(base, wit)
        check_b = len(cs(len(sig)) + sig + cs(len(pk := pks[k])) + pk)
        charged = w + max(0, FROZEN[alg] - check_b)
        analytic = 3 * 94 + 94 + 2 + len(ser_wit(wit))
        need('A_%s_stripped_94' % alg, s == 94)
        need('A_%s_weight_matches_formula' % alg, w == analytic)
        cb_p2tr = 33 + 32 * (len(cb) - 1) // 32
        spends[alg] = {'sig_B': len(sig), 'pk_B': len(pks[k]), 'control_block_B': len(cb),
                       'witness_B': len(ser_wit(wit)), 'stripped_B': s, 'total_B': t,
                       'weight_WU': w, 'check_bytes': check_b, 'r65_charge_WU': FROZEN[alg],
                       'charged_WU': charged, 'per_block': BLOCK // charged,
                       'p2tr_carrier_weight_WU': w + (cb_p2tr - len(cb)),
                       'p2mr_saving_vs_p2tr_WU': cb_p2tr - len(cb)}

        def tx_with(**kw):
            d = dict(base)
            d['outputs'] = list(base['outputs'])
            d.update(kw)
            return d
        other = order[(idx + 1) % 3]
        bad_path = bytearray(cb)
        bad_path[5] ^= 1
        bad_sig = bytearray(sig)
        bad_sig[len(sig) // 2] ^= 1
        cb3 = bytes([LEAF_VER | 1]) + b''.join(path_for(levels, 3))
        nums = bytes.fromhex('50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0')
        cases = {
            'N1_output_amount_changed': (tx_with(outputs=[(98_999, rcpt)]), wit),
            'N2_recipient_changed': (tx_with(outputs=[(99_000, b'\x52\x20' + sha(b'thief'))]), wit),
            'N3_input_amount_changed': (tx_with(in_amount=100_001), wit),
            'N4_key_path_single_sig': (base, [sig]),
            'N5_p2tr_style_33B_control_block': (base, [sig, pks[k], scripts[idx], bytes([LEAF_VER]) + nums + cb[1:]]),
            'N6_corrupted_path': (base, [sig, pks[k], scripts[idx], bytes(bad_path)]),
            'N7_wrong_key': (base, [sig, pks[other], scripts[idx], cb]),
            'N8_sig_moved_to_other_leaf': (base, [sig, pks['FA2'], scripts[3], cb3]),
            'N9_sig_bit_flip': (base, [bytes(bad_sig), pks[k], scripts[idx], cb]),
            'N10_control_byte_parity_0': (base, [sig, pks[k], scripts[idx], bytes([LEAF_VER]) + cb[1:]]),
        }
        res = {}
        for name, (tx, wt) in cases.items():
            ok, why = rejects(tx, wt, names)
            res[name] = why
            need('N_%s_%s' % (alg, name), ok)
        negatives[alg] = res

        ts = []
        for _ in range(15):
            a0 = time.perf_counter_ns()
            verify_p2mr(base, wit, names)
            ts.append(time.perf_counter_ns() - a0)
        timing[alg] = round(statistics.median(ts) / 1000.0, 1)
        log('%s accepted | weight %d | charged %d | per block %d | negatives %d/10 rejected | verify %.1f us'
            % (alg, w, charged, BLOCK // charged, sum(1 for v in res.values() if v != 'ACCEPTED'), timing[alg]))

    n_neg = sum(1 for a in negatives.values() for v in a.values() if v != 'ACCEPTED')
    need('N_all_30_rejected', n_neg == 30)
    need('C1_p2mr_saves_32WU_each', all(v['p2mr_saving_vs_p2tr_WU'] == 32 for v in spends.values()))
    rc.update({
        'tree': {'leaves': order, 'depth': len(levels) - 1, 'root': root.hex()},
        'spends': spends, 'negatives': negatives, 'verify_us_median_15': timing,
        'negatives_rejected': n_neg,
        'rule': ['W5.1 P2MR spends are script-path only: a 1-item witness is invalid (no key path).',
                 'W5.2 Control block = (leaf_version|1) || 32*m path, m <= 128; no internal key.',
                 'W5.3 PQ leaves sign the BIP-341 ext_flag=1 sighash, binding amounts, scriptPubKeys, outputs and tapleaf hash.',
                 'W5.4 Charges come from the frozen SIT-BIP-0002 v1.2 table; W5 adds none.'],
        'scope': 'Fixture interpreter with placeholder OP_PQ bytes and leaf version 0xc0; one input, one output; liboqs via oqs-python; one host. Not bitcoind consensus code; wallet backup handling outside scope.',
        'checks': checks, 'fails': fails, 'runtime_s': round(time.time() - T0, 2)})
    verdict = 'W5_P2MR_PQ_DESTINATION_EXECUTED' if not fails else 'W5_FAIL'
    rc['verdict'] = verdict
    rc['status'] = 'PASS' if not fails else 'FAIL'
    print(json.dumps(rc, indent=1))
    head = {a: (v['weight_WU'], v['charged_WU'], v['per_block']) for a, v in spends.items()}
    print('%s: W5 | %s | %s | negatives %d/30 | failed %s' % (rc['status'], verdict, json.dumps(head), n_neg, fails))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())
