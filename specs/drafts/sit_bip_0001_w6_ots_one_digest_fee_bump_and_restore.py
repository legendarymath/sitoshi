#!/usr/bin/env python3
# SIT-BIP-0001 W6: one digest per one-time key. Fee bumps and wallet restores for
# OP_CAT Lamport/W-OTS payments without a second signature (closes RTOTS2-F1).
#
# Red-Team RT-OTS2 (Turn 2149): a second signed digest under one W-OTS key leaves a
# median of 36.02 bits of grinding at radix 256 (44.58 at radix 16).
# W6 is wallet and relay policy only: 0 consensus bytes, 0 charges changed.
#   W6.1 An OTS leaf signs exactly one sighash for the lifetime of its key.
#   W6.2 Fee bumps never re-sign an OTS input: SIGHASH_ANYONECANPAY|ALL with an
#        exact-value fee input (no added change), or a v3 parent with a P2A anchor
#        bumped by a CPFP child. Signers persist (outpoint, digest) before release.
#   W6.3 A wallet loaded from backup quarantines the OTS leaves of unspent outputs
#        and spends them through the stateless leaf.
#   W6.4 No OTS-only outputs: a P2MR tree with an OTS leaf also holds a stateless
#        leaf (here SLH-DSA-SHA2-128s, ADOPTED at 28,105 WU).
# The gate reuses the exact forge counter and W-OTS code of
# implementation/redteam/rt_ots2_second_signature_forgery_gate.py unchanged, signs real
# BIP-341 script-path sighashes, spends the SLH leaf with liboqs, and model-checks the
# wallet state machine with Z3 (three negative controls must be sat).
import hashlib, importlib.util, json, sys, time
from pathlib import Path
import z3
try:
    import oqs
except Exception as e:
    print(json.dumps({'status': 'FAIL', 'error': 'oqs import: %s' % e}))
    print('FAIL: W6 | oqs unavailable')
    sys.exit(1)

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
RT_PATH = ROOT / 'implementation' / 'redteam' / 'rt_ots2_second_signature_forgery_gate.py'
FAILS = []
CHECKS = []
LEAF_VER = 0xc0
SLH_CHARGE = 28105
OTS_P2TR_WU_T2143 = 9154
P2MR_SAVING_WU_W5 = 32
FEES = [500, 750, 1000, 1500, 2000, 3000, 4500, 6000]
SLH_CANDS = ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple']
RULES = [
    'W6.1 an OTS leaf signs exactly one sighash for the lifetime of its key; rebroadcasting the same signed tx is allowed',
    'W6.2 fee bumps never re-sign an OTS input: ANYONECANPAY|ALL plus an exact-value fee input (no added change), or a v3 parent with a P2A anchor and a CPFP child; persist (outpoint, digest) before releasing a signature',
    'W6.3 a wallet loaded from backup quarantines OTS leaves of unspent outputs and spends via the stateless leaf',
    'W6.4 no OTS-only outputs: every P2MR tree with an OTS leaf also commits a stateless leaf (SLH-DSA-128s)',
]


def log(m):
    print('[w6 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def need(name, cond):
    CHECKS.append(name)
    if not cond:
        FAILS.append(name)
    return bool(cond)


def sha(b):
    return hashlib.sha256(b).digest()


def th(tag, msg):
    t = sha(tag.encode())
    return sha(t + t + msg)


def cs(n):
    if n < 253:
        return bytes([n])
    if n <= 0xffff:
        return bytes([0xfd]) + n.to_bytes(2, 'little')
    return bytes([0xfe]) + n.to_bytes(4, 'little')


def ser_wit(items):
    return cs(len(items)) + b''.join(cs(len(x)) + x for x in items)


def ser_out(v, spk):
    return v.to_bytes(8, 'little') + cs(len(spk)) + spk


def leaf_hash(script, ver=LEAF_VER):
    return th('TapLeaf', bytes([ver]) + cs(len(script)) + script)


def branch(a, b):
    return th('TapBranch', min(a, b) + max(a, b))


def p2mr_spk(root):
    return bytes([0x52, 0x20]) + root


P2A_SPK = bytes([0x51, 0x02, 0x4e, 0x73])
RECIP = p2mr_spk(sha(b'w6-recipient'))
CHANGE = p2mr_spk(sha(b'w6-change'))
FEE_SPK = p2mr_spk(sha(b'w6-fee-key'))


def outpoint(i):
    return i['txid'] + i['vout'].to_bytes(4, 'little')


def ser_stripped(tx):
    b = tx['version'].to_bytes(4, 'little') + cs(len(tx['inputs']))
    for i in tx['inputs']:
        b += outpoint(i) + cs(0) + i['seq'].to_bytes(4, 'little')
    b += cs(len(tx['outputs'])) + b''.join(ser_out(v, s) for v, s in tx['outputs'])
    return b + tx['locktime'].to_bytes(4, 'little')


def txid(tx):
    return sha(sha(ser_stripped(tx)))


def weight(tx, witnesses):
    return 4 * len(ser_stripped(tx)) + 2 + sum(len(ser_wit(w)) for w in witnesses)


def sighash(tx, idx, ht, tapleaf):
    # BIP-341 SigMsg + BIP-342 extension (ext_flag 1, key_version 0, no codeseparator).
    acp = ht & 0x80
    ot = ht & 3
    ins = tx['inputs']
    m = bytes([0, ht]) + tx['version'].to_bytes(4, 'little') + tx['locktime'].to_bytes(4, 'little')
    if not acp:
        m += sha(b''.join(outpoint(i) for i in ins))
        m += sha(b''.join(i['amount'].to_bytes(8, 'little') for i in ins))
        m += sha(b''.join(cs(len(i['spk'])) + i['spk'] for i in ins))
        m += sha(b''.join(i['seq'].to_bytes(4, 'little') for i in ins))
    if ot not in (2, 3):
        m += sha(b''.join(ser_out(v, s) for v, s in tx['outputs']))
    m += bytes([2])
    if acp:
        i = ins[idx]
        m += outpoint(i) + i['amount'].to_bytes(8, 'little') + cs(len(i['spk'])) + i['spk'] + i['seq'].to_bytes(4, 'little')
    else:
        m += idx.to_bytes(4, 'little')
    if ot == 3:
        v, s = tx['outputs'][idx]
        m += sha(ser_out(v, s))
    m += tapleaf + bytes([0]) + bytes([255] * 4)
    return th('TapSighash', m)


def load_rt():
    spec = importlib.util.spec_from_file_location('rt_ots2_w6', str(RT_PATH))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def forgeable(rt, digests, b=8):
    total, k = rt.forge_count((tuple(digests), b, 32))
    bits = rt.bits_of((total, k))
    f = total - k
    return f, k, (round(bits, 3) if bits is not None else None), (round(rt.lg(f), 3) if f > 0 else None)


def pick(cands):
    en = set(oqs.get_enabled_sig_mechanisms())
    for c in cands:
        if c in en:
            return c
    return None


def verify_slh(tx, idx, wit, alg):
    # Independent fixture verifier for a P2MR SLH leaf: v2 program, control block
    # 1 + 32*m bytes (no internal key, parity bit 1), Merkle root, key commitment, signature.
    try:
        sig, pk, script, ctrl = wit
        spk = tx['inputs'][idx]['spk']
        if len(spk) != 34 or spk[:2] != bytes([0x52, 0x20]):
            return False
        if len(ctrl) < 1 or (len(ctrl) - 1) % 32 or ctrl[0] != (LEAF_VER | 1):
            return False
        lh = leaf_hash(script, ctrl[0] & 0xfe)
        h = lh
        for j in range(1, len(ctrl), 32):
            h = branch(h, ctrl[j:j + 32])
        if h != spk[2:]:
            return False
        if len(script) != 34 or script[0] != 0x20 or script[33] != 0xbd or script[1:33] != sha(pk):
            return False
        v = oqs.Signature(alg)
        return bool(v.verify(sighash(tx, idx, 0x00, lh), sig, pk))
    except Exception:
        return False


def bmc(K=8, quarantine=True, enforce_record=True, atomic_persist=True):
    # Wallet state machine. act: 0 idle or CPFP/ACP fee bump, 1 sign OTS (persist then
    # release), 2 sign stateless leaf, 3 restore from stale backup, 4 release OTS sig
    # before persisting (only when atomic_persist is False). br = two distinct published digests.
    s = z3.Solver()
    rec = [z3.Int('rec%d' % t) for t in range(K + 1)]
    quar = [z3.Bool('q%d' % t) for t in range(K + 1)]
    pub = [z3.Int('pub%d' % t) for t in range(K + 1)]
    br = [z3.Bool('br%d' % t) for t in range(K + 1)]
    act = [z3.Int('a%d' % t) for t in range(K)]
    dig = [z3.Int('d%d' % t) for t in range(K)]
    s.add(rec[0] == 0, z3.Not(quar[0]), pub[0] == 0, z3.Not(br[0]))
    for t in range(K):
        s.add(act[t] >= 0, act[t] <= 4, dig[t] >= 1, dig[t] <= 4)
        ok = z3.Not(quar[t])
        if enforce_record:
            ok = z3.And(ok, z3.Or(rec[t] == 0, rec[t] == dig[t]))
        npub = z3.If(pub[t] == 0, dig[t], pub[t])
        nbr = z3.Or(br[t], z3.And(pub[t] != 0, pub[t] != dig[t]))
        keep = z3.And(rec[t + 1] == rec[t], quar[t + 1] == quar[t], pub[t + 1] == pub[t], br[t + 1] == br[t])
        s.add(z3.Implies(z3.Or(act[t] == 0, act[t] == 2), keep))
        s.add(z3.Implies(act[t] == 1, z3.And(ok, rec[t + 1] == dig[t], quar[t + 1] == quar[t], pub[t + 1] == npub, br[t + 1] == nbr)))
        s.add(z3.Implies(act[t] == 3, z3.And(rec[t + 1] == 0, quar[t + 1] == z3.BoolVal(quarantine), pub[t + 1] == pub[t], br[t + 1] == br[t])))
        if atomic_persist:
            s.add(act[t] != 4)
        else:
            s.add(z3.Implies(act[t] == 4, z3.And(ok, rec[t + 1] == rec[t], quar[t + 1] == quar[t], pub[t + 1] == npub, br[t + 1] == nbr)))
    s.add(br[K])
    return str(s.check())


def main():
    out = {'gate': 'SIT-BIP-0001 W6', 'rules': RULES, 'consensus_bytes_changed': 0, 'charges_changed': 0}
    need('S0_rt_ots2_source_present', RT_PATH.exists())
    rt = load_rt()
    alg = pick(SLH_CANDS)
    if not need('S1_slh_available', alg is not None):
        print(json.dumps({'status': 'FAIL', 'fails': FAILS}))
        print('FAIL: W6 | no SLH-DSA-128s in liboqs')
        sys.exit(1)
    need('S2_rt_wots_34_chains', len(rt.PK) == 34)
    commit = sha(b''.join(rt.PK))
    leaf_ots = bytes([0x20]) + commit + bytes([0xc8])
    signer = oqs.Signature(alg)
    slh_pk = signer.generate_keypair()
    leaf_slh = bytes([0x20]) + sha(slh_pk) + bytes([0xbd])
    lh_ots, lh_slh = leaf_hash(leaf_ots), leaf_hash(leaf_slh)
    root = branch(lh_ots, lh_slh)
    fund = {'txid': sha(b'w6-funding'), 'vout': 0, 'seq': 0xfffffffd, 'amount': 100000, 'spk': p2mr_spk(root)}

    def pay(fee, extra_in=(), extra_out=(), version=2, anchor=False):
        outs = [(90000, RECIP), (100000 - 90000 - fee, CHANGE)]
        if anchor:
            outs.append((0, P2A_SPK))
        outs += list(extra_out)
        return {'version': version, 'locktime': 0, 'inputs': [fund] + list(extra_in), 'outputs': outs}

    # A: naive RBF ladder re-signs the OTS input (the RTOTS2-F1 footgun).
    dA = [sighash(pay(f), 0, 0x00, lh_ots) for f in FEES]
    need('A1_rbf_ladder_digests_distinct', len(set(dA)) == len(dA))
    a_pair = forgeable(rt, dA[:2], 8)
    a_pair16 = forgeable(rt, dA[:2], 4)
    a_ladder = forgeable(rt, dA, 8)
    need('A2_rbf_ladder_forgeable', a_ladder[0] > 0)
    log('A naive RBF: pair r256 bits %s, pair r16 bits %s, ladder-8 r256 bits %s' % (a_pair[2], a_pair16[2], a_ladder[2]))

    # B: v3 parent with P2A anchor; the CPFP child changes per bump, the parent never does.
    parent = pay(300, version=3, anchor=True)
    dB = []
    child_ok = True
    fee_in = anc_in = None
    for f in FEES:
        fee_in = {'txid': sha(b'w6-cpfp' + f.to_bytes(4, 'little')), 'vout': 0, 'seq': 0xfffffffd, 'amount': f + 1000, 'spk': FEE_SPK}
        anc_in = {'txid': txid(parent), 'vout': 2, 'seq': 0xfffffffd, 'amount': 0, 'spk': P2A_SPK}
        child = {'version': 3, 'locktime': 0, 'inputs': [anc_in, fee_in], 'outputs': [(1000, CHANGE)]}
        child_fee = sum(i['amount'] for i in child['inputs']) - sum(v for v, _ in child['outputs'])
        child_ok = child_ok and child_fee == f and parent['outputs'][2][1] == P2A_SPK
        dB.append(sighash(parent, 0, 0x00, lh_ots))
    need('B1_parent_digest_fixed_across_bumps', len(set(dB)) == 1)
    need('B2_child_spends_anchor_and_pays_bump', child_ok)
    b_forge = forgeable(rt, dB, 8)
    need('B3_cpfp_forgeable_zero', b_forge[0] == 0 and b_forge[1] == 1)
    anchor_wu = 4 * (len(ser_stripped(parent)) - len(ser_stripped(pay(300, version=3))))
    need('B4_anchor_output_52WU', anchor_wu == 52)
    fee_wit = [bytes(666), bytes(897), bytes(34), bytes(33)]
    child_base = {'version': 3, 'locktime': 0, 'inputs': [fee_in], 'outputs': [(1000, CHANGE)]}
    child_full = {'version': 3, 'locktime': 0, 'inputs': [anc_in, fee_in], 'outputs': [(1000, CHANGE)]}
    anchor_in_wu = weight(child_full, [[], fee_wit]) - weight(child_base, [fee_wit])
    need('B5_anchor_input_165WU', anchor_in_wu == 165)
    log('B CPFP: distinct parent digests %d, forgeable %d, anchor out %d WU, anchor in %d WU' % (len(set(dB)), b_forge[0], anchor_wu, anchor_in_wu))

    # C: ANYONECANPAY|ALL with an exact-value fee input.
    base = pay(300)
    d0 = sighash(base, 0, 0x81, lh_ots)
    dC = []
    neg1 = neg2 = True
    tx = base
    for f in FEES:
        fi = {'txid': sha(b'w6-acp' + f.to_bytes(4, 'little')), 'vout': 0, 'seq': 0xfffffffd, 'amount': f, 'spk': FEE_SPK}
        tx = pay(300, extra_in=[fi])
        dC.append(sighash(tx, 0, 0x81, lh_ots))
        neg1 = neg1 and sighash(tx, 0, 0x00, lh_ots) != sighash(base, 0, 0x00, lh_ots)
        neg2 = neg2 and sighash(pay(300, extra_in=[fi], extra_out=[(f // 2, FEE_SPK)]), 0, 0x81, lh_ots) != d0
    need('C1_acp_digest_fixed_across_fee_inputs', set(dC) == {d0})
    c_forge = forgeable(rt, dC, 8)
    need('C2_acp_forgeable_zero', c_forge[0] == 0 and c_forge[1] == 1)
    need('C3_neg_default_hash_type_changes_digest', neg1)
    need('C4_neg_added_change_output_changes_digest', neg2)
    fee_in_wu = 4 * (len(ser_stripped(tx)) - len(ser_stripped(base)))
    need('C5_fee_input_164WU_stripped', fee_in_wu == 164)
    log('C ACP|ALL: distinct digests %d, forgeable %d, fee input %d WU stripped' % (len(set(dC)), c_forge[0], fee_in_wu))

    # D: OTS signature on d0 is public; then the wallet is restored from a stale backup.
    sig1 = rt.wots_sign(d0)
    need('D1_original_ots_signature_verifies', rt.wots_verify(d0, sig1))
    rtx = {'version': 2, 'locktime': 0, 'inputs': [fund], 'outputs': [(99400, RECIP)]}
    d_slh = sighash(rtx, 0, 0x00, lh_slh)
    ts = time.time()
    sig_slh = signer.sign(d_slh)
    sign_ms = round((time.time() - ts) * 1000, 1)
    ctrl = bytes([LEAF_VER | 1]) + lh_ots
    wit = [sig_slh, slh_pk, leaf_slh, ctrl]
    need('D2_restored_slh_spend_accepted', verify_slh(rtx, 0, wit, alg))
    need('D3_neg_changed_amount_rejected', not verify_slh(dict(rtx, outputs=[(99300, RECIP)]), 0, wit, alg))
    need('D4_neg_parity0_control_rejected', not verify_slh(rtx, 0, [sig_slh, slh_pk, leaf_slh, bytes([LEAF_VER]) + lh_ots], alg))
    need('D5_neg_slh_sig_on_ots_leaf_rejected', not verify_slh(rtx, 0, [sig_slh, slh_pk, leaf_ots, bytes([LEAF_VER | 1]) + lh_slh], alg))
    need('D6_neg_wrong_sibling_rejected', not verify_slh(rtx, 0, [sig_slh, slh_pk, leaf_slh, bytes([LEAF_VER | 1]) + sha(b'w6-other')], alg))
    d_forge = forgeable(rt, [d0], 8)
    need('D7_after_restore_ots_forgeable_zero', d_forge[0] == 0 and d_forge[1] == 1)
    nq = None
    for lt in range(8):
        dr = sighash(dict(rtx, locktime=lt), 0, 0x81, lh_ots)
        r = forgeable(rt, [d0, dr], 8)
        if r[0] > 0:
            nq = {'locktime': lt, 'forgeable_log2': r[3], 'bits_to_forge': r[2]}
            break
    need('D8_neg_restore_without_quarantine_forgeable', nq is not None)
    w_slh = weight(rtx, [wit])
    ch_slh = w_slh + max(0, SLH_CHARGE - (len(sig_slh) + len(slh_pk)))
    need('D9_slh_sizes_fips205', len(sig_slh) == 7856 and len(slh_pk) == 32)
    ots_p2mr = OTS_P2TR_WU_T2143 - P2MR_SAVING_WU_W5
    log('D restore: SLH spend weight %d WU charged %d WU sign %.1f ms | OTS forgeable %d | no-quarantine control %s' % (w_slh, ch_slh, sign_ms, d_forge[0], nq))

    z = {'Z1_w6_policy_two_digests': bmc(),
         'Z2_neg_no_quarantine_on_restore': bmc(quarantine=False),
         'Z3_neg_naive_rbf_no_record': bmc(enforce_record=False),
         'Z4_neg_release_before_persist': bmc(atomic_persist=False),
         'Z5_rt_single_signature_forgery_r256': rt.z3_single(8)}
    need('Z1_unsat', z['Z1_w6_policy_two_digests'] == 'unsat')
    need('Z2_sat', z['Z2_neg_no_quarantine_on_restore'] == 'sat')
    need('Z3_sat', z['Z3_neg_naive_rbf_no_record'] == 'sat')
    need('Z4_sat', z['Z4_neg_release_before_persist'] == 'sat')
    need('Z5_unsat', z['Z5_rt_single_signature_forgery_r256'] == 'unsat')
    log('z3 %s' % z)

    headline = {'naive_rbf_pair_bits_r256': a_pair[2], 'naive_rbf_pair_bits_r16': a_pair16[2],
                'naive_rbf_ladder8_bits_r256': a_ladder[2], 'cpfp_forgeable': b_forge[0], 'acp_forgeable': c_forge[0],
                'anchor_output_WU': anchor_wu, 'anchor_input_WU': anchor_in_wu, 'acp_fee_input_stripped_WU': fee_in_wu,
                'slh_restore_weight_WU': w_slh, 'slh_restore_charged_WU': ch_slh,
                'ots_path_p2mr_WU_derived': ots_p2mr, 'ots_path_saving_charged_WU': ch_slh - ots_p2mr}
    out.update({'slh_alg': alg, 'slh_sign_ms': sign_ms,
                'A_naive_rbf': {'pair_r256': {'forgeable_log2': a_pair[3], 'bits': a_pair[2]},
                                'pair_r16': {'forgeable_log2': a_pair16[3], 'bits': a_pair16[2]},
                                'ladder8_r256': {'forgeable_log2': a_ladder[3], 'bits': a_ladder[2]}},
                'B_cpfp_anchor': {'distinct_parent_digests': len(set(dB)), 'forgeable': b_forge[0]},
                'C_acp_all': {'distinct_digests': len(set(dC)), 'forgeable': c_forge[0]},
                'D_restore': {'forgeable_after_restore': d_forge[0], 'neg_no_quarantine': nq},
                'headline': headline, 'z3': z, 'z3_version': z3.get_version_string(), 'checks_run': CHECKS, 'fails': FAILS,
                'scope': 'Digest-level fixture: the OTS leaf script is a 34-byte placeholder committing the 34 W-OTS endpoints; the OTS payment weight is the archived Turn 2143 P2TR figure minus the W5 P2MR control-block saving (derived, not re-serialized). SLH spend uses real liboqs keys and a real BIP-341 script-path sighash. Wallet rules are policy; 0 consensus bytes.'})
    verdict = 'W6_ONE_DIGEST_PER_OTS_KEY_HOLDS' if not FAILS else 'W6_FAIL'
    out['verdict'] = verdict
    out['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(out, indent=1, default=str))
    print('%s: W6 | %s | %s | failed %s' % ('PASS' if not FAILS else 'FAIL', verdict, json.dumps(headline), FAILS))
    sys.exit(1 if FAILS else 0)


if __name__ == '__main__':
    main()
