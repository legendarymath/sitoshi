#!/usr/bin/env python3
# SIT-BIP-0001 W6.1: OP_CAT one-time leaves pin SIGHASH_DEFAULT, so fee bumps are CPFP-only.
#
# RT-OTS2b (Turn 2155): RTOTS2B-F2, an OTS signature made with 0x83 (SINGLE|ACP) or
# 0x82 (NONE|ACP) lets anyone redirect 39,000 or 99,000 sat. RTOTS2B-D1: bump by CPFP,
# or pin SIGHASH_DEFAULT with OP_SIZE 64 OP_EQUALVERIFY (4 script bytes).
# W6 (Turn 2157) also allowed an ACP|ALL (0x81) exact-value fee input as a bump path.
#
# W6.1 executes the repository's own leaves to settle which hash types they admit:
#   P1 Turn 2121 Lamport leaf: OP_SIZE 64 OP_EQUALVERIFY sits at byte 256. Every 65-byte
#      signature (all six non-default BIP341 hash types) is rejected there; with those 4
#      bytes removed the same witnesses reach CHECKSIG.
#   P2 Turn 2143 Winternitz leaves (literal/width/sealed): the script assembles the
#      signature as GX || s from a constant and signed digits, so every CHECKSIGVERIFY
#      operand is 64 bytes; an injected extra witness item is rejected.
#   P3 Optional 0x81 variant: OP_1NEGATE OP_CAT before the key push (2 script bytes)
#      makes every CHECKSIG operand sig||0x81, checked against a real BIP341 ACP|ALL
#      script-path sighash; a 65-byte witness signature is rejected at the size pin.
# Amendment W6.2a (policy, 0 consensus bytes): DEFAULT-pinned leaves are bumped only by
# CPFP (P2A anchor or change). The 0x81 fee-input path exists only on the 0x81 variant.
# Z3: a pinned leaf admits exactly one hash type and never one that skips outputs.
import importlib.util, json, subprocess, sys, time
from pathlib import Path
import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
SRC = {
    'lamport_t2121': ROOT / 'implementation' / 'crypto' / 'op_cat_lamport_payment_witness.py',
    'wots_t2143': ROOT / 'implementation' / 'crypto' / 'op_cat_winternitz_payment_endpoint_weight.py',
    'rt_ots2b_t2155': ROOT / 'implementation' / 'redteam' / 'rt_ots2b_fee_bump_digest_invariance_gate.py',
    'w6_t2157': ROOT / 'specs' / 'drafts' / 'sit_bip_0001_w6_ots_one_digest_fee_bump_and_restore.py',
}
NON_DEFAULT = (0x01, 0x02, 0x03, 0x81, 0x82, 0x83)
VALID = (0x00,) + NON_DEFAULT
PIN = bytes([0x82, 0x01, 0x40, 0x88])
ACP_PIN = bytes([0x4f, 0x7e])
CPFP_ANCHOR_OUT_WU, CPFP_ANCHOR_IN_WU = 52, 165
FAILS, CHECKS = [], []
RULES = [
    'W6.1-P every OP_CAT one-time leaf pins exactly one hash type in script; the default pin is OP_SIZE 64 OP_EQUALVERIFY on the binding signature, or a signature assembled in script as GX || s',
    'W6.2a a DEFAULT-pinned one-time input is fee-bumped only by CPFP from its P2A anchor or change output; it is never re-signed and never signed with ANYONECANPAY',
    'W6.2b wallets without package relay may use the 0x81-pinned leaf (OP_1NEGATE OP_CAT before the key push, +2 script bytes) and bump with an exact-value fee input',
    'W6.2c a leaf that admits NONE or SINGLE hash types (0x02, 0x03, 0x82, 0x83) must never hold a one-time key',
]


def log(m):
    print('[w6.1 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def need(name, cond):
    CHECKS.append(name)
    if not cond:
        FAILS.append(name)
    return bool(cond)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def outcome(fn):
    try:
        r = fn()
    except Exception as e:
        return 'REJECT:' + str(e)
    return 'ACCEPT' if r else 'REJECT:final_stack'


def lamport_sighash_acp_all(L, outpoint, prev_script, output, leaf):
    # BIP341 SigMsg, hash_type 0x81, script path (ext_flag 1), single input, no annex.
    parts = [bytes([0x00, 0x81]), L.VERSION, L.LOCKTIME, L.sha(output), bytes([0x02]),
             outpoint, L.struct.pack('<Q', L.PREV_VALUE), L.field(prev_script), L.SEQUENCE,
             leaf, bytes([0x00]), bytes([0xff] * 4)]
    return L.tagged('TapSighash', b''.join(parts))


def part_lamport(L):
    keys = [[L.sha(b'sitoshi/opcat/public-fixture/v1/' + L.struct.pack('<HB', i, bit)) for bit in (0, 1)] for i in range(256)]
    script = L.make_script(keys)
    outpoint = L.sha(b'sitoshi/opcat/synthetic-prevout/v1') + bytes(4)
    output = L.output_bytes(198000, bytes([0x00, 0x14]) + L.sha(b'recipient A')[:20])
    leaf = L.tapleaf(script)
    prev_script, _ = L.carrier(leaf)
    digest = L.sighash(outpoint, prev_script, output, leaf)

    def wit(sig):
        bits = [int(c) for byte in L.sha(sig) for c in format(byte, '08b')]
        return [sig] + [pair[b] for pair, b in zip(keys, bits)]

    sig = L.public_binding_signature(digest)
    unpinned = script[:256] + script[260:]
    need('P1a_lamport_pin_at_256', script[256:260] == PIN and all(b == 0x6b for b in script[:256]))
    need('P1b_lamport_honest_default_accepts', outcome(lambda: L.execute(script, wit(sig), digest)) == 'ACCEPT')
    need('P1c_lamport_pin_removed_honest_accepts', outcome(lambda: L.execute(unpinned, wit(sig), digest)) == 'ACCEPT')
    rows = {}
    for ht in NON_DEFAULT:
        s65 = sig + bytes([ht])
        rows['0x%02x' % ht] = {'pinned': outcome(lambda: L.execute(script, wit(s65), digest)),
                               'pin_removed': outcome(lambda: L.execute(unpinned, wit(s65), digest))}
    need('P1d_lamport_all_65B_rejected_at_pin', all(r['pinned'] == 'REJECT:EQUALVERIFY' for r in rows.values()))
    need('P1e_lamport_pin_removed_reaches_checksig', all(r['pin_removed'] == 'REJECT:CHECKSIG' for r in rows.values()))
    log('P1 lamport pin %s at 256 | 65B rows %s' % (script[256:260].hex(), rows))

    # P3: 0x81-pinned variant. Tail is FROMALT OVER SHA256 EQUALVERIFY <GX> CHECKSIG.
    tail = script[-38:]
    need('P3a_lamport_tail_layout', tail[:4] == bytes([0x6c, 0x78, 0xa8, 0x88]) and tail[4] == 0x20 and tail[-1] == 0xac)
    variant = script[:-34] + ACP_PIN + script[-34:]
    leaf_v = L.tapleaf(variant)
    prev_v, _ = L.carrier(leaf_v)
    d81 = lamport_sighash_acp_all(L, outpoint, prev_v, output, leaf_v)
    d00 = L.sighash(outpoint, prev_v, output, leaf_v)
    need('P3b_acp_digest_differs_from_default', d81 != d00)
    sig81 = L.public_binding_signature(d81)
    sig00 = L.public_binding_signature(d00)
    seen = []
    orig = L.verify_binding

    def spy(pub, s, d):
        seen.append((len(s), s[-1]))
        return len(s) == 65 and s[-1] == 0x81 and orig(pub, s[:64], d)
    L.verify_binding = spy
    try:
        v_ok = outcome(lambda: L.execute(variant, wit(sig81), d81))
        n_ok = len(seen)
        v_65 = outcome(lambda: L.execute(variant, wit(sig81 + bytes([0x83])), d81))
        n_65 = len(seen)
        v_def = outcome(lambda: L.execute(variant, wit(sig00), d81))
    finally:
        L.verify_binding = orig
    need('P3c_variant_honest_acp_all_accepts', v_ok == 'ACCEPT' and seen[:1] == [(65, 0x81)])
    need('P3d_variant_65B_witness_rejected_before_checksig', v_65 == 'REJECT:EQUALVERIFY' and n_65 == n_ok)
    need('P3e_variant_default_type_sig_rejected', v_def == 'REJECT:CHECKSIG')
    need('P3f_variant_extra_2B', len(variant) - len(script) == 2)
    log('P3 0x81 variant: honest %s, 65B %s, default-type %s, +%d B' % (v_ok, v_65, v_def, len(variant) - len(script)))
    return {'script_B': len(script), 'pin_offset': 256, 'pin_hex': script[256:260].hex(), 'rows_65B': rows,
            'variant_script_B': len(variant), 'variant_extra_B': len(variant) - len(script),
            'variant_results': {'honest_0x81': v_ok, 'witness_65B_0x83': v_65, 'default_type_sig': v_def}}


def wots_sealed_args(W, mode='sealed'):
    secrets = [W.sha(b'public test fixture/' + mode.encode() + W.u32(i)) for i in range(W.COUNT)]
    endpoints = [W.chain(x, 15) for x in secrets]
    script = W.build_script(mode, endpoints)
    leaf = W.tagged('TapLeaf', bytes([0xc0]) + W.var(script))
    tweak = W.scalar(W.tagged('TapTweak', W.INTERNAL + leaf))
    q = W.add(W.lift(W.INTERNAL), W.mul(tweak, W.G))
    prev_script = bytes([0x51, 0x20]) + W.be32(q[0])
    msg = W.sighash(prev_script, leaf, 99500, W.RECIPIENT)
    signed = W.be32((1 + W.challenge(W.GX, W.GX, msg)) % W.N)
    digits = [int(c, 16) for c in signed.hex()]
    digits += [int(c, 16) for c in format(64 * 15 - sum(digits), '04x')]
    args = []
    for i in reversed(range(W.COUNT)):
        args.extend((W.chain(secrets[i], digits[i]), W.scriptnum(digits[i])))
    return script, args, msg


def part_wots(W):
    seen = []
    orig = W.schnorr_ok

    def spy(sig, pub, msg):
        seen.append((len(sig), sig[:32] == W.GX))
        return orig(sig, pub, msg)
    W.schnorr_ok = spy
    rows = []
    try:
        for mode in ('literal', 'width', 'sealed'):
            n0 = len(seen)
            r = W.fixture(mode)
            rows.append({'mode': mode, 'weight_WU': r['weight_WU'], 'checksig_operands': len(seen) - n0})
        script, args, msg = wots_sealed_args(W)
        honest = outcome(lambda: W.execute(script, args, msg)[0] == [bytes([1])])
        top = outcome(lambda: W.execute(script, args + [bytes([0x81])], msg)[0] == [bytes([1])])
        bottom = outcome(lambda: W.execute(script, [bytes([0x81])] + args, msg)[0] == [bytes([1])])
    finally:
        W.schnorr_ok = orig
    need('P2a_wots_fixtures_ran_with_checksigs', all(r['checksig_operands'] >= 1 for r in rows))
    need('P2b_wots_every_operand_64B_R_eq_GX', len(seen) > 0 and all(l == 64 and g for l, g in seen))
    need('P2c_wots_honest_sealed_accepts', honest == 'ACCEPT')
    need('P2d_wots_injected_top_item_rejected', top != 'ACCEPT')
    need('P2e_wots_injected_bottom_item_rejected', bottom != 'ACCEPT')
    log('P2 wots operands %d all 64B: %s | honest %s top %s bottom %s' % (len(seen), all(l == 64 for l, _ in seen), honest, top, bottom))
    return {'modes': rows, 'checksig_operands_total': len(seen), 'operand_lengths': sorted(set(l for l, _ in seen)),
            'injection': {'honest': honest, 'extra_top_0x81': top, 'extra_bottom_0x81': bottom}}


def part_fee(RTB):
    b = RTB.part_b()
    t = b['table']
    need('F1_rtots2b_table_reproduced', b['table_mismatches'] == 0 and not RTB.FAILS)
    reach = {'default_pinned': ['0x00'], 'acp_all_pinned': ['0x81'], 'unpinned': ['0x%02x' % h for h in VALID]}
    steal = {k: max(t[h]['stealable_sat'] for h in v if h in t) for k, v in reach.items()}
    need('F2_pinned_leaves_stealable_zero', steal['default_pinned'] == 0 and steal['acp_all_pinned'] == 0)
    need('F3_unpinned_stealable_99000', steal['unpinned'] == 99000)
    need('F4_default_pinned_bumps_cpfp_only', t['0x00']['safe_one_digest_bumps'] == ['cpfp_from_change'])
    need('F5_acp_variant_has_fee_input_path', 'exact_value_fee_input' in t['0x81']['safe_one_digest_bumps'])
    log('F stealable %s | default bumps %s | 0x81 bumps %s' % (steal, t['0x00']['safe_one_digest_bumps'], t['0x81']['safe_one_digest_bumps']))
    return {'stealable_sat': steal, 'bumps': {'default_pinned': t['0x00']['safe_one_digest_bumps'],
            'acp_all_pinned': t['0x81']['safe_one_digest_bumps']}}


def rerun_w6():
    try:
        r = subprocess.run([sys.executable, str(SRC['w6_t2157'])], cwd=str(ROOT), capture_output=True, text=True, timeout=240)
        ok = r.returncode == 0 and 'PASS: W6' in r.stdout
        rc = r.returncode
    except Exception as e:
        ok, rc = False, str(e)
    need('R1_w6_gate_passes_unchanged', ok)
    return {'rc': rc, 'pass': ok}


def z3_leaf(mode, query):
    def accepted(Lv, lastv):
        if mode == 'default':
            return Lv == 64, z3.BitVecVal(0x00, 8)
        if mode == 'acp_all':
            return Lv == 64, z3.BitVecVal(0x81, 8)
        ok = z3.Or(Lv == 64, z3.And(Lv == 65, z3.Or(*[lastv == h for h in NON_DEFAULT])))
        return ok, z3.If(Lv == 64, z3.BitVecVal(0x00, 8), lastv)
    s = z3.Solver()
    ok1, h1 = accepted(z3.Int('L'), z3.BitVec('last', 8))
    s.add(ok1)
    lo = z3.Extract(1, 0, h1)
    if query == 'skips_outputs':
        s.add(z3.Or(lo == 2, lo == 3))
    elif query == 'acp':
        s.add(z3.Extract(7, 7, h1) == 1)
    else:
        ok2, h2 = accepted(z3.Int('L2'), z3.BitVec('last2', 8))
        s.add(ok2, h1 != h2)
    return str(s.check())


def main():
    out = {'gate': 'SIT-BIP-0001 W6.1', 'rules': RULES, 'consensus_bytes_changed': 0, 'charges_changed': 0}
    for k, p in SRC.items():
        need('S0_source_%s' % k, p.exists())
    if FAILS:
        print(json.dumps({'status': 'FAIL', 'fails': FAILS}))
        print('FAIL: W6.1 | missing sources %s' % FAILS)
        sys.exit(1)
    L = load('w61_lamport', SRC['lamport_t2121'])
    W = load('w61_wots', SRC['wots_t2143'])
    RTB = load('w61_rtb', SRC['rt_ots2b_t2155'])
    lam = part_lamport(L)
    wots = part_wots(W)
    fee = part_fee(RTB)
    w6 = rerun_w6()
    z = {}
    expect = {('default', 'skips_outputs'): 'unsat', ('default', 'acp'): 'unsat', ('default', 'two_types'): 'unsat',
              ('acp_all', 'skips_outputs'): 'unsat', ('acp_all', 'acp'): 'sat', ('acp_all', 'two_types'): 'unsat',
              ('unpinned', 'skips_outputs'): 'sat', ('unpinned', 'acp'): 'sat', ('unpinned', 'two_types'): 'sat'}
    for (mode, q), want in expect.items():
        got = z3_leaf(mode, q)
        z['%s.%s' % (mode, q)] = got
        need('Z_%s_%s_%s' % (mode, q, want), got == want)
    log('z3 %s' % z)
    headline = {'lamport_pin_B': 4, 'wots_pin_B': 0, 'acp_variant_extra_B': lam['variant_extra_B'],
                'lamport_65B_rejected_at_pin': sum(1 for r in lam['rows_65B'].values() if r['pinned'] == 'REJECT:EQUALVERIFY'),
                'wots_checksig_operands': wots['checksig_operands_total'], 'wots_operand_lengths': wots['operand_lengths'],
                'stealable_sat': fee['stealable_sat'], 'cpfp_anchor_WU': [CPFP_ANCHOR_OUT_WU, CPFP_ANCHOR_IN_WU]}
    out.update({'lamport_t2121': lam, 'wots_t2143': wots, 'fee_bumps': fee, 'w6_rerun': w6, 'z3': z,
                'z3_version': z3.get_version_string(), 'headline': headline, 'checks_run': CHECKS, 'fails': FAILS,
                'scope': 'Executes the unmodified Turn 2121 and Turn 2143 restricted OP_CAT interpreters and fixtures. The 0x81 variant uses a real BIP341 ACP|ALL script-path sighash and the Turn 2121 public binding signature; its CHECKSIG is a spy that enforces the 0x81 suffix and checks the 64-byte prefix with the original verifier. No Bitcoin Core interpreter, no package-relay test. Wallet rules are policy; 0 consensus bytes.'})
    verdict = 'W6_1_OTS_LEAVES_PIN_DEFAULT_CPFP_ONLY' if not FAILS else 'W6_1_FAIL'
    out['verdict'] = verdict
    out['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(out, indent=1, default=str))
    print('%s: W6.1 | %s | %s | failed %s' % ('PASS' if not FAILS else 'FAIL', verdict, json.dumps(headline), FAILS))
    sys.exit(1 if FAILS else 0)


if __name__ == '__main__':
    main()
