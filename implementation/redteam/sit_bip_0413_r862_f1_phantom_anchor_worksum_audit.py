#!/usr/bin/env python3
# Red-Team 0413-R862-F1 audit of SIT-BIP-0413 R8.6.2 (Architect, Turn 1402).
# Closed by R8.6.2: F1a (receipt proves the anchor wtxid via the BIP-141 coinbase commitment)
# and F1b (coinbase_fields keeps the LAST 6a24aa21a9ed output, as consensus does).
# Still open:
# F2  R8.6.2 keeps K=6 and FLOOR=4*T_ckpt. The predecessor hash is host-supplied, so the
#     floor is the only barrier. A host withholds a signed anchor, mines 7 floor headers over
#     a coinbase whose witness tree holds the anchor wtxid, and verify_r862 accepts. The signer
#     issues lineage keys for an anchor that never confirms; once the restored signer spends the
#     same funding outpoint, a seed-only restore finds none of them (stranded coins).
#     Cost: 7 floor headers = 1.75 checkpoint blocks = 0.35 current blocks at 5x growth.
# F3  Liveness: R8.6.2 has no anchor script policy. A relayer malleates an unsigned P2WSH
#     witness item; the mined wtxid differs from L, no receipt ever verifies, and the funding
#     outpoint is spent. Safe (0 keys issued), but the lineage never activates. Adopting the
#     mined wtxid instead is unsafe: two clones signing the same txid would share one lineage.
# Proposed erratum R8.6.3 (0 consensus bytes, 0 WU, signer rule only):
#   a. headers: every target <= FLOOR, 7 <= n <= 160, and sum(work) >= 36 * work(T_ckpt);
#   b. anchors are P2TR key-path spends with exactly one 64-byte witness item (third-party
#      non-malleable: BIP-341 commits hash_type and annex);
#   c. L stays the signer's own anchor wtxid (R8.6.1a); R8.6.2 receipt parsing is unchanged.
# Scope: synthetic BIP-144 transactions with placeholder signatures; test-scale targets
# (T_ckpt = target(0x2000ffff)); mainnet costs computed from the R8.6.1 constants.
import hashlib, importlib.util, json, statistics, struct, sys, time
from fractions import Fraction
from pathlib import Path
import z3

T0 = time.perf_counter()


def log(msg):
    print('[rt-r862 %6.2fs] %s' % (time.perf_counter() - T0, msg), file=sys.stderr, flush=True)


ROOT = Path(__file__).resolve().parents[2]
R862_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0413_r8_6_2_bip141_anchor_receipt.py'
R861F1_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0413_r861_f1_txid_root_floor_decay_audit.py'


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import')
R862 = load('r862', R862_PATH)
A = load('rt_r861f1', R861F1_PATH)
D = R862.R861
RC = R862.RC
dsha = RC.digest

T_CKPT_T = D.bits_to_target(R862.TEST_CKPT_BITS)
FLOOR_T = R862.FLOOR_TEST
FLOOR_BITS_T = 0x2003fffc
WORK_BLOCKS = 36
MIN_HEADERS = 7
MAX_HEADERS = 160
GROWTH_BITS_T = {1: 0x2000ffff, 5: 0x20003333, 10: 0x20001999}
assert D.bits_to_target(FLOOR_BITS_T) == FLOOR_T


def work(t):
    return (1 << 256) // (t + 1)


W_REQ_T = WORK_BLOCKS * work(T_CKPT_T)
W_REQ_MAIN = WORK_BLOCKS * work(D.T_CKPT)


def coinbase(height, commits, reserved, tag):
    ss = bytes([3]) + height.to_bytes(3, 'little') + bytes([4]) + tag[:4]
    outs = [(312500000, bytes.fromhex('0014') + hashlib.sha256(b'R862F1-pay' + tag).digest()[:20])]
    outs += [(0, R862.COMMIT + c) for c in commits]
    body = (bytes([1]) + bytes(32) + bytes([255]) * 4 + bytes([len(ss)]) + ss + bytes([255]) * 4
            + bytes([len(outs)]) + b''.join(struct.pack('<q', v) + bytes([len(s)]) + s for v, s in outs))
    return struct.pack('<i', 2) + bytes([0, 1]) + body + bytes([1, 32]) + reserved + bytes(4)


def build(pred, txids, wtxids, bits_list, tag, fake_wtxids=None, fake_pos='first'):
    reserved = hashlib.sha256(b'R862F1-reserved' + tag).digest()
    wtree = RC.merkle_levels([bytes(32)] + list(wtxids))
    commits = [dsha(wtree[-1][0] + reserved)]
    ftree = None
    if fake_wtxids is not None:
        ftree = RC.merkle_levels([bytes(32)] + list(fake_wtxids))
        fake = dsha(ftree[-1][0] + reserved)
        commits = [fake] + commits if fake_pos == 'first' else commits + [fake]
    cb = coinbase(940000 + len(tag), commits, reserved, tag)
    cb_txid = RC.coinbase_fields(cb)[0]
    ttree = RC.merkle_levels([cb_txid] + list(txids))
    hs, tries, prev = [], 0, pred
    for k, bits in enumerate(bits_list):
        root = ttree[-1][0] if k == 0 else hashlib.sha256(b'R862F1-succ' + tag + struct.pack('<I', k)).digest()
        h, n = D.mine(prev, root, 1767225600 + 600 * k, bits)
        hs.append(h)
        tries += n
        prev = dsha(h)
    return dict(count=len(txids) + 1, cb=cb, ttree=ttree, wtree=wtree, ftree=ftree, headers=hs, tries=tries)


def receipt(blk, idx, tree=None):
    return (struct.pack('<III', blk['count'], idx, len(blk['cb'])) + blk['cb']
            + RC.path_bytes(blk['ttree'], 0) + RC.path_bytes(tree or blk['wtree'], idx)
            + b''.join(blk['headers']))


def verify_r863(rc, wtxid, pred, floor, w_req):
    try:
        r = RC.Reader(rc)
        count, index, cb_size = struct.unpack('<III', r.take(12))
        RC.require(0 < index < count <= 4_000_000, 'anchor position')
        cb = r.take(cb_size)
        cb_txid, commitment, reserved = RC.coinbase_fields(cb)
        RC.require(len(cb) - 2 - 34 > 64, 'coinbase stripped size')
        tx_root = RC.read_root(r, cb_txid, 0, count)
        w_root = RC.read_root(r, wtxid, index, count)
        RC.require(dsha(w_root + reserved) == commitment, 'witness commitment mismatch')
        rest = len(rc) - r.pos
        n = rest // 80
        RC.require(rest % 80 == 0 and MIN_HEADERS <= n <= MAX_HEADERS, 'header count')
        prev, total = pred, 0
        for i in range(n):
            h = r.take(80)
            RC.require(h[4:36] == prev, 'disconnected headers')
            if i == 0:
                RC.require(h[36:68] == tx_root, 'coinbase inclusion mismatch')
            bits = struct.unpack('<I', h[72:76])[0]
            tgt = D.bits_to_target(bits)
            RC.require(not (bits & 0x00800000) and 0 < tgt <= floor, 'below_floor')
            prev = dsha(h)
            RC.require(int.from_bytes(prev, 'little') <= tgt, 'pow')
            total += work(tgt)
        r.done()
        RC.require(total >= w_req, 'insufficient_work')
        return True, 'ok', n
    except R862.ERRS as e:
        return False, str(e), None


def issue(lineage):
    return set(D.ots_spk(lineage, 0, j) for j in range(4))


def phantom():
    s, f = A.anchor_keypath(b'phantom-withheld')
    w, t = dsha(f), dsha(s)
    pred = hashlib.sha256(b'host-chosen-predecessor').digest()
    blk7 = build(pred, [t], [w], [FLOOR_BITS_T] * (D.K + 1), b'phantom7')
    rc7 = receipt(blk7, 1)
    r862 = R862.verify_r862(rc7, w, pred, FLOOR_T)
    issued = issue(w) if r862[0] else set()
    s2, f2 = A.anchor_keypath(b'restored-signer-new-lineage')
    same_outpoint = A.parse_tx(s)['vin'][0][0] == A.parse_tx(s2)['vin'][0][0]
    chain = A.build_block([A.filler_tx(9100), (s2, f2), A.filler_tx(9101)], 940100)
    found = A.restore_scan([chain], issued)
    honest = A.build_block([A.filler_tx(9200), (s, f)], 940101)
    found_honest = A.restore_scan([honest], issue(w))
    r863_7 = verify_r863(rc7, w, pred, FLOOR_T, W_REQ_T)
    n_att = -(-W_REQ_T // work(FLOOR_T))
    blk_n = build(pred, [t], [w], [FLOOR_BITS_T] * n_att, b'phantomN')
    r863_n = verify_r863(receipt(blk_n, 1), w, pred, FLOOR_T, W_REQ_T)
    return dict(r862=list(r862[:2]), issued=len(issued), same_outpoint=same_outpoint,
                restore_found=found, honest_control_found=found_honest,
                r863_7=list(r863_7[:2]), n_att=n_att, r863_n=list(r863_n[:2]),
                attacker_tries_7=blk7['tries'], attacker_tries_n=blk_n['tries'],
                work_ckpt_blocks_7=round((D.K + 1) * work(FLOOR_T) / work(T_CKPT_T), 4),
                work_ckpt_blocks_n=round(n_att * work(FLOOR_T) / work(T_CKPT_T), 4),
                receipt_bytes_7=len(rc7))


def commitment_order():
    s, f = A.anchor_keypath(b'f1b-order')
    w, t = dsha(f), dsha(s)
    fake_w = hashlib.sha256(b'f1b-fake-wtxid').digest()
    pred = hashlib.sha256(b'f1b-pred').digest()
    out = {}
    for pos in ('first', 'last'):
        blk = build(pred, [t], [w], [FLOOR_BITS_T] * (D.K + 1), b'f1b-' + pos.encode(), [fake_w], pos)
        out['fake_' + pos] = dict(
            honest=list(R862.verify_r862(receipt(blk, 1), w, pred, FLOOR_T)[:2]),
            fake=list(R862.verify_r862(receipt(blk, 1, blk['ftree']), fake_w, pred, FLOOR_T)[:2]))
    return out


def malleation():
    r = b'r862-mall'
    s_sig, f_sig = A.anchor_p2wsh(r, bytes([1]))
    s_mal, f_mal = A.anchor_p2wsh(r, bytes([2]))
    pred = hashlib.sha256(b'mall-pred').digest()
    blk = build(pred, [dsha(s_mal)], [dsha(f_mal)], [FLOOR_BITS_T] * (D.K + 1), b'mall')
    own_l = dsha(f_sig)
    v_own = R862.verify_r862(receipt(blk, 1), own_l, pred, FLOOR_T)
    v_mined = R862.verify_r862(receipt(blk, 1), dsha(f_mal), pred, FLOOR_T)
    issued = issue(own_l) if v_own[0] else set()
    ks, kf = A.anchor_keypath(b'r862-keypath')
    return dict(txid_equal=dsha(s_sig) == dsha(s_mal), wtxid_equal=dsha(f_sig) == dsha(f_mal),
                own=list(v_own[:2]), mined_leaf_verifies=v_mined[0], issued=len(issued),
                lineage_stuck=not v_own[0],
                policy_rejects_p2wsh=not A.signer_policy_keypath(f_sig),
                policy_accepts_keypath=A.signer_policy_keypath(kf))


def clone_anchor(r):
    sig = hashlib.sha256(b'bip340-R|' + r).digest() + hashlib.sha256(b'bip340-s|' + r).digest()
    return A.ser_tx([(D.OUT_A, b'', 0xfffffffd)], [(0, A.MARKER_SPK), (90000, A.p2tr(b'chg-fixed'))], [[sig]])


def clones():
    sa, fa = clone_anchor(b'clone-A')
    sb, fb = clone_anchor(b'clone-B')
    pred = hashlib.sha256(b'clone-pred').digest()
    blk = build(pred, [dsha(sa)], [dsha(fa)], [FLOOR_BITS_T] * (D.K + 1), b'clone')
    rc = receipt(blk, 1)
    mined = fa

    def adopt(own_stripped):
        ok = (dsha(A.parse_tx(mined)['stripped']) == dsha(own_stripped)
              and R862.verify_r862(rc, dsha(mined), pred, FLOOR_T)[0])
        return issue(dsha(mined)) if ok else set()

    def own(own_full):
        return issue(dsha(own_full)) if R862.verify_r862(rc, dsha(own_full), pred, FLOOR_T)[0] else set()

    return dict(txid_equal=dsha(sa) == dsha(sb), wtxid_equal=dsha(fa) == dsha(fb),
                adopt_collisions=len(adopt(sa) & adopt(sb)),
                own_collisions=len(own(fa) & own(fb)), own_issued=[len(own(fa)), len(own(fb))])


def honest_r863():
    rows = {}
    s, f = A.anchor_keypath(b'r863-honest')
    w, t = dsha(f), dsha(s)
    fills = [A.filler_tx(9300 + i) for i in range(3)]
    txids = [dsha(fills[0][0]), t, dsha(fills[1][0]), dsha(fills[2][0])]
    wtxids = [dsha(fills[0][1]), w, dsha(fills[1][1]), dsha(fills[2][1])]
    for g, bits in GROWTH_BITS_T.items():
        tg = D.bits_to_target(bits)
        n = max(MIN_HEADERS, -(-W_REQ_T // work(tg)))
        pred = hashlib.sha256(b'r863-pred' + bytes([g])).digest()
        blk = build(pred, txids, wtxids, [bits] * n, b'r863-g' + bytes([g]))
        rc = receipt(blk, 2)
        ok = verify_r863(rc, w, pred, FLOOR_T, W_REQ_T)
        short = verify_r863(rc[:-80], w, pred, FLOOR_T, W_REQ_T)
        r862 = R862.verify_r862(rc, w, pred, FLOOR_T)
        samples = []
        for _ in range(5):
            t1 = time.thread_time_ns()
            for _ in range(20):
                verify_r863(rc, w, pred, FLOOR_T, W_REQ_T)
            samples.append((time.thread_time_ns() - t1) / 20 / 1000.0)
        rows[str(g)] = dict(headers=n, receipt_bytes=len(rc), accepted=list(ok[:2]),
                            short_accepted=short[0], short_reason=short[1],
                            r862_on_same_receipt=list(r862[:2]), mine_tries=blk['tries'],
                            median_verify_us=round(statistics.median(samples), 3))
    return rows


def cost_table():
    ratio = Fraction(work(D.FLOOR), work(D.T_CKPT))
    n_att = -(-W_REQ_MAIN // work(D.FLOOR))
    rows = []
    for g in (Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(5), Fraction(10)):
        tg = D.T_CKPT * g.denominator // g.numerator
        n_h = max(MIN_HEADERS, -(-W_REQ_MAIN // work(tg)))
        rows.append(dict(growth=float(g),
                         r862_forge_current_blocks=round(float((D.K + 1) * ratio / g), 4),
                         r863_forge_current_blocks=round(float(n_att * ratio / g), 4),
                         r863_honest_headers=n_h, r863_header_bytes=80 * n_h,
                         r862_header_bytes=80 * (D.K + 1)))
    return dict(floor_over_ckpt_work=round(float(ratio), 6), r863_attacker_floor_headers=n_att, rows=rows)


def z3_checks():
    def solve(*cs):
        s = z3.Solver()
        s.set('timeout', 20000)
        s.add(*cs)
        return str(s.check())
    B = z3.Real('B')
    n = z3.Int('n')
    La, Lb, ra, rb = z3.Ints('La Lb ra rb')
    W = z3.Function('W', z3.IntSort(), z3.IntSort())
    inj = z3.Implies(W(ra) == W(rb), ra == rb)
    return {
        'r862_phantom_g5_below_1_block': solve(B > 0, B <= 1, 20 * B >= 7),
        'r863_phantom_g5_below_7_blocks': solve(B > 0, B <= 7, 5 * B >= 36),
        'r863_phantom_g10_below_7_blocks': solve(B > 0, B <= 7, 10 * B >= 36),
        'r863_g5_honest_within_7_headers': solve(n >= 1, n <= 7, 5 * n >= 36),
        'own_wtxid_clone_lineage_collision': solve(inj, ra != rb, La == W(ra), Lb == W(rb), La == Lb),
        'adopt_mined_clone_lineage_collision': solve(inj, ra != rb, La == W(ra), Lb == W(ra), La == Lb),
    }


Z3_EXPECTED = {
    'r862_phantom_g5_below_1_block': 'sat',
    'r863_phantom_g5_below_7_blocks': 'unsat',
    'r863_phantom_g10_below_7_blocks': 'sat',
    'r863_g5_honest_within_7_headers': 'unsat',
    'own_wtxid_clone_lineage_collision': 'unsat',
    'adopt_mined_clone_lineage_collision': 'sat',
}


def main():
    log('phantom anchor')
    P = phantom()
    log('commitment order')
    C = commitment_order()
    log('malleation')
    M = malleation()
    log('clones')
    CL = clones()
    log('honest r863')
    H = honest_r863()
    log('cost table')
    F = cost_table()
    log('z3')
    Z = z3_checks()

    def row(g):
        return [r for r in F['rows'] if r['growth'] == g][0]

    checks = dict(
        f2_phantom_r862_accepts=P['r862'] == [True, 'ok'],
        f2_phantom_strands=(P['issued'] == 4 and P['restore_found'] == 0 and P['same_outpoint']
                            and P['honest_control_found'] == 4),
        r863_rejects_phantom7=P['r863_7'] == [False, 'insufficient_work'],
        r863_attacker_needs_full_work=P['r863_n'] == [True, 'ok'] and P['n_att'] == 144,
        f1b_closed=(C['fake_first']['honest'] == [True, 'ok'] and C['fake_first']['fake'][0] is False
                    and C['fake_last']['fake'] == [True, 'ok'] and C['fake_last']['honest'][0] is False),
        f3_malleation_liveness=(M['txid_equal'] and not M['wtxid_equal'] and M['lineage_stuck']
                                and M['mined_leaf_verifies'] and M['issued'] == 0
                                and M['policy_rejects_p2wsh'] and M['policy_accepts_keypath']),
        adopt_mined_unsafe=(CL['txid_equal'] and not CL['wtxid_equal'] and CL['adopt_collisions'] == 4
                            and CL['own_collisions'] == 0 and CL['own_issued'] == [4, 0]),
        r863_honest_live=(all(r['accepted'] == [True, 'ok'] and not r['short_accepted'] for r in H.values())
                          and [H[k]['headers'] for k in ('1', '5', '10')] == [36, 8, 7]),
        cost_model=(0.3 < row(5.0)['r862_forge_current_blocks'] < 1.0
                    and row(5.0)['r863_forge_current_blocks'] > 7.0
                    and row(10.0)['r863_forge_current_blocks'] < 7.0
                    and [row(g)['r863_honest_headers'] for g in (1.0, 5.0, 10.0)] == [36, 8, 7]),
        z3=all(Z.get(k) == v for k, v in Z3_EXPECTED.items()))
    status = 'PASS' if all(checks.values()) else 'FAIL'
    if status == 'PASS':
        verdict = ('VETO: R8.6.2 closes F1a/F1b but accepts a %d-header phantom anchor (%.2f ckpt blocks, %.2f current '
                   'at 5x); signer issues %d keys, seed-only restore finds %d. P2WSH malleation stalls lineage; '
                   'adopting mined wtxid collides clones (%d keys). R8.6.3 work-sum: forge %.1f blocks at 5x, '
                   'honest headers 36/8/7.' % (D.K + 1, P['work_ckpt_blocks_7'],
                                               row(5.0)['r862_forge_current_blocks'], P['issued'],
                                               P['restore_found'], CL['adopt_collisions'],
                                               row(5.0)['r863_forge_current_blocks']))
    else:
        verdict = 'NOT REPRODUCED: see checks'
    out = dict(status=status, verdict=verdict, checks=checks,
               target='specs/drafts/sit_bip_0413_r8_6_2_bip141_anchor_receipt.py',
               phantom=P, commitment_order=C, malleation=M, clones=CL, honest_r863=H, cost=F,
               z3=Z, z3_expected=Z3_EXPECTED, consensus_bytes=0, weight_units=0,
               r863=dict(work_blocks=WORK_BLOCKS, min_headers=MIN_HEADERS, max_headers=MAX_HEADERS,
                         anchor_policy='P2TR key-path, one 64-byte witness item', lineage='own anchor wtxid'),
               scope='Synthetic BIP-144 txs with placeholder signatures; test-scale targets (T_ckpt=target(0x2000ffff)); mainnet costs from R8.6.1 constants. Python verifier, one thread.',
               runtime_s=round(time.perf_counter() - T0, 3))
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    print('%s: %s' % (status, verdict))
    log('done')
    sys.exit(0 if status == 'PASS' else 1)


if __name__ == '__main__':
    main()
