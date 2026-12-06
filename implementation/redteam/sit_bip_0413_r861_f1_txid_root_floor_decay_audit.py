#!/usr/bin/env python3
# Red-Team 0413-R861-F1 audit of SIT-BIP-0413 R8.6.1 (Architect, Turn 1396).
# F1a: verify_anchor() folds the anchor WTXID up to header[36:68], which commits TXIDs.
#      A real SegWit anchor never verifies (liveness loss). The obvious patch (prove the
#      txid instead) lets a relayer-malleated witness move the mined wtxid away from the
#      signer's L, and a seed-only restore then finds none of the device coins.
# F1b: a coinbase can carry several BIP-141 commitment outputs; only the highest index
#      counts. A first-match receipt verifier accepts a non-consensus witness root.
# F2:  FLOOR = 4*T_ckpt is fixed at firmware build time. Forging K+1 = 7 floor headers
#      costs 1.75 checkpoint-era blocks, i.e. 1.75/g current blocks after network
#      difficulty grows g-fold, so the fork_floor_funded7 strand gets cheaper with age.
# Proposed erratum R8.6.2 (0 consensus bytes, 0 WU): (a) anchor receipt = headers +
# coinbase + coinbase txid branch + anchor wtxid branch, checked against the LAST
# commitment output and the single 32-byte reserved value; (b) anchors must be P2TR
# key-path spends with exactly one 64-byte witness item; (c) restored signers use K=143.
# Scope: transactions follow BIP-144 serialization; signature bytes are placeholders
# and are not consensus-validated. Headers are mined at regtest difficulty.
import hashlib, importlib.util, json, math, os, struct, sys, time
import z3

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DRAFT = os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0413_r8_6_1_wtxid_lineage_work_floor.py')
_spec = importlib.util.spec_from_file_location('r861', DRAFT)
D = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(D)

K = D.K
GAP = 3
K_FIX = 143
NULL_PREVOUT = bytes(32) + bytes.fromhex('ffffffff')
COMMIT_PREFIX = bytes.fromhex('6a24aa21a9ed')
MARKER_SPK = bytes.fromhex('6a14') + D.MARKER


def log(msg, t0=[time.perf_counter()]):
    print('[rt-r861 %6.2fs] %s' % (time.perf_counter() - t0[0], msg), file=sys.stderr, flush=True)


def cs(n):
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return bytes([0xfd]) + struct.pack('<H', n)
    return bytes([0xfe]) + struct.pack('<I', n)


def ser_tx(vin, vout, wit, version=2, locktime=0):
    head = struct.pack('<i', version)
    ins = cs(len(vin)) + b''.join(p + cs(len(s)) + s + struct.pack('<I', q) for p, s, q in vin)
    outs = cs(len(vout)) + b''.join(struct.pack('<q', v) + cs(len(s)) + s for v, s in vout)
    lt = struct.pack('<I', locktime)
    stripped = head + ins + outs + lt
    if not any(wit):
        return stripped, stripped
    w = b''.join(cs(len(st)) + b''.join(cs(len(it)) + it for it in st) for st in wit)
    return stripped, head + bytes([0, 1]) + ins + outs + w + lt


def parse_tx(b):
    pos = [0]

    def rd(n):
        v = b[pos[0]:pos[0] + n]
        if len(v) != n:
            raise ValueError('short')
        pos[0] += n
        return v

    def rcs():
        f = rd(1)[0]
        if f < 0xfd:
            return f
        if f == 0xfd:
            return struct.unpack('<H', rd(2))[0]
        if f == 0xfe:
            return struct.unpack('<I', rd(4))[0]
        return struct.unpack('<Q', rd(8))[0]

    ver = rd(4)
    segwit = len(b) > 6 and b[4] == 0 and b[5] == 1
    if segwit:
        rd(2)
    a = pos[0]
    vin = []
    for _ in range(rcs()):
        p = rd(36)
        s = rd(rcs())
        q = rd(4)
        vin.append((p, s, q))
    vout = []
    for _ in range(rcs()):
        v = struct.unpack('<q', rd(8))[0]
        vout.append((v, rd(rcs())))
    z = pos[0]
    wit = []
    if segwit:
        for _ in vin:
            n = rcs()
            wit.append([rd(rcs()) for _ in range(n)])
    lt = rd(4)
    if pos[0] != len(b):
        raise ValueError('trailing')
    return dict(vin=vin, vout=vout, wit=wit, stripped=ver + b[a:z] + lt)


def p2tr(tag):
    return bytes.fromhex('5120') + hashlib.sha256(tag).digest()


def push_height(h):
    b = h.to_bytes((h.bit_length() + 8) // 8, 'little')
    return bytes([len(b)]) + b


def filler_tx(i):
    prev = hashlib.sha256(b'fill-prev|%d' % i).digest() + struct.pack('<I', i % 3)
    sig = hashlib.sha256(b'fill-sig|%d' % i).digest() * 2 + bytes([1])
    pk = bytes([2]) + hashlib.sha256(b'fill-pk|%d' % i).digest()
    spk = bytes.fromhex('0014') + hashlib.sha256(b'fill-out|%d' % i).digest()[:20]
    return ser_tx([(prev, b'', 0xfffffffd)], [(10000 + i, spk)], [[sig, pk]])


def anchor_keypath(r):
    sig = hashlib.sha256(b'bip340-R|' + r).digest() + hashlib.sha256(b'bip340-s|' + r).digest()
    return ser_tx([(D.OUT_A, b'', 0xfffffffd)], [(0, MARKER_SPK), (90000, p2tr(b'chg|' + r))], [[sig]])


def anchor_p2wsh(r, x):
    # witnessScript OP_DROP <pk> OP_CHECKSIG: the dropped item x is not covered by the signature.
    pk = bytes([2]) + hashlib.sha256(b'anchor-pk').digest()
    script = bytes([0x75, 0x21]) + pk + bytes([0xac])
    sig = hashlib.sha256(b'ecdsa|' + r).digest() * 2 + bytes([1])
    return ser_tx([(D.OUT_B, b'', 0xfffffffd)], [(0, MARKER_SPK), (90000, p2tr(b'chg|' + r))], [[sig, x, script]])


def signer_policy_keypath(full):
    tx = parse_tx(full)
    return len(tx['wit']) == len(tx['vin']) == 1 and len(tx['wit'][0]) == 1 and len(tx['wit'][0][0]) == 64


def build_block(body, height, fake=None):
    reserved = hashlib.sha256(b'reserved|%d' % height).digest()
    wleaves = [bytes(32)] + [D.dsha(f) for _, f in body]
    commit = D.dsha(D.merkle_root_and_path(wleaves, 0)[0] + reserved)
    outs = [(312500000, p2tr(b'miner|%d' % height))]
    fake_leaves = None
    if fake is not None:
        fake_leaves = list(wleaves)
        fake_leaves[fake[0]] = fake[1]
        outs.append((0, COMMIT_PREFIX + D.dsha(D.merkle_root_and_path(fake_leaves, 0)[0] + reserved)))
    outs.append((0, COMMIT_PREFIX + commit))
    cb = ser_tx([(NULL_PREVOUT, push_height(height) + b'sitoshi', 0xffffffff)], outs, [[reserved]])
    txs = [cb] + list(body)
    txids = [D.dsha(s) for s, _ in txs]
    root = D.merkle_root_and_path(txids, 0)[0]
    prev = hashlib.sha256(b'prev|%d' % height).digest()
    hs = []
    for k in range(K + 1):
        r = root if k == 0 else hashlib.sha256(b'succ|%d|%d' % (height, k)).digest()
        h, _ = D.mine(prev, r, 1767225600 + 600 * k, D.EASY_BITS)
        hs.append(h)
        prev = D.dsha(h)
    return dict(txs=txs, txids=txids, wleaves=wleaves, fake_leaves=fake_leaves, headers=hs)


def draft_proof(blk, pos):
    return dict(headers=blk['headers'], idx=pos, path=D.merkle_root_and_path(blk['txids'], pos)[1])


def fix_receipt(blk, pos, leaves=None):
    return dict(headers=blk['headers'], coinbase=blk['txs'][0][1],
                cb_path=D.merkle_root_and_path(blk['txids'], 0)[1], idx=pos,
                wpath=D.merkle_root_and_path(leaves or blk['wleaves'], pos)[1])


def receipt_bytes(r):
    return 80 * len(r['headers']) + len(r['coinbase']) + 32 * (len(r['cb_path']) + len(r['wpath'])) + 4 + 2


def headers_ok(hs, k, floor_target):
    if len(hs) != k + 1:
        return False, 'len'
    for j, h in enumerate(hs):
        tgt = D.bits_to_target(struct.unpack('<I', h[72:76])[0])
        if floor_target is not None and tgt > floor_target:
            return False, 'below_floor'
        if D.hhash_int(h) > tgt:
            return False, 'pow'
        if j and h[4:36] != D.dsha(hs[j - 1]):
            return False, 'link'
    return True, 'ok'


def fold(leaf, idx, path):
    h = leaf
    for s in path:
        h = D.dsha(s + h) if idx & 1 else D.dsha(h + s)
        idx //= 2
    return h


def verify_fix(r, my_wtxid, k, floor_target, rule='last'):
    ok, why = headers_ok(r['headers'], k, floor_target)
    if not ok:
        return False, why
    try:
        cb = parse_tx(r['coinbase'])
    except ValueError:
        return False, 'cb_parse'
    if len(cb['vin']) != 1 or cb['vin'][0][0] != NULL_PREVOUT:
        return False, 'not_coinbase'
    if not D.merkle_check(D.dsha(cb['stripped']), 0, r['cb_path'], r['headers'][0][36:68]):
        return False, 'cb_merkle'
    d = len(r['cb_path'])
    if len(r['wpath']) != d or not (1 <= r['idx'] < (1 << d)):
        return False, 'idx_range'
    if len(cb['wit']) != 1 or len(cb['wit'][0]) != 1 or len(cb['wit'][0][0]) != 32:
        return False, 'reserved'
    commits = [s[6:38] for _, s in cb['vout'] if len(s) >= 38 and s[:6] == COMMIT_PREFIX]
    if not commits:
        return False, 'no_commit'
    c = commits[-1] if rule == 'last' else commits[0]
    if D.dsha(fold(my_wtxid, r['idx'], r['wpath']) + cb['wit'][0][0]) != c:
        return False, 'wtxid_merkle'
    return True, 'ok'


def restore_scan(blocks, funded):
    found = set()
    for blk in blocks:
        for _, f in blk['txs']:
            if not any(spk == MARKER_SPK for _, spk in parse_tx(f)['vout']):
                continue
            w = D.dsha(f)
            for e in range(GAP):
                for j in range(4):
                    s = D.ots_spk(w, e, j)
                    if s in funded:
                        found.add(s)
    return len(found)


def issue(lineage):
    return set(D.ots_spk(lineage, 0, j) for j in range(4))


def position_sweep():
    rows = []
    tot = dict(positions=0, draft_wtxid=0, draft_txid=0, fix_wtxid=0, fix_wrong=0, fix_txid_leaf=0)
    for n in (1, 4, 8, 16):
        fr = None
        for p in range(1, n + 1):
            fill = [filler_tx(1000 * n + i) for i in range(n - 1)]
            anc = anchor_keypath(b'sweep|%d|%d' % (n, p))
            body = fill[:p - 1] + [anc] + fill[p - 1:]
            blk = build_block(body, 900000 + 100 * n + p)
            txid, wtxid = D.dsha(anc[0]), D.dsha(anc[1])
            dp = draft_proof(blk, p)
            fr = fix_receipt(blk, p)
            tot['positions'] += 1
            tot['draft_wtxid'] += int(D.verify_anchor(dp, wtxid, K, None)[0])
            tot['draft_txid'] += int(D.verify_anchor(dp, txid, K, None)[0])
            tot['fix_wtxid'] += int(verify_fix(fr, wtxid, K, None)[0])
            tot['fix_wrong'] += int(verify_fix(fr, hashlib.sha256(wtxid).digest(), K, None)[0])
            tot['fix_txid_leaf'] += int(verify_fix(fr, txid, K, None)[0])
        rows.append(dict(payments=n, receipt_bytes_K6=receipt_bytes(fr),
                         receipt_bytes_K143=receipt_bytes(fr) + 80 * (K_FIX - K)))
    return tot, rows


def malleation():
    r = b'hedged-nonce-B'
    s_sig, f_sig = anchor_p2wsh(r, bytes([1]))
    s_mal, f_mal = anchor_p2wsh(r, bytes([2]))
    blk = build_block([filler_tx(5000), filler_tx(5001), (s_mal, f_mal), filler_tx(5002)], 910000)
    txid_s, wtxid_s, wtxid_m = D.dsha(s_sig), D.dsha(f_sig), D.dsha(f_mal)
    patched_ok = D.verify_anchor(draft_proof(blk, 3), txid_s, K, None)[0]
    issued = issue(wtxid_s) if patched_ok else set()
    fix = verify_fix(fix_receipt(blk, 3), wtxid_s, K, None)
    fix_issued = issue(wtxid_s) if fix[0] else set()
    sh, fh = anchor_keypath(b'hedged-nonce-honest')
    blk_h = build_block([filler_tx(6000), (sh, fh), filler_tx(6001)], 910001)
    wh = D.dsha(fh)
    draft_h = D.verify_anchor(draft_proof(blk_h, 2), wh, K, None)
    fix_h = verify_fix(fix_receipt(blk_h, 2), wh, K, None)
    issued_h = issue(wh) if fix_h[0] and signer_policy_keypath(fh) else set()
    return dict(
        txid_equal=s_sig == s_mal, wtxid_equal=wtxid_s == wtxid_m,
        txid_patch_accepts=bool(patched_ok), txid_patch_issued=len(issued),
        txid_patch_restore_found=restore_scan([blk], issued),
        fix_verdict=list(fix), fix_issued=len(fix_issued),
        fix_restore_found=restore_scan([blk], fix_issued),
        keypath_policy_rejects_p2wsh_anchor=not signer_policy_keypath(f_sig),
        honest_draft_verdict=list(draft_h), honest_fix_verdict=list(fix_h),
        honest_issued=len(issued_h), honest_restore_found=restore_scan([blk_h], issued_h))


def commitment_rule():
    sa, fa = anchor_keypath(b'commit-rule')
    fake_w = hashlib.sha256(b'fake-anchor-wtxid').digest()
    blk = build_block([(sa, fa), filler_tx(7000)], 920000, fake=(1, fake_w))
    rf = fix_receipt(blk, 1, blk['fake_leaves'])
    rh = fix_receipt(blk, 1)
    w = D.dsha(fa)
    return dict(first_match_accepts_fake=list(verify_fix(rf, fake_w, K, None, 'first')),
                last_match_accepts_fake=list(verify_fix(rf, fake_w, K, None, 'last')),
                last_match_accepts_honest=list(verify_fix(rh, w, K, None, 'last')),
                first_match_accepts_honest=list(verify_fix(rh, w, K, None, 'first')))


def floor_decay():
    w_floor = 2 ** 256 / (D.FLOOR + 1)
    w_ckpt = 2 ** 256 / (D.T_CKPT + 1)
    ratio = w_floor / w_ckpt
    table = []
    for k in (K, K_FIX):
        for g in (1, 1.5, 2, 5, 10):
            table.append(dict(K=k, difficulty_growth_since_ckpt=g,
                              forge_cost_current_blocks=round((k + 1) * ratio / g, 4),
                              header_bytes=80 * (k + 1), honest_wait_blocks=k))
    return dict(floor_bits=round(math.log2(w_floor), 3), ckpt_bits=round(math.log2(w_ckpt), 3),
                floor_over_ckpt_work=round(ratio, 6), table=table)


def z3_checks():
    def solve(*cs_):
        s = z3.Solver()
        s.set('timeout', 20000)
        s.add(*cs_)
        return str(s.check())
    B = z3.Real('B')
    return {
        'k6_g1_forge_below_1_block': solve(B > 0, B <= 1, 4 * B >= 7),
        'k6_g5_forge_below_1_block': solve(B > 0, B <= 1, 20 * B >= 7),
        'k143_g5_forge_below_7_blocks': solve(B > 0, B <= 7, 20 * B >= 144),
        'k143_g10_forge_below_7_blocks': solve(B > 0, B <= 7, 40 * B >= 144),
    }


Z3_EXPECTED = {
    'k6_g1_forge_below_1_block': 'unsat',
    'k6_g5_forge_below_1_block': 'sat',
    'k143_g5_forge_below_7_blocks': 'unsat',
    'k143_g10_forge_below_7_blocks': 'sat',
}


def main():
    log('position sweep')
    tot, rows = position_sweep()
    log('malleation')
    M = malleation()
    log('commitment rule')
    C = commitment_rule()
    log('floor decay')
    F = floor_decay()
    log('z3')
    Z = z3_checks()

    def cost(k, g):
        return [t['forge_cost_current_blocks'] for t in F['table']
                if t['K'] == k and t['difficulty_growth_since_ckpt'] == g][0]

    checks = dict(
        f1a_draft_rejects_every_real_anchor=tot['positions'] == 29 and tot['draft_wtxid'] == 0,
        f1a_txid_patch_accepts_every_anchor=tot['draft_txid'] == 29,
        fix_accepts_every_anchor=tot['fix_wtxid'] == 29 and tot['fix_wrong'] == 0 and tot['fix_txid_leaf'] == 0,
        f1a_malleation_strands=(M['txid_equal'] and not M['wtxid_equal'] and M['txid_patch_accepts']
                                and M['txid_patch_issued'] == 4 and M['txid_patch_restore_found'] == 0),
        fix_malleation_safe=(M['fix_verdict'] == [False, 'wtxid_merkle'] and M['fix_issued'] == 0
                             and M['keypath_policy_rejects_p2wsh_anchor']),
        honest_liveness=(M['honest_draft_verdict'] == [False, 'merkle'] and M['honest_fix_verdict'] == [True, 'ok']
                         and M['honest_issued'] == 4 and M['honest_restore_found'] == 4),
        f1b_first_match=(C['first_match_accepts_fake'] == [True, 'ok']
                         and C['last_match_accepts_fake'] == [False, 'wtxid_merkle']
                         and C['last_match_accepts_honest'] == [True, 'ok']
                         and C['first_match_accepts_honest'] == [False, 'wtxid_merkle']),
        f2_floor_decay=(1.7 < cost(K, 1) < 1.8 and cost(K, 5) < 1.0
                        and cost(K_FIX, 5) > 7.0 and cost(K_FIX, 10) < 7.0),
        z3=all(Z.get(k) == v for k, v in Z3_EXPECTED.items()))
    status = 'PASS' if all(checks.values()) else 'FAIL'
    if status == 'PASS':
        verdict = ('VETO: R8.6.1 verify_anchor rejects %d/%d real SegWit anchors (header root commits txids); '
                   'txid patch strands %d/4 coins after witness malleation; first-match commitment accepts a fake root; '
                   '7 floor headers cost %.2f current blocks at 5x difficulty growth. Fix R8.6.2 restores %d/%d, strands 0.'
                   % (tot['positions'] - tot['draft_wtxid'], tot['positions'], 4 - M['txid_patch_restore_found'],
                      cost(K, 5), tot['fix_wtxid'], tot['positions']))
    else:
        verdict = 'NOT REPRODUCED: see checks'
    out = dict(status=status, verdict=verdict, checks=checks, target=os.path.relpath(DRAFT, ROOT),
               position_sweep=tot, receipt_rows=rows, malleation=M, commitment_rule=C, floor=F,
               z3=Z, z3_expected=Z3_EXPECTED, consensus_bytes=0, weight_units=0,
               scope='BIP-144 serialized txs with placeholder signatures; regtest-difficulty headers; restore scan uses the draft ots_spk/MARKER.')
    print(json.dumps(out, indent=1, sort_keys=True))
    print('%s: %s' % (status, verdict))
    log('done')
    sys.exit(0 if status == 'PASS' else 1)


if __name__ == '__main__':
    main()
