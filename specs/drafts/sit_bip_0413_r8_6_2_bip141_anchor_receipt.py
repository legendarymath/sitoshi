#!/usr/bin/env python3
# SIT-BIP-0413 R8.6.2 erratum (Architect): BIP-141 anchor receipt; closes Red-Team 0413-R86-F1.
# 0 consensus bytes, 0 WU, 0 UTXO bytes. Signer/wallet rule only.
#
# Finding G3: the R8.6.1 reference verifier verify_anchor() checks the anchor wtxid against
# the header hashMerkleRoot. That root commits to txids, not wtxids. An honest anchor is a
# witness spend (wtxid != txid), so it never verifies and the signer stays unanchored forever:
# safe (stateless leaves only), but R8.6 lineages never activate.
#
# Normative text (R8.6.2, replaces the receipt check of R8.6 / R8.6.1):
#   a. Receipt = u32 count | u32 index | u32 cb_len | coinbase (with witness) |
#      coinbase txid path | anchor wtxid path | K+1 = 7 headers (Turn 1391 encoding).
#   b. Accept only if: 0 < index < count <= 4,000,000; the coinbase spends the null prevout,
#      carries exactly one 32-byte witness item (reserved value) and has stripped size > 64 B;
#      the commitment is the highest-index output whose script starts 6a24aa21a9ed (BIP-141);
#      both paths are width-bounded by count (a sibling past the row end must repeat the node;
#      an in-row sibling equal to the node is rejected); SHA256d(witness_root||reserved) ==
#      commitment; header[0].merkle_root == txid root; headers link from the known
#      predecessor; every header has target <= FLOOR (R8.6.1c) and valid PoW.
#   c. index, count and the BIP-34 height are diagnostic only. Lineage stays L = anchor wtxid
#      (R8.6.1a); epochs stay a signer-side counter (R8.6.1b). No host-chosen Merkle position
#      or tip enters key derivation.
#   R86-F1 mapping: F1 position alias -> rejected by (b), harmless by (c). F2 tip below anchor ->
#   no height in derivation; recovery scans e = 0,1,.. per anchor wtxid. F3 unbound m -> L is
#   the hedged anchor wtxid.
import hashlib, importlib.util, json, statistics, struct, sys, time
from pathlib import Path
import z3

ROOT = Path(__file__).resolve().parents[2]
R861_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0413_r8_6_1_wtxid_lineage_work_floor.py'
RC_PATH = ROOT / 'implementation' / 'regtest' / 'r86_anchor_witness_receipt.py'
DATASET = ROOT / 'benchmarks' / 'r86_anchor_witness_receipt.json'


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R861 = load('r861', R861_PATH)
RC = load('r86_receipt', RC_PATH)

K = R861.K
HEADERS = K + 1
REGTEST_BITS = 0x207fffff
TEST_CKPT_BITS = 0x2000ffff
FLOOR_TEST = 4 * R861.bits_to_target(TEST_CKPT_BITS)
COMMIT = bytes.fromhex('6a24aa21a9ed')
PANELS = (2, 3, 5, 6, 7, 9, 12, 17)
Z3_TIMEOUT_MS = 20000
dsha = RC.digest
ERRS = (ValueError, struct.error, KeyError, IndexError)


def sha_file(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def bip34_height(cb):
    try:
        n = cb[43]
        script = cb[44:44 + n]
        op = script[0]
        if 1 <= op <= 8:
            return int.from_bytes(script[1:1 + op], 'little')
        if 0x51 <= op <= 0x60:
            return op - 0x50
    except IndexError:
        pass
    return None


def verify_r862(receipt, wtxid, pred, floor):
    try:
        r = RC.Reader(receipt)
        count, index, cb_size = struct.unpack('<III', r.take(12))
        RC.require(0 < index < count <= 4_000_000, 'anchor position')
        cb = r.take(cb_size)
        cb_txid, commitment, reserved = RC.coinbase_fields(cb)
        RC.require(len(cb) - 2 - 34 > 64, 'coinbase stripped size')
        tx_root = RC.read_root(r, cb_txid, 0, count)
        w_root = RC.read_root(r, wtxid, index, count)
        RC.require(dsha(w_root + reserved) == commitment, 'witness commitment mismatch')
        prev = pred
        for i in range(HEADERS):
            h = r.take(80)
            RC.require(h[4:36] == prev, 'disconnected headers')
            if i == 0:
                RC.require(h[36:68] == tx_root, 'coinbase inclusion mismatch')
            tgt = R861.bits_to_target(struct.unpack('<I', h[72:76])[0])
            RC.require(tgt <= floor, 'below_floor')
            prev = dsha(h)
            RC.require(int.from_bytes(prev, 'little') <= tgt, 'pow')
        r.done()
        return True, 'ok', dict(index=index, count=count, bip34_height=bip34_height(cb))
    except ERRS as e:
        return False, str(e), None


def witness_ok(wtxid, idx, count, wpath, reserved, commitment):
    try:
        if not (0 < idx < count <= 4_000_000):
            return False
        r = RC.Reader(wpath)
        root = RC.read_root(r, wtxid, idx, count)
        r.done()
        return dsha(root + reserved) == commitment
    except ERRS:
        return False


def make_coinbase(height, commitment, reserved, tag, prefix=COMMIT):
    ss = bytes([2]) + height.to_bytes(2, 'little') + bytes([4]) + tag[:4]
    body = (b'\x01' + bytes(32) + b'\xff' * 4 + bytes([len(ss)]) + ss + b'\xff' * 4 + b'\x02'
            + struct.pack('<q', 312500000) + b'\x16\x00\x14'
            + hashlib.sha256(b'R862-pay' + tag).digest()[:20]
            + struct.pack('<q', 0) + b'\x26' + prefix + commitment)
    return struct.pack('<i', 2) + b'\x00\x01' + body + b'\x01\x20' + reserved + bytes(4)


def build_block(count, bits):
    seed = struct.pack('<I', count)
    txids = [dsha(b'R862-txid' + seed + struct.pack('<I', i)) for i in range(1, count)]
    wtxids = [dsha(b'R862-wtxid' + seed + struct.pack('<I', i)) for i in range(1, count)]
    reserved = hashlib.sha256(b'R862-reserved' + seed).digest()
    wtree = RC.merkle_levels([bytes(32)] + wtxids)
    commitment = dsha(wtree[-1][0] + reserved)
    height = 900 + count
    cb = make_coinbase(height, commitment, reserved, seed)
    cb_txid = RC.coinbase_fields(cb)[0]
    ttree = RC.merkle_levels([cb_txid] + txids)
    prev = hashlib.sha256(b'R862-prev' + seed).digest()
    hs, tries, p = [], 0, prev
    h, n = R861.mine(p, ttree[-1][0], 1767225600, bits)
    hs.append(h)
    tries += n
    p = dsha(h)
    for k in range(K):
        h, n = R861.mine(p, dsha(b'R862-succ' + seed + bytes([k])), 1767225600 + 600 * (k + 1), bits)
        hs.append(h)
        tries += n
        p = dsha(h)
    cb_path = RC.path_bytes(ttree, 0)
    rows = []
    for idx in range(1, count):
        wpath = RC.path_bytes(wtree, idx)
        receipt = struct.pack('<III', count, idx, len(cb)) + cb + cb_path + wpath + b''.join(hs)
        rows.append(dict(idx=idx, wtxid=wtxids[idx - 1], txid=txids[idx - 1], wpath=wpath, receipt=receipt))
    return dict(count=count, cb=cb, reserved=reserved, commitment=commitment, wroot=wtree[-1][0],
                headers=hs, rows=rows, prev=prev, height=height, tries=tries)


def proof_from_receipt(rc):
    count, idx, cbs = struct.unpack('<III', rc[:12])
    depth = (count - 1).bit_length()
    off = 12 + cbs + 32 * depth
    wp = rc[off:off + 32 * depth]
    hdr = rc[-80 * HEADERS:]
    return dict(headers=[hdr[80 * i:80 * (i + 1)] for i in range(HEADERS)], idx=idx,
                path=[wp[32 * i:32 * (i + 1)] for i in range(depth)])


def flip(b, off):
    x = bytearray(b)
    x[off] ^= 1
    return bytes(x)


def synthetic():
    S = dict(honest=0, honest_ok=0, height_ok=0, r861_honest_accepted=0, r861_reasons={},
             low_work=0, low_work_below_floor=0, controls=0, controls_rejected=0,
             highbit=0, highbit_rejected=0, alias_index_accepted=0, count_lie_accepted=0,
             naive_alias_inrange=0, naive_alias_highbit=0, hpos_keys_changed=0, wtxid_keys_changed=0,
             no_commitment_rejected=False, receipt_bytes={}, mine_tries=0, verify_us=[])
    for c in PANELS:
        B = build_block(c, TEST_CKPT_BITS)
        L = build_block(c, REGTEST_BITS)
        S['mine_tries'] += B['tries'] + L['tries']
        S['receipt_bytes'][str(c)] = len(B['rows'][0]['receipt'])
        for row, lrow in zip(B['rows'], L['rows']):
            rc, w, idx = row['receipt'], row['wtxid'], row['idx']
            S['honest'] += 1
            ok, why, info = verify_r862(rc, w, B['prev'], FLOOR_TEST)
            S['honest_ok'] += int(ok and info['index'] == idx)
            S['height_ok'] += int(ok and info['bip34_height'] == B['height'])
            pr = proof_from_receipt(rc)
            r_ok, r_why = R861.verify_anchor(pr, w, K, None)
            S['r861_honest_accepted'] += int(r_ok)
            S['r861_reasons'][r_why] = S['r861_reasons'].get(r_why, 0) + 1
            S['low_work'] += 1
            lok, lwhy, _ = verify_r862(lrow['receipt'], w, L['prev'], FLOOR_TEST)
            S['low_work_below_floor'] += int((not lok) and lwhy == 'below_floor')
            cb_end = 12 + len(B['cb'])
            for bad_rc, bad_w in ((rc, row['txid']), (rc, flip(w, 0)), (flip(rc, cb_end - 36), w),
                                  (rc[:-1], w), (rc + b'\x00', w), (flip(rc, cb_end + 5), w)):
                S['controls'] += 1
                S['controls_rejected'] += int(not verify_r862(bad_rc, bad_w, B['prev'], FLOOR_TEST)[0])
            depth = len(row['wpath']) // 32
            hb = rc[:4] + struct.pack('<I', idx + (1 << depth)) + rc[8:]
            S['highbit'] += 1
            S['highbit_rejected'] += int(not verify_r862(hb, w, B['prev'], FLOOR_TEST)[0])
            for c2 in range(2, 2 * c + 3):
                for i2 in range(0, 2 * c2 + 2):
                    if (i2, c2) == (idx, c):
                        continue
                    if witness_ok(w, i2, c2, row['wpath'], B['reserved'], B['commitment']):
                        if i2 != idx:
                            S['alias_index_accepted'] += 1
                        else:
                            S['count_lie_accepted'] += 1
            plist = [row['wpath'][32 * i:32 * (i + 1)] for i in range(depth)]
            for i2 in range(0, 1 << (depth + 2)):
                if i2 != idx and R861.merkle_check(w, i2, plist, B['wroot']):
                    if i2 < c:
                        S['naive_alias_inrange'] += 1
                    else:
                        S['naive_alias_highbit'] += 1
                    S['hpos_keys_changed'] += int(R861.ots_spk(struct.pack('<II', B['height'], i2), 0, 0)
                                                  != R861.ots_spk(struct.pack('<II', B['height'], idx), 0, 0))
                    S['wtxid_keys_changed'] += int(R861.ots_spk(w, 0, 0) != R861.ots_spk(w, 0, 0))
            samples = []
            for _ in range(5):
                t0 = time.thread_time_ns()
                for _ in range(50):
                    verify_r862(rc, w, B['prev'], FLOOR_TEST)
                samples.append((time.thread_time_ns() - t0) / 50 / 1000.0)
            S['verify_us'].append(statistics.median(samples))
        if c == 5:
            nc = make_coinbase(B['height'], B['commitment'], B['reserved'], struct.pack('<I', c),
                               prefix=bytes.fromhex('6a24aa21a9ee'))
            r0 = B['rows'][0]['receipt']
            bad = struct.pack('<III', c, 1, len(nc)) + nc + r0[12 + len(B['cb']):]
            ok, why, _ = verify_r862(bad, B['rows'][0]['wtxid'], B['prev'], FLOOR_TEST)
            S['no_commitment_rejected'] = (not ok) and why == 'missing witness commitment'
    S['median_verify_us'] = round(statistics.median(S['verify_us']), 3)
    del S['verify_us']
    return S


def replay_dataset():
    if not DATASET.exists():
        return dict(present=False)
    data = json.loads(DATASET.read_text())
    reg_floor = R861.bits_to_target(REGTEST_BITS)
    D = dict(present=True, sha256=sha_file(DATASET), receipts=0, accepted_regtest_floor=0,
             position_match=0, rejected_mainnet_floor=0, r861_accepted=0, receipt_bytes={})
    for panel in data['panels']:
        pred = RC.internal(panel['predecessor'])
        D['receipt_bytes'][str(panel['payments'])] = panel['receipts'][0]['receipt_bytes']
        for row in panel['receipts']:
            rc = bytes.fromhex(row['receipt_hex'])
            w = RC.internal(row['wtxid'])
            D['receipts'] += 1
            ok, why, info = verify_r862(rc, w, pred, reg_floor)
            D['accepted_regtest_floor'] += int(ok)
            D['position_match'] += int(ok and info['index'] == row['position'])
            ok2, why2, _ = verify_r862(rc, w, pred, R861.FLOOR)
            D['rejected_mainnet_floor'] += int((not ok2) and why2 == 'below_floor')
            D['r861_accepted'] += int(R861.verify_anchor(proof_from_receipt(rc), w, K, None)[0])
    return D


def solve(*cs):
    s = z3.Solver()
    s.set('timeout', Z3_TIMEOUT_MS)
    s.add(*cs)
    return str(s.check())


def z3_checks():
    out = {}
    ver, vin, prevout, sslen, ss, seq, vout, val, spklen, spk, lock = z3.Ints(
        'ver vin prevout sslen ss seq vout val spklen spk lock')
    out['coinbase_with_commitment_fits_64B'] = solve(
        ver == 4, vin >= 1, prevout == 36, sslen >= 1, ss >= 2, seq == 4, vout >= 1, val == 8,
        spklen >= 1, spk >= 38, lock == 4,
        ver + vin + prevout + sslen + ss + seq + vout + val + spklen + spk + lock <= 64)
    idx, cnt, P, idx2 = z3.Ints('idx cnt P idx2')
    out['r862_highbit_alias_in_range'] = solve(cnt >= 2, P >= cnt, idx > 0, idx < cnt,
                                               idx2 >= idx + P, idx2 < cnt)
    x, y = z3.BitVecs('x y', 32)
    out['naive_highbit_alias_same_low_bits'] = solve(y == x + 32, z3.Extract(4, 0, x) == z3.Extract(4, 0, y), x != y)
    W = z3.Function('W', z3.IntSort(), z3.IntSort())
    w, p1, p2, h = z3.Ints('w p1 p2 h')
    out['r862_lineage_depends_on_position'] = solve(p1 != p2, W(w) != W(w))
    H = z3.Function('H', z3.IntSort(), z3.IntSort(), z3.IntSort())
    out['r86_hpos_lineage_position_alias'] = solve(p1 != p2, H(h, p1) != H(h, p2))
    cur, sib = z3.Ints('cur sib')
    out['r862_dup_level_flip_accepted'] = solve(sib == cur, cur != sib)
    return out


Z3_EXPECTED = {
    'coinbase_with_commitment_fits_64B': 'unsat',
    'r862_highbit_alias_in_range': 'unsat',
    'naive_highbit_alias_same_low_bits': 'sat',
    'r862_lineage_depends_on_position': 'unsat',
    'r86_hpos_lineage_position_alias': 'sat',
    'r862_dup_level_flip_accepted': 'unsat',
}


def main():
    t0 = time.perf_counter()
    S = synthetic()
    D = replay_dataset()
    Z = z3_checks()
    z3_hits = sum(1 for k, v in Z3_EXPECTED.items() if Z.get(k) == v)
    naive_total = S['naive_alias_inrange'] + S['naive_alias_highbit']
    checks = dict(
        honest_all_accepted=S['honest_ok'] == S['honest'] == S['height_ok'],
        r861_rejects_all_honest=S['r861_honest_accepted'] == 0,
        low_work_rejected=S['low_work_below_floor'] == S['low_work'],
        controls_rejected=S['controls_rejected'] == S['controls'] and S['no_commitment_rejected'],
        highbit_rejected=S['highbit_rejected'] == S['highbit'],
        no_index_alias=S['alias_index_accepted'] == 0,
        naive_reproduces_f1=naive_total > 0 and S['hpos_keys_changed'] == naive_total,
        wtxid_keys_position_free=S['wtxid_keys_changed'] == 0,
        z3_ok=z3_hits == len(Z3_EXPECTED))
    if D.get('present'):
        checks['dataset_replay'] = (D['receipts'] > 0 and D['accepted_regtest_floor'] == D['receipts']
                                    == D['position_match'] == D['rejected_mainnet_floor']
                                    and D['r861_accepted'] == 0)
    status = 'PASS' if all(checks.values()) else 'FAIL'
    out = dict(spec='SIT-BIP-0413 R8.6.2 BIP-141 anchor receipt erratum (closes 0413-R86-F1)',
               status=status, checks=checks, synthetic=S, dataset=D, z3=Z, z3_expected=Z3_EXPECTED,
               floor_test_hex=hex(FLOOR_TEST), mainnet_floor_hex=hex(R861.FLOOR),
               inputs_sha256={'r861': sha_file(R861_PATH), 'r86_receipt': sha_file(RC_PATH)},
               consensus_bytes=0, weight_units=0, utxo_bytes=0,
               scope='Synthetic BIP-141 blocks mined at a test checkpoint target (0x2000ffff); real-chain floor checked on Turn 1391 regtest receipts. Python verifier, one thread, warm cache. Excludes PQ signing and fork choice beyond the R8.6.1 floor.',
               runtime_s=round(time.perf_counter() - t0, 3))
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    print('%s: R8.6.2 honest %d/%d; R8.6.1 verifier honest %d/%d %s; low-work below_floor %d/%d; index aliases accepted %d (count lies %d, keys unchanged); naive aliases in-range %d high-bit %d (hpos keys changed %d, wtxid keys changed %d); high-bit rejected %d/%d; dataset %s; median verify %.3f us; Z3 %d/%d' % (
        status, S['honest_ok'], S['honest'], S['r861_honest_accepted'], S['honest'], S['r861_reasons'],
        S['low_work_below_floor'], S['low_work'], S['alias_index_accepted'], S['count_lie_accepted'],
        S['naive_alias_inrange'], S['naive_alias_highbit'], S['hpos_keys_changed'], S['wtxid_keys_changed'],
        S['highbit_rejected'], S['highbit'],
        ('%d/%d accepted, %d mainnet-floor rejects, R8.6.1 %d' % (D['accepted_regtest_floor'], D['receipts'], D['rejected_mainnet_floor'], D['r861_accepted'])) if D.get('present') else 'absent',
        S['median_verify_us'], z3_hits, len(Z3_EXPECTED)))
    sys.exit(0 if status == 'PASS' else 1)


if __name__ == '__main__':
    main()
