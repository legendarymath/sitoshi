#!/usr/bin/env python3
# SIT-BIP-0413 R8.8 (resubmission) -- one work-sum header rule for anchor AND funding receipts.
#
# Signer rules only: 0 consensus bytes, 0 WU.
#  (a) header_chain(): 7 <= n <= 160 headers, each target <= FLOOR (= 4*T_ckpt on mainnet),
#      linked, valid PoW, and sum(work) >= 36 * work(T_ckpt).  Anchor receipts (R8.6.2 BIP-141
#      wire) and funding receipts (R8.7 txid wire) both call this one function.
#  (b) Anchors: P2TR key-path spend with exactly one 64-byte witness item; L = own anchor wtxid.
#  (c) F advances (R8.7.2, Red-Team Turn 1420) only if e < next_unopened, the matched output is
#      the R8.6.1 HMAC(K_OTS) epoch program (never computable from L alone), and its value is
#      >= 330 sat.  The seed-only restore scan uses the same funded predicate, GAP = 3.
# Closes 0413-R862-F1 (phantom anchor), 0413-R87-F1 (phantom funding), 0413-R87-F2 (unopened /
# sub-dust funding).  Residual: forging a receipt costs 36 checkpoint blocks, i.e. 3.6 current blocks
# at 10x growth over the firmware checkpoint; a funding reorg deeper than the receipt is out of scope.
import hashlib, hmac, importlib.util, json, random, statistics, struct, sys, time
from pathlib import Path
import z3

T0 = time.perf_counter()
ROOT = Path(__file__).resolve().parents[2]


def log(m):
    print('[r8.8 %6.2fs] %s' % (time.perf_counter() - T0, m), file=sys.stderr, flush=True)


def load(name, rel):
    spec = importlib.util.spec_from_file_location(name, str(ROOT / rel))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import')
RT = load('rt_r862f1_for_r88', 'implementation/redteam/sit_bip_0413_r862_f1_phantom_anchor_worksum_audit.py')
D87 = load('r87_for_r88', 'specs/drafts/sit_bip_0413_r8_7_funded_epoch_gap_cap.py')
F2 = load('rt_r87f2_for_r88', 'implementation/redteam/sit_bip_0413_r87_f2_unopened_epoch_funding_audit.py')
R862, RC, D, A = RT.R862, RT.RC, RT.D, RT.A
dsha = D87.sha256d
work = RT.work
FLOOR_T, W_REQ_T, FLOOR_BITS_T = RT.FLOOR_T, RT.W_REQ_T, RT.FLOOR_BITS_T
MIN_H, MAX_H, GAP, DUST = 7, 160, 3, 330
GROWTH = RT.GROWTH_BITS_T
EASY_BITS = 0x207fffff
K_OTS = hashlib.sha256(b'sit-0413-r88-fixture-seed').digest()
assert RT.MIN_HEADERS == MIN_H and RT.MAX_HEADERS == MAX_H and RT.WORK_BLOCKS == 36


def hmac_spk(L, e):
    sec = hmac.new(K_OTS, b'SIT0413/E|' + L + b'|' + struct.pack('<Q', e), hashlib.sha256).digest()
    return bytes([0x52, 0x20]) + hashlib.sha256(b'SIT0413/spk' + sec + bytes([0])).digest()


# ---------------- (a) the single shared header rule ----------------
def header_chain(hd, pred, first_root, incl_reason, floor, w_req):
    prev, total = pred, 0
    for i, h in enumerate(hd):
        if (i > 0 or pred is not None) and h[4:36] != prev:
            return False, 'disconnected headers', None
        if i == 0 and h[36:68] != first_root:
            return False, incl_reason, None
        bits = struct.unpack('<I', h[72:76])[0]
        tgt = D.bits_to_target(bits)
        if (bits & 0x00800000) or not (0 < tgt <= floor):
            return False, 'below_floor', None
        prev = dsha(h)
        if int.from_bytes(prev, 'little') > tgt:
            return False, 'pow', None
        total += work(tgt)
    if total < w_req:
        return False, 'insufficient_work', None
    return True, 'ok', total


# ---------------- anchor receipt (R8.6.2 wire) ----------------
def verify_anchor_r88(rc, wtxid, pred, floor=FLOOR_T, w_req=W_REQ_T):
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
        RC.require(rest % 80 == 0 and MIN_H <= n <= MAX_H, 'header count')
        hd = [r.take(80) for _ in range(n)]
        r.done()
        ok, why, _ = header_chain(hd, pred, tx_root, 'coinbase inclusion mismatch', floor, w_req)
        RC.require(ok, why)
        return True, 'ok', n
    except R862.ERRS as e:
        return False, str(e), None


# ---------------- funding receipt (R8.7 txid wire) + R8.7.2 ----------------
def verify_funding_r88(rb, L, e, nxt, floor=FLOOR_T, w_req=W_REQ_T):
    if not (0 <= e < nxt):
        return False, 'unopened_epoch'
    try:
        tx, idx, path, hd = D87.parse_receipt(rb)
    except Exception:
        return False, 'parse'
    if len(tx) <= 64:
        return False, 'short_tx'
    try:
        outs = D87.parse_outputs(tx)
    except Exception:
        return False, 'tx_parse'
    vals = [v for v, s in outs if s == hmac_spk(L, e)]
    if not vals:
        return False, 'no_epoch_output'
    if max(vals) < DUST:
        return False, 'below_dust'
    root, rest = D87.fold(dsha(tx), idx, path)
    if rest != 0:
        return False, 'index_range'
    if not (MIN_H <= len(hd) <= MAX_H):
        return False, 'header count'
    try:
        ok, why, _ = header_chain(hd, None, root, 'merkle', floor, w_req)
    except Exception:
        return False, 'header_parse'
    return ok, why


def n_honest(bits):
    return max(MIN_H, -(-W_REQ_T // work(D.bits_to_target(bits))))


def fund_block(tag, outs, bits_list):
    rng = random.Random(tag)
    ins = [(rng.randbytes(32) + struct.pack('<I', 0), b'', 0xfffffffd)]
    stripped, full = D87.ser_tx(ins, outs, [[rng.randbytes(64)]])
    leaves = ([hashlib.sha256(b'r88-cb' + tag).digest()]
              + [hashlib.sha256(b'r88-fill' + tag + bytes([i])).digest() for i in range(2)] + [dsha(stripped)])
    idx = len(leaves) - 1
    lv = D87.merkle_levels(leaves)
    prev, hd, tries = hashlib.sha256(b'r88-pred' + tag).digest(), [], 0
    for k, bits in enumerate(bits_list):
        root = lv[-1][0] if k == 0 else hashlib.sha256(b'r88-succ' + tag + struct.pack('<I', k)).digest()
        h, n = D.mine(prev, root, 1767225600 + 600 * k, bits)
        hd.append(h)
        tries += n
        prev = dsha(h)
    rb = D87.ser_receipt(stripped, idx, D87.merkle_path(lv, idx), hd)
    return dict(rb=rb, tx=stripped, idx=idx, path=D87.merkle_path(lv, idx), hd=hd, lv=lv, tries=tries)


def pay_outs(spk, value, tag):
    return [(value, spk), (5000, bytes([0x51, 0x20]) + hashlib.sha256(b'r88-chg' + tag).digest())]


# ---------------- anchor differential vs Red-Team verify_r863 ----------------
def safe(f, *a):
    try:
        r = f(*a)
        return [r[0], r[1]]
    except Exception as ex:
        return [False, 'exc:' + type(ex).__name__]


def anchor_diff():
    s, f = A.anchor_keypath(b'r88-anchor')
    w, t = dsha(f), dsha(s)
    fills = [A.filler_tx(9400 + i) for i in range(3)]
    txids = [dsha(fills[0][0]), t, dsha(fills[1][0]), dsha(fills[2][0])]
    wtxids = [dsha(fills[0][1]), w, dsha(fills[1][1]), dsha(fills[2][1])]
    cases, honest = [], {}
    for g, bits in GROWTH.items():
        pred = hashlib.sha256(b'r88-apred' + bytes([g])).digest()
        blk = RT.build(pred, txids, wtxids, [bits] * n_honest(bits), b'r88-a' + bytes([g]))
        rc = RT.receipt(blk, 2)
        honest[str(g)] = dict(headers=n_honest(bits), bytes=len(rc), r88=safe(verify_anchor_r88, rc, w, pred))
        cases += [('honest_g%d' % g, rc, w, pred), ('short_g%d' % g, rc[:-80], w, pred),
                  ('wrong_pred_g%d' % g, rc, w, hashlib.sha256(b'other').digest())]
    pred = hashlib.sha256(b'r88-phantom-pred').digest()
    p7 = RT.receipt(RT.build(pred, [t], [w], [FLOOR_BITS_T] * 7, b'r88-p7'), 1)
    n_att = -(-W_REQ_T // work(FLOOR_T))
    pn = RT.receipt(RT.build(pred, [t], [w], [FLOOR_BITS_T] * n_att, b'r88-pn'), 1)
    cases += [('phantom7', p7, w, pred), ('phantomN', pn, w, pred)]
    rng = random.Random(0x4130888)
    g5 = [c for c in cases if c[0] == 'honest_g5'][0]
    for i in range(400):
        b = bytearray(g5[1])
        b[rng.randrange(len(b))] ^= rng.randrange(1, 256)
        cases.append(('mut%d' % i, bytes(b), w, g5[3]))
    dis, named = [], {}
    for name, rc, ww, pp in cases:
        a_ = safe(verify_anchor_r88, rc, ww, pp)
        b_ = safe(RT.verify_r863, rc, ww, pp, FLOOR_T, W_REQ_T)
        if a_ != b_:
            dis.append([name, a_, b_])
        if not name.startswith('mut'):
            named[name] = a_
    mut_acc = sum(1 for n, rc, ww, pp in cases if n.startswith('mut') and safe(verify_anchor_r88, rc, ww, pp)[0])
    pol = dict(keypath=A.signer_policy_keypath(f),
               p2wsh=A.signer_policy_keypath(A.anchor_p2wsh(b'r88', bytes([1]))[1]))
    return dict(n_cases=len(cases), disagreements=dis[:5], n_disagree=len(dis), named=named,
                honest=honest, mutants_accepted=mut_acc, n_att_floor=n_att, policy=pol)


# ---------------- funding receipts: honest table, forged classes, signer replay ----------------
EXPECT = {'unopened_dust': 'unopened_epoch', 'public_formula': 'no_epoch_output', 'zero_value': 'below_dust',
          'dust_329': 'below_dust', 'phantom7': 'insufficient_work', 'wrong_epoch': 'no_epoch_output',
          'fabricated': 'merkle', 'spliced': 'disconnected headers', 'short_chain': 'insufficient_work',
          'easy_target': 'below_floor', 'too_many': 'header count', 'inner_node_64': 'short_tx',
          'trailing_byte': 'parse'}


class Signer:
    def __init__(self, L):
        self.L, self.F, self.nxt, self.stateless, self.log = L, -1, 0, 0, []

    def open(self):
        if self.nxt - self.F <= GAP:
            self.nxt += 1
            return self.nxt - 1
        self.stateless += 1
        return None

    def receipt(self, rb, e):
        ok, why = verify_funding_r88(rb, self.L, e, self.nxt)
        if ok:
            self.F = max(self.F, e)
        self.log.append([e, ok, why, self.F])
        return ok, why


def funding():
    s_, f_ = A.anchor_keypath(b'r88-lineage')
    L = dsha(f_)
    g5 = GROWTH[5]
    table, times = {}, []
    for g, bits in GROWTH.items():
        blk = fund_block(b'r88-tab' + bytes([g]), pay_outs(hmac_spk(L, 0), 100000, b'tab'), [bits] * n_honest(bits))
        ok = verify_funding_r88(blk['rb'], L, 0, 1)
        sm = []
        for _ in range(7):
            t1 = time.thread_time_ns()
            for _ in range(20):
                verify_funding_r88(blk['rb'], L, 0, 1)
            sm.append((time.thread_time_ns() - t1) / 20 / 1000.0)
        table[str(g)] = dict(headers=len(blk['hd']), receipt_bytes=len(blk['rb']), accepted=list(ok),
                             r87_k143_bytes=len(blk['rb']) + 80 * (144 - len(blk['hd'])),
                             median_verify_us=round(statistics.median(sm), 3))
    sg = Signer(L)
    ledger = []

    def honest_pay(e, v, tag, bits=g5):
        blk = fund_block(tag, pay_outs(hmac_spk(L, e), v, tag), [bits] * n_honest(bits))
        ledger.append((hmac_spk(L, e), v))
        return blk

    e0 = sg.open()
    b0 = honest_pay(e0, 100000, b'r88-p0')
    r0 = sg.receipt(b0['rb'], e0)
    for _ in range(GAP):
        sg.open()
    blocked = sg.open() is None
    # forged / adversarial funding objects aimed at moving F past the unpaid run 1..3
    b3 = fund_block(b'r88-e3-g1', pay_outs(hmac_spk(L, 3), 100000, b'e3'), [GROWTH[1]] * n_honest(GROWTH[1]))
    forged = {}
    forged['unopened_dust'] = (fund_block(b'r88-un', [(DUST, D87.ots_spk(L, 10))], [g5] * 8)['rb'], 10)
    ledger.append((D87.ots_spk(L, 10), DUST))
    forged['public_formula'] = (fund_block(b'r88-pub', [(DUST, D87.ots_spk(L, 3))], [g5] * 8)['rb'], 3)
    forged['zero_value'] = (fund_block(b'r88-zero', pay_outs(hmac_spk(L, 3), 0, b'z'), [g5] * 8)['rb'], 3)
    ledger.append((hmac_spk(L, 3), 0))
    forged['dust_329'] = (fund_block(b'r88-329', pay_outs(hmac_spk(L, 3), 329, b'd'), [g5] * 8)['rb'], 3)
    ledger.append((hmac_spk(L, 3), 329))
    forged['phantom7'] = (fund_block(b'r88-ph7', pay_outs(hmac_spk(L, 3), 100000, b'p'), [FLOOR_BITS_T] * 7)['rb'], 3)
    forged['wrong_epoch'] = (b0['rb'], 3)
    fake_tx = D87.ser_tx([(hashlib.sha256(b'r88-fake-in').digest() + bytes(4), b'', 0xfffffffd)],
                         pay_outs(hmac_spk(L, 3), 100000, b'fake'), [[bytes(64)]])[0]
    forged['fabricated'] = (D87.ser_receipt(fake_tx, b3['idx'], b3['path'], b3['hd']), 3)
    forged['spliced'] = (D87.ser_receipt(b3['tx'], b3['idx'], b3['path'], b3['hd'][:1] + b0['hd'][1:]), 3)
    forged['short_chain'] = (D87.ser_receipt(b3['tx'], b3['idx'], b3['path'], b3['hd'][:-1]), 3)
    forged['easy_target'] = (fund_block(b'r88-easy', pay_outs(hmac_spk(L, 3), 100000, b'e'), [EASY_BITS] * 40)['rb'], 3)
    forged['too_many'] = (fund_block(b'r88-many', pay_outs(hmac_spk(L, 3), 100000, b'm'), [FLOOR_BITS_T] * 161)['rb'], 3)
    lv = b3['lv']
    forged['inner_node_64'] = (D87.ser_receipt(lv[0][0] + lv[0][1], 0, D87.merkle_path(lv, 0, start=1), b3['hd']), 3)
    forged['trailing_byte'] = (b3['rb'] + bytes(1), 3)
    res = {}
    for k, (rb, e) in forged.items():
        res[k] = list(sg.receipt(rb, e))
    F_after_attacks = sg.F
    inner_folds = D87.fold(dsha(lv[0][0] + lv[0][1]), 0, D87.merkle_path(lv, 0, start=1))[0] == lv[-1][0]
    # paid-forgery boundary control: a full 36-ckpt-block floor chain IS accepted (priced, not free)
    n_att = -(-W_REQ_T // work(FLOOR_T))
    full_forge = fund_block(b'r88-fullforge', pay_outs(hmac_spk(L, 3), 100000, b'ff'), [FLOOR_BITS_T] * n_att)
    full_forge_ok = list(verify_funding_r88(full_forge['rb'], L, 3, sg.nxt))
    # liveness: customers continue
    customers = []
    for e in (2,):
        sg.receipt(honest_pay(e, 50000, b'r88-c2')['rb'], e)
        customers.append(e)
    opened = [sg.open() for _ in range(2)]
    sg.receipt(honest_pay(5, 70000, b'r88-c5')['rb'], 5)
    customers.append(5)
    opened += [sg.open() for _ in range(3)]
    sg.receipt(honest_pay(7, 80000, b'r88-c7')['rb'], 7)
    customers.append(7)
    funded = {e for e in range(64) if any(sp == hmac_spk(L, e) and v >= DUST for sp, v in ledger)}
    found = D87.recover(funded)
    return dict(table=table, honest0=list(r0), blocked_before_attacks=blocked, forged=res,
                F_after_attacks=F_after_attacks, inner_node_folds=inner_folds,
                full_forge=dict(headers=n_att, accepted=full_forge_ok, tries=full_forge['tries']),
                customers=[e0] + customers, opened_later=opened, funded=sorted(funded),
                restore_found=sorted(found), stranded=sorted(funded - found), final_F=sg.F,
                stateless=sg.stateless)


def z3_checks():
    def solve(*cs):
        s = z3.Solver()
        s.set('timeout', 20000)
        s.add(*cs)
        return str(s.check())
    B = z3.Real('B')
    n = z3.Int('n')
    return {
        'forge_g5_below_7_blocks': solve(B > 0, B <= 7, 5 * B >= 36),
        'forge_g10_below_7_blocks': solve(B > 0, B <= 7, 10 * B >= 36),
        'g5_honest_within_7_headers': solve(n >= 1, n <= 7, 5 * n >= 36),
        'g1_honest_below_36_headers': solve(n >= 1, n < 36, n >= 36),
        'gap3_cap3_missed_funded': D87.z3_missed(12, 3, 3),
        'gap3_cap4_missed_funded': D87.z3_missed(12, 3, 4),
        'r872_unopened_strands': F2.z3_check('unopened_r872'),
        'r872_zero_strands': F2.z3_check('zero_r872'),
        'r87_unopened_strands': F2.z3_check('unopened_r87'),
    }


Z3_EXPECTED = {'forge_g5_below_7_blocks': 'unsat', 'forge_g10_below_7_blocks': 'sat',
               'g5_honest_within_7_headers': 'unsat', 'g1_honest_below_36_headers': 'unsat',
               'gap3_cap3_missed_funded': 'unsat', 'gap3_cap4_missed_funded': 'sat',
               'r872_unopened_strands': 'unsat', 'r872_zero_strands': 'unsat', 'r87_unopened_strands': 'sat'}


def main():
    log('anchor differential')
    AD = anchor_diff()
    log('funding receipts')
    FU = funding()
    log('mainnet table')
    CT = RT.cost_table()
    rows = {r['growth']: r for r in CT['rows']}
    log('z3')
    Z = z3_checks()
    checks = {
        'anchor_zero_disagreements': AD['n_disagree'] == 0,
        'anchor_honest_accepted': all(v['r88'] == [True, 'ok'] for v in AD['honest'].values()),
        'anchor_honest_36_8_7': [AD['honest'][k]['headers'] for k in ('1', '5', '10')] == [36, 8, 7],
        'anchor_phantom7_rejected': AD['named']['phantom7'] == [False, 'insufficient_work'],
        'anchor_phantomN_priced': AD['named']['phantomN'] == [True, 'ok'],
        'anchor_short_rejected': all(AD['named']['short_g%d' % g][0] is False for g in GROWTH),
        'anchor_policy': AD['policy'] == {'keypath': True, 'p2wsh': False},
        'funding_honest_36_8_7': ([FU['table'][k]['headers'] for k in ('1', '5', '10')] == [36, 8, 7]
                                  and all(v['accepted'] == [True, 'ok'] for v in FU['table'].values())),
        'funding_forged_exact': all(FU['forged'][k] == [False, v] for k, v in EXPECT.items()),
        'funding_F_unmoved_by_attacks': FU['F_after_attacks'] == 0 and FU['blocked_before_attacks'],
        'inner_node_ambiguity_real': FU['inner_node_folds'],
        'full_forge_is_priced': FU['full_forge']['accepted'] == [True, 'ok'],
        'restore_zero_stranded': FU['stranded'] == [] and FU['final_F'] == 7,
        'mainnet_table_from_redteam': ([rows[g]['r863_honest_headers'] for g in (1.0, 5.0, 10.0)] == [36, 8, 7]
                                       and rows[5.0]['r863_forge_current_blocks'] > 7.0
                                       and rows[10.0]['r863_forge_current_blocks'] < 7.0
                                       and all(r['r863_honest_headers'] <= MAX_H for r in CT['rows'])),
        'z3_match': Z == Z3_EXPECTED,
    }
    status = 'PASS' if all(checks.values()) else 'FAIL'
    out = dict(status=status, spec='SIT-BIP-0413 R8.8 resubmission: shared work-sum header rule for anchor and funding receipts + R8.7.2; closes R862-F1, R87-F1, R87-F2; freezes R8.1-R8.8',
               rule=dict(min_headers=MIN_H, max_headers=MAX_H, work_ckpt_blocks=36, floor='4*T_ckpt', gap=GAP,
                         dust=DUST, epoch_program='HMAC(K_OTS, SIT0413/E|L|e)', anchor_policy='P2TR key-path, one 64-byte item',
                         F_advance='valid receipt AND e < next_unopened AND value >= 330 sat'),
               anchors=AD, funding=FU, mainnet=CT, z3=Z, z3_expected=Z3_EXPECTED, checks=checks,
               consensus_bytes=0, weight_units=0,
               scope='Test-scale targets (T_ckpt=target(0x2000ffff)); mainnet table from Red-Team cost_table over R8.6.1 constants; Python verifier, one thread. Residual: 3.6 current blocks to forge at 10x growth (refresh T_ckpt per firmware release); funding reorgs deeper than the receipt out of scope.',
               runtime_s=round(time.perf_counter() - T0, 3))
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    failed = [k for k, v in checks.items() if not v]
    if failed:
        print('FAIL: ' + ', '.join(failed))
        sys.exit(1)
    print('PASS: R8.8 anchor verifier matches verify_r863 on %d receipts (0 disagreements); funding honest headers 36/8/7; 13/13 forged classes rejected with exact reasons; F stays 0 under attack; restore stranded 0; 36-ckpt-block forgery priced (%d floor headers).' % (AD['n_cases'], FU['full_forge']['headers']))
    log('done')


if __name__ == '__main__':
    main()
