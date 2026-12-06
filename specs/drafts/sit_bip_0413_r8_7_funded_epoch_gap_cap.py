#!/usr/bin/env python3
# SIT-BIP-0413 R8.7 -- funded-epoch gap cap for one-time-key lineages.
#
# Signer rule (0 consensus bytes, 0 WU): open one-time epoch e only if
# e - F <= GAP, where F is the highest epoch for which the signer holds a
# valid funding receipt (F = -1 before any).  GAP = 3 is the R8.6.1
# seed-only recovery scan limit.  When the rule blocks, the signer issues a
# stateless ML-DSA/SLH-DSA leaf instead; no invoice is refused.
#
# Funding receipt wire (R8.7): varint|stripped funding tx, u32 index, u8 depth,
# depth x 32-byte txid Merkle siblings, u16 n, n x 80-byte headers.  Header 0
# commits the tx via hashMerkleRoot; headers 1..K chain from it; every header
# hash must be below the work floor.  K = 143 (Red-Team R8.6.2(c)).
# Funding is proven by txid, so witness malleation of the funding tx cannot
# strand it (0413-R861-F1a), and no coinbase commitment is parsed (F1b).
# Position is not used for derivation; out-of-range indices are rejected.
# The anchor itself still uses the R8.6.2 BIP-141 witness receipt.
#
# Checks: Z3 over 12 epochs; 4,000 simulated wallet histories x 3 policies
# with delayed payments, withheld receipts and 7 forged-receipt classes;
# receipt bytes and verify time; malleation replay.
import hashlib, json, random, statistics, struct, sys, time
from z3 import Solver, Int, IntVal, Bool, BoolVal, And, Or, Not, If, Implies

GAP = 3
K = 143
FLOOR = 1 << 252
N_EPOCH_POOL = 64
N_HIST = 4000
T0 = time.time()


def log(m):
    sys.stderr.write('[r8.7 %6.2fs] %s%s' % (time.time() - T0, m, chr(10)))


def sha256d(b):
    return hashlib.sha256(hashlib.sha256(b).digest()).digest()


def tagged(tag, *parts):
    t = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(t + t + b''.join(parts)).digest()


def varint(n):
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return bytes([0xfd]) + struct.pack('<H', n)
    return bytes([0xfe]) + struct.pack('<I', n)


def read_varint(b, p):
    x = b[p]
    if x < 0xfd:
        return x, p + 1
    if x == 0xfd:
        return struct.unpack_from('<H', b, p + 1)[0], p + 3
    if x == 0xfe:
        return struct.unpack_from('<I', b, p + 1)[0], p + 5
    return struct.unpack_from('<Q', b, p + 1)[0], p + 9


def ots_spk(L, e):
    # one-time epoch output program (34-byte witness-program placeholder)
    return bytes([0x52, 0x20]) + tagged('SIT/0413/ots-epoch', L, struct.pack('<Q', e))


def ser_tx(ins, outs, wit=None):
    body = varint(len(ins))
    for prev, ss, seq in ins:
        body += prev + varint(len(ss)) + ss + struct.pack('<I', seq)
    body += varint(len(outs))
    for v, s in outs:
        body += struct.pack('<q', v) + varint(len(s)) + s
    ver, lt = struct.pack('<i', 2), struct.pack('<I', 0)
    stripped = ver + body + lt
    if wit is None:
        return stripped, stripped
    w = b''
    for items in wit:
        w += varint(len(items)) + b''.join(varint(len(it)) + it for it in items)
    return stripped, ver + bytes([0, 1]) + body + w + lt


def parse_outputs(tx):
    p = 4
    nin, p = read_varint(tx, p)
    if nin == 0:
        raise ValueError('no inputs')
    for _ in range(nin):
        p += 36
        l, p = read_varint(tx, p)
        p += l + 4
    nout, p = read_varint(tx, p)
    if nout == 0:
        raise ValueError('no outputs')
    outs = []
    for _ in range(nout):
        v = struct.unpack_from('<q', tx, p)[0]
        p += 8
        l, p = read_varint(tx, p)
        s = tx[p:p + l]
        if len(s) != l:
            raise ValueError('short spk')
        p += l
        outs.append((v, s))
    p += 4
    if p != len(tx):
        raise ValueError('length')
    return outs


def merkle_levels(leaves):
    levels = [list(leaves)]
    while len(levels[-1]) > 1:
        cur = levels[-1]
        if len(cur) % 2:
            cur = cur + [cur[-1]]
        levels.append([sha256d(cur[i] + cur[i + 1]) for i in range(0, len(cur), 2)])
    return levels


def merkle_path(levels, idx, start=0):
    path = []
    for lvl in levels[start:-1]:
        if len(lvl) % 2:
            lvl = lvl + [lvl[-1]]
        path.append(lvl[idx ^ 1])
        idx >>= 1
    return path


def fold(leaf, idx, path):
    h = leaf
    for s in path:
        h = sha256d(s + h) if idx & 1 else sha256d(h + s)
        idx >>= 1
    return h, idx


def hval(h):
    return int.from_bytes(sha256d(h), 'little')


def mine_header(prev, root, below, salt):
    nonce = 0
    while True:
        h = struct.pack('<i', 0x20000000) + prev + root + struct.pack('<III', 1767225600 + salt, 0x207fffff, nonce)
        if (hval(h) < FLOOR) == below:
            return h, nonce + 1
        nonce += 1


def mine_chain(root, below, rng, salt):
    h, tries = mine_header(rng.randbytes(32), root, below, salt)
    chain = [h]
    for i in range(K):
        h, t = mine_header(sha256d(chain[-1]), rng.randbytes(32), below, salt + i + 1)
        tries += t
        chain.append(h)
    return chain, tries


def ser_receipt(tx, idx, path, headers):
    return (varint(len(tx)) + tx + struct.pack('<IB', idx, len(path)) + b''.join(path)
            + struct.pack('<H', len(headers)) + b''.join(headers))


def parse_receipt(b):
    l, p = read_varint(b, 0)
    tx = b[p:p + l]
    if len(tx) != l:
        raise ValueError('tx')
    p += l
    idx, d = struct.unpack_from('<IB', b, p)
    p += 5
    if d > 32 or p + 32 * d + 2 > len(b):
        raise ValueError('path')
    path = [b[p + 32 * i:p + 32 * i + 32] for i in range(d)]
    p += 32 * d
    n = struct.unpack_from('<H', b, p)[0]
    p += 2
    if p + 80 * n != len(b):
        raise ValueError('headers')
    hdrs = [b[p + 80 * i:p + 80 * i + 80] for i in range(n)]
    return tx, idx, path, hdrs


def verify_funding(rb, L, e):
    try:
        tx, idx, path, hd = parse_receipt(rb)
    except Exception:
        return False, 'parse'
    if len(hd) != K + 1:
        return False, 'depth'
    for i, h in enumerate(hd):
        if hval(h) >= FLOOR:
            return False, 'work'
        if i and h[4:36] != sha256d(hd[i - 1]):
            return False, 'link'
    if len(tx) <= 64:
        return False, 'short_tx'
    try:
        outs = parse_outputs(tx)
    except Exception:
        return False, 'tx_parse'
    if not any(s == ots_spk(L, e) for _, s in outs):
        return False, 'no_epoch_output'
    root, rest = fold(sha256d(tx), idx, path)
    if rest != 0:
        return False, 'index_range'
    if root != hd[0][36:68]:
        return False, 'merkle'
    return True, 'ok'


def funding_tx(rng, L, e):
    ins = [(rng.randbytes(32) + struct.pack('<I', rng.randrange(4)), b'', 0xfffffffd)]
    outs = [(rng.randrange(10000, 10 ** 8), ots_spk(L, e)),
            (rng.randrange(10000, 10 ** 8), bytes([0x51, 0x20]) + rng.randbytes(32))]
    rng.shuffle(outs)
    return ser_tx(ins, outs, [[rng.randbytes(64)]])


def filler(rng):
    ins = [(rng.randbytes(36), b'', 0xffffffff)]
    outs = [(rng.randrange(10000, 10 ** 8), bytes([0x00, 0x14]) + rng.randbytes(20))]
    return ser_tx(ins, outs, [[rng.randbytes(71), rng.randbytes(33)]])


def coinbase(height, wroot):
    commit = sha256d(wroot + bytes(32))
    ins = [(bytes(32) + bytes([0xff]) * 4, bytes([3]) + struct.pack('<I', height)[:3] + b'SIT', 0xffffffff)]
    outs = [(312500000, bytes([0x51])), (0, bytes([0x6a, 0x24, 0xaa, 0x21, 0xa9, 0xed]) + commit)]
    return ser_tx(ins, outs, [[bytes(32)]])


def make_block(rng, L, epochs, below, salt):
    body = []
    for e in epochs:
        body.append(('fund', e, funding_tx(rng, L, e)))
        for _ in range(rng.randrange(0, 3)):
            body.append(('fill', None, filler(rng)))
    rng.shuffle(body)
    wleaves = [bytes(32)] + [sha256d(t[2][1]) for t in body]
    wlevels = merkle_levels(wleaves)
    cb = coinbase(800000 + salt, wlevels[-1][0])
    txs = [('cb', None, cb)] + body
    levels = merkle_levels([sha256d(t[2][0]) for t in txs])
    chain, tries = mine_chain(levels[-1][0], below, rng, salt)
    return dict(txs=txs, levels=levels, wlevels=wlevels, chain=chain), tries


def build_pool(rng):
    L0 = tagged('SIT/0413/anchor-wtxid-fixture', rng.randbytes(32))
    pool = dict(L=L0, honest={}, honest_full={}, low={}, epoch_block={}, blocks=[], wbody={}, mine_tries=0)
    for b in range(N_EPOCH_POOL // 16):
        blk, tries = make_block(rng, L0, list(range(16 * b, 16 * b + 16)), True, 1000 * (b + 1))
        pool['mine_tries'] += tries
        pool['blocks'].append(blk)
        cbs = blk['txs'][0][2][0]
        dc, dw = len(blk['levels']) - 1, len(blk['wlevels']) - 1
        for i, (kind, e, (stripped, full)) in enumerate(blk['txs']):
            if kind != 'fund':
                continue
            pool['honest'][e] = ser_receipt(stripped, i, merkle_path(blk['levels'], i), blk['chain'])
            pool['honest_full'][e] = full
            pool['epoch_block'][e] = b
            pool['wbody'][e] = (len(varint(len(cbs))) + len(cbs) + 5 + 32 * dc
                                + len(varint(len(full))) + len(full) + 5 + 32 * dw)
    blk, tries = make_block(rng, L0, list(range(N_EPOCH_POOL)), False, 9000)
    pool['mine_tries'] += tries
    for i, (kind, e, (stripped, full)) in enumerate(blk['txs']):
        if kind == 'fund':
            pool['low'][e] = ser_receipt(stripped, i, merkle_path(blk['levels'], i), blk['chain'])
    return pool


KINDS = ['fabricated', 'wrong_epoch', 'low_work', 'short_chain', 'spliced_chain', 'inner_node_64', 'trailing_byte']
EXPECT = {'fabricated': 'merkle', 'wrong_epoch': 'no_epoch_output', 'low_work': 'work', 'short_chain': 'depth',
          'spliced_chain': 'link', 'inner_node_64': 'short_tx', 'trailing_byte': 'parse'}
FCACHE = {}
VCACHE = {}


def forged(kind, e, pool):
    key = (kind, e)
    if key in FCACHE:
        return FCACHE[key]
    if kind == 'fabricated':
        tx, idx, path, hd = parse_receipt(pool['honest'][e])
        fake = funding_tx(random.Random(e * 7919 + 1), pool['L'], e)[0]
        rb = ser_receipt(fake, idx, path, hd)
    elif kind == 'wrong_epoch':
        rb = pool['honest'][(e + 1) % N_EPOCH_POOL]
    elif kind == 'low_work':
        rb = pool['low'][e]
    elif kind == 'short_chain':
        tx, idx, path, hd = parse_receipt(pool['honest'][e])
        rb = ser_receipt(tx, idx, path, hd[:-1])
    elif kind == 'spliced_chain':
        tx, idx, path, hd = parse_receipt(pool['honest'][e])
        other = pool['blocks'][(pool['epoch_block'][e] + 1) % len(pool['blocks'])]['chain']
        rb = ser_receipt(tx, idx, path, hd[:1] + other[1:])
    elif kind == 'inner_node_64':
        blk = pool['blocks'][pool['epoch_block'][e]]
        lv0 = blk['levels'][0]
        rb = ser_receipt(lv0[0] + lv0[1], 0, merkle_path(blk['levels'], 0, start=1), blk['chain'])
    else:
        rb = pool['honest'][e] + bytes(1)
    FCACHE[key] = rb
    return rb


def cached_verify(rb, e, L, st):
    st['presentations'] += 1
    k = (rb, e)
    if k not in VCACHE:
        VCACHE[k] = verify_funding(rb, L, e)
    return VCACHE[k]


def recover(funded):
    found, c, e = set(), 0, 0
    while c < GAP:
        if e in funded:
            found.add(e)
            c = 0
        else:
            c += 1
        e += 1
    return found


def simulate(seed, cap, pool, vst):
    rng = random.Random(seed)
    n_req = rng.randint(5, 40)
    pay_p = rng.uniform(0.2, 1.0)
    max_delay = rng.randint(0, 12)
    withhold_p = rng.uniform(0.0, 0.5)
    forge_p = rng.uniform(0.0, 0.3)
    req_p = rng.uniform(0.3, 0.9)
    T = 3 * n_req + 30
    F, nxt, reqs, stateless, ots = -1, 0, 0, 0, 0
    funded, pay, rec = set(), [], []
    forged_acc, forged_n = 0, 0
    for t in range(T):
        for item in [x for x in pay if x[0] == t]:
            funded.add(item[1])
            if rng.random() >= withhold_p:
                rec.append((t + rng.randint(0, max_delay), item[1]))
        pay = [x for x in pay if x[0] != t]
        for item in [x for x in rec if x[0] <= t]:
            ok, why = cached_verify(pool['honest'][item[1]], item[1], pool['L'], vst)
            if ok:
                F = max(F, item[1])
            else:
                vst['honest_rejected'] += 1
        rec = [x for x in rec if x[0] > t]
        if rng.random() < forge_p:
            kind = KINDS[rng.randrange(len(KINDS))]
            ef = rng.randint(F + 1, min(F + 10, N_EPOCH_POOL - 1))
            ok, why = cached_verify(forged(kind, ef, pool), ef, pool['L'], vst)
            kst = vst['kinds'][kind]
            kst['n'] += 1
            forged_n += 1
            if ok:
                kst['accepted'] += 1
                forged_acc += 1
                F = max(F, ef)
            elif why != EXPECT[kind]:
                kst['wrong_reason'] += 1
        if reqs < n_req and rng.random() < req_p:
            reqs += 1
            if cap is None or nxt - F <= cap:
                if rng.random() < pay_p:
                    pay.append((t + rng.randint(1, max_delay + 1), nxt))
                nxt += 1
                ots += 1
            else:
                stateless += 1
    for item in pay:
        funded.add(item[1])
    assert nxt < N_EPOCH_POOL
    stranded = funded - recover(funded)
    return dict(stranded=len(stranded), funded=len(funded), ots=ots, stateless=stateless,
                forged_acc=forged_acc, forged_n=forged_n, max_epoch=nxt)


def z3_missed(n, gap, cap, sound=True):
    s = Solver()
    s.set(timeout=60000)
    m = Int('M')
    s.add(m >= 0, m <= n)
    fund = [Bool('f%d' % i) for i in range(n)]
    for i in range(n):
        s.add(Implies(fund[i], m > i))
        if cap is not None:
            fv = Int('v%d' % i)
            s.add(fv >= -1, fv <= i - 1)
            if sound:
                s.add(Or([fv == -1] + [And(fv == j, fund[j]) for j in range(i)]))
            s.add(Implies(m > i, IntVal(i) - fv <= cap))
    alive, cnt, missed = BoolVal(True), IntVal(0), []
    for i in range(n):
        missed.append(And(fund[i], Not(alive)))
        cnt = If(fund[i], IntVal(0), cnt + 1)
        alive = And(alive, cnt < gap)
    s.add(Or(missed))
    return str(s.check())


Z3_EXPECTED = {
    'r87_gap3_cap3_missed_funded': 'unsat',
    'gap3_cap4_missed_funded': 'sat',
    'r861_gap3_no_cap_missed_funded': 'sat',
    'gap3_cap3_forgeable_receipt_missed': 'sat',
    'gap2_cap2_missed_funded': 'unsat',
    'gap5_cap5_missed_funded': 'unsat',
}


def main():
    log('z3')
    z3res = {
        'r87_gap3_cap3_missed_funded': z3_missed(12, 3, 3),
        'gap3_cap4_missed_funded': z3_missed(12, 3, 4),
        'r861_gap3_no_cap_missed_funded': z3_missed(12, 3, None),
        'gap3_cap3_forgeable_receipt_missed': z3_missed(12, 3, 3, sound=False),
        'gap2_cap2_missed_funded': z3_missed(12, 2, 2),
        'gap5_cap5_missed_funded': z3_missed(12, 5, 5),
    }
    log('mine receipt pool')
    rng = random.Random(0x0413087)
    pool = build_pool(rng)
    L0 = pool['L']
    log('direct receipt checks')
    honest_ok = sum(1 for e in range(N_EPOCH_POOL) if verify_funding(pool['honest'][e], L0, e)[0])
    low_reasons = {}
    for e in range(N_EPOCH_POOL):
        why = verify_funding(pool['low'][e], L0, e)[1]
        low_reasons[why] = low_reasons.get(why, 0) + 1
    times = []
    for _ in range(5):
        for e in range(N_EPOCH_POOL):
            t = time.perf_counter()
            verify_funding(pool['honest'][e], L0, e)
            times.append((time.perf_counter() - t) * 1e6)
    blk = pool['blocks'][0]
    lv0 = blk['levels'][0]
    tx64 = lv0[0] + lv0[1]
    inner_folds = fold(sha256d(tx64), 0, merkle_path(blk['levels'], 0, start=1))[0] == blk['levels'][-1][0]
    inner_reason = verify_funding(forged('inner_node_64', 0, pool), L0, 0)[1]
    log('malleation replay')
    e = 5
    tx, idx, path, hd = parse_receipt(pool['honest'][e])
    full1 = pool['honest_full'][e]
    wit_shape_ok = full1[-70:-68] == bytes([1, 64])
    full2 = full1[:-68] + random.Random(99).randbytes(64) + full1[-4:]
    strip2 = full2[:4] + full2[6:-70] + full2[-4:]
    mall = dict(witness_shape_ok=wit_shape_ok, txid_unchanged=sha256d(strip2) == sha256d(tx),
                wtxid_changed=sha256d(full1) != sha256d(full2),
                txid_receipt_still_valid=verify_funding(ser_receipt(strip2, idx, path, hd), L0, e)[0])
    log('simulate %d histories x 3 policies' % N_HIST)
    vst = dict(presentations=0, honest_rejected=0, kinds={k: dict(n=0, accepted=0, wrong_reason=0) for k in KINDS})
    res = {}
    for name, cap in [('r87_cap_gap', GAP), ('cap_gap_plus_1', GAP + 1), ('r861_no_cap', None)]:
        agg = dict(histories=0, stranded_histories=0, stranded_epochs=0, funded_epochs=0, ots_invoices=0,
                   stateless_invoices=0, forged_presented=0, forged_accepted=0, max_epoch=0)
        for h in range(N_HIST):
            r = simulate(h, cap, pool, vst)
            agg['histories'] += 1
            agg['stranded_histories'] += 1 if r['stranded'] else 0
            agg['stranded_epochs'] += r['stranded']
            agg['funded_epochs'] += r['funded']
            agg['ots_invoices'] += r['ots']
            agg['stateless_invoices'] += r['stateless']
            agg['forged_presented'] += r['forged_n']
            agg['forged_accepted'] += r['forged_acc']
            agg['max_epoch'] = max(agg['max_epoch'], r['max_epoch'])
        agg['stateless_share'] = round(agg['stateless_invoices'] / max(1, agg['ots_invoices'] + agg['stateless_invoices']), 4)
        res[name] = agg
        log('%s done' % name)
    sizes = [len(pool['honest'][e]) for e in range(N_EPOCH_POOL)]
    hdr = 80 * (K + 1)
    body = [s - hdr - 2 for s in sizes]
    wbody = [pool['wbody'][e] for e in range(N_EPOCH_POOL)]
    kinds = vst['kinds']
    checks = {
        'z3_match': z3res == Z3_EXPECTED,
        'honest_64_of_64': honest_ok == N_EPOCH_POOL,
        'low_work_all_rejected_work': low_reasons == {'work': N_EPOCH_POOL},
        'forged_none_accepted': all(v['accepted'] == 0 for v in kinds.values()),
        'forged_reasons_exact': all(v['wrong_reason'] == 0 for v in kinds.values()),
        'forged_all_kinds_presented': all(v['n'] > 0 for v in kinds.values()),
        'honest_never_rejected': vst['honest_rejected'] == 0,
        'r87_zero_stranded': res['r87_cap_gap']['stranded_epochs'] == 0,
        'r87_zero_forged_accepted': res['r87_cap_gap']['forged_accepted'] == 0,
        'cap_plus_1_strands': res['cap_gap_plus_1']['stranded_epochs'] > 0,
        'no_cap_strands': res['r861_no_cap']['stranded_epochs'] > 0,
        'inner_node_ambiguity_real_and_rejected': inner_folds and inner_reason == 'short_tx',
        'malleation_safe': all(mall.values()),
    }
    out = dict(
        spec='SIT-BIP-0413 R8.7 funded-epoch gap cap (closes G4); txid funding receipts with K=143 floor headers',
        gap=GAP, k_headers=K, floor_hex=hex(FLOOR), z3=z3res, z3_expected=Z3_EXPECTED,
        receipts=dict(honest_ok=honest_ok, low_work_reasons=low_reasons, mine_tries=pool['mine_tries'],
                      bytes_k143=[min(sizes), max(sizes)], bytes_k6=[min(sizes) - 80 * (K - 6), max(sizes) - 80 * (K - 6)],
                      txid_body_bytes=[min(body), max(body)], wtxid_commitment_body_bytes=[min(wbody), max(wbody)],
                      median_verify_us_k143=round(statistics.median(times), 3)),
        inner_node_64=dict(folds_to_root=inner_folds, reason=inner_reason),
        malleation=mall, forged_kinds=kinds, presentations=vst['presentations'], unique_verified=len(VCACHE),
        policies=res, checks=checks, consensus_bytes=0, weight_units=0,
        runtime_s=round(time.time() - T0, 3),
        scope='Synthetic blocks at a test floor of 2^252; Python verifier, one thread; verification results memoized per (receipt, epoch) in the simulation. Reorgs deeper than K and PQ signing are out of scope.')
    print(json.dumps(out, indent=1, sort_keys=True))
    failed = [k for k, v in checks.items() if not v]
    if failed:
        print('FAIL: ' + ', '.join(failed))
        sys.exit(1)
    print('PASS: Z3 6/6; R8.7 stranded %d over %d histories (stateless share %.4f); cap 4 stranded %d, no cap stranded %d; forged accepted 0 of %d; receipt %d-%d B at K=143, median verify %.1f us' % (
        res['r87_cap_gap']['stranded_epochs'], N_HIST, res['r87_cap_gap']['stateless_share'],
        res['cap_gap_plus_1']['stranded_epochs'], res['r861_no_cap']['stranded_epochs'],
        sum(v['n'] for v in kinds.values()), min(sizes), max(sizes), statistics.median(times)))


if __name__ == '__main__':
    main()
