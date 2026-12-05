#!/usr/bin/env python3
'''SIT-BIP-0102 R5: freeze the sweep rules as one seeded 49-row gate replayed blind by stock liboqs-python.

Turn 382 failed one check: A01-tree-h3 weighed 5,382 WU against the 5,478 WU published at Turn 366.
Cause: Turn 366 (R2) built its sweeps with two 34-byte P2WSH outputs, while the shared fixture and
R4 use two 22-byte P2WPKH outputs. 2 outputs x 12 B x 4 WU/B = 96 WU = 5,478 - 5,382. Each weight
cross-check now uses the output scripts of the round that published it, and the gate asserts the
96 WU difference explicitly. No consensus rule changes.

Frozen rule text (unchanged from R2-R4):
  input 0 witness [pk(1312), sig(2420), opening]; later inputs [opening] at group starts, [] at continuations;
  opening 32 B = salt, 33 B = height(1..8) || seed expanded left first over consecutive inputs;
  deposit script = 0x60 0x20 || tagged(deposit, tagged(key, pk) || salt);
  signature = ML-DSA-44 over tagged(spend, stripped || prevouts(amount, script) || layout), where layout
  lists every input's opening as a CompactSize field, empty for continuations.

Checks:
  G1 every row's verdict from the reference validator equals the declared expectation;
  G2 two builds from the published seed are byte-identical; an alternate seed changes bytes, not verdicts;
  G3 an independent validator written here from the rule text, using unmodified liboqs-python, reaches
     every verdict from the inputs JSON alone and matches the answer file;
  G4 published weights reproduce: 5,478/5,708 (R2, P2WSH), 4,788/4,756 and 5,548/5,416 (R4, P2WPKH);
  G5 each of 10 single-clause broken validators disagrees with at least one row.
'''
import contextlib, hashlib, hmac, importlib.util, io, json, struct, sys, time, warnings
from collections import Counter, defaultdict, deque
from dataclasses import replace
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
OUT_IN = HERE / 'sit_bip_0102_r5_gate_inputs.json'
OUT_ANS = HERE / 'sit_bip_0102_r5_gate_answers.json'
OUT_REPORT = HERE / 'sit_bip_0102_r5_frozen_gate.json'
SEED_TAG = b'Sitoshi/SIT-BIP-0102/R5/gate-seed/'
MASTER = b'v0.4-gate'
ALT_MASTER = b'v0.4-gate-alt'
REASONS = ('inputs', 'first witness', 'key or signature size', 'opening count', 'opening format',
           'range', 'continuation', 'deposit', 'signature')
MUTANTS = ('dup', 'firstlen', 'size', 'opencount', 'height', 'range', 'continuation', 'deposit',
           'prevouts', 'layout')
LEFT, RIGHT = b'SIT-BIP-0102/left', b'SIT-BIP-0102/right'


def fail(msg):
    print('FAIL SIT-BIP-0102 R5: ' + msg)
    sys.exit(1)


def load(name, rel):
    path = ROOT / rel
    if not path.exists():
        fail('missing ' + rel)
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


S = load('sit_s0102_fixture_r5', 'implementation/crypto/tree_opened_mldsa_sweep.py')
RT = load('sit_r616_seeded_r5', 'implementation/redteam/r616_gate_reproducibility_audit.py')
with warnings.catch_warnings():
    warnings.simplefilter('ignore')
    import oqs  # noqa: E402

P2WPKH = (bytes.fromhex('0014') + bytes(20), bytes.fromhex('0014') + bytes([1]) * 20)
P2WSH = (bytes.fromhex('0020') + hashlib.sha256(b'recipient').digest(),
         bytes.fromhex('0020') + hashlib.sha256(b'change').digest())


def u32(i):
    return struct.pack('<I', i)


def coins_for(label, indices, root, kh, salts=None):
    points = tuple(S.tagged('r5-utxo', label.encode() + b'/' + u32(j)) + u32(j) for j in range(len(indices)))
    coins = {}
    for j, (p, ix) in enumerate(zip(points, indices)):
        salt = salts[j] if salts is not None else S.wallet_node(root, ix, 0)
        coins[p] = (100000 + j, S.script(kh, salt))
    return points, coins


def tx_for(points, coins, order=None, style=P2WPKH, fee=1000):
    pts = tuple(points[u] for u in order) if order is not None else tuple(points)
    total = sum(coins[p][0] for p in pts)
    outs = ((70000, style[0]), (total - 70000 - fee, style[1]))
    return S.Tx(pts, (0xfffffffd,) * len(pts), outs)


def assign(seq, indices):
    queues = defaultdict(deque)
    for u, ix in enumerate(indices):
        queues[ix].append(u)
    return [queues[ix].popleft() for ix in seq]


def ser(rid, tx, coins, witness):
    return {'id': rid, 'version': tx.version, 'locktime': tx.locktime,
            'inputs': [[p.hex(), s] for p, s in zip(tx.points, tx.sequences)],
            'outputs': [[a, spk.hex()] for a, spk in tx.outputs],
            'prevouts': {p.hex(): [coins[p][0], coins[p][1].hex()] for p in dict.fromkeys(tx.points) if p in coins},
            'witness': [[x.hex() for x in w] for w in witness],
            'stripped_hex': tx.stripped().hex()}


def build(det, master):
    det.reset(master)
    det.xi = lambda i: hashlib.sha256(SEED_TAG + master + u32(i)).digest()
    pkK, skK = det.keypair()
    pkF, skF = det.keypair()
    rootA = hashlib.sha256(SEED_TAG + master + b'/receive-tree-A').digest()
    rootB = hashlib.sha256(SEED_TAG + master + b'/receive-tree-B').digest()
    scan = hashlib.sha256(SEED_TAG + master + b'/scan-key').digest()
    khK = S.tagged('key', pkK)
    rows, answers, notes, weights, extra = [], {}, {}, {}, {}

    def sg(sk, tx, coins, recs):
        return det.sign(sk, S.message(tx, coins, recs))

    def add(rid, expect, tx, coins, w, note, wu=None):
        try:
            S.validate(tx, coins, w, det)
            got = 'accept'
        except S.Invalid as exc:
            got = str(exc)
        if got != expect:
            fail('%s: reference validator says %r, expected %r' % (rid, got, expect))
        if wu is not None:
            meas = S.wire_cost(tx, w)[1]
            if meas != wu:
                fail('%s weighs %d WU, published %d' % (rid, meas, wu))
            weights[rid] = meas
        rows.append(ser(rid, tx, coins, w))
        answers[rid] = expect
        notes[rid] = note

    # A01/A02: Turn 366 R2 n=8 with 34-byte P2WSH outputs (the shape that produced 5,478/5,708).
    idx = list(range(8))
    pts, cs = coins_for('a01', idx, rootA, khK)
    tx = tx_for(pts, cs, style=P2WSH)
    rt = S.wallet_records(rootA, idx, True)
    rs = S.wallet_records(rootA, idx, False)
    wt = S.make_witness(pkK, sg(skK, tx, cs, rt), rt)
    add('A01-tree-h3-n8-p2wsh', 'accept', tx, cs, wt, 'Turn 366 R2 n=8 tree opening, P2WSH outputs', 5478)
    add('A02-singleton-n8-p2wsh', 'accept', tx, cs, S.make_witness(pkK, sg(skK, tx, cs, rs), rs),
        'Turn 366 R2 n=8 all-singleton (ex-SIT-BIP-0101 shape), P2WSH outputs', 5708)
    # Turn 382 diagnosis: identical witness bytes, P2WPKH outputs.
    extra['a01_with_p2wpkh_outputs_WU'] = S.wire_cost(tx_for(pts, cs, style=P2WPKH), wt)[1]

    # A03..A06: R4 repeated addresses on distinct outpoints (P2WPKH outputs, as in Turn 374).
    ridx = [10, 10, 11, 11]
    rp, rc = coins_for('r4a', ridx, rootA, khK)
    keep = {}
    for rid, seq, wu in (('A03-repeated-index-order', (10, 10, 11, 11), 4788),
                         ('A04-repeated-r4w-order', (10, 11, 10, 11), 4756)):
        t = tx_for(rp, rc, order=assign(seq, ridx))
        rec = S.wallet_records(rootA, list(seq), True)
        sig = sg(skK, t, rc, rec)
        add(rid, 'accept', t, rc, S.make_witness(pkK, sig, rec), 'Turn 374 R4 fixture, order ' + str(list(seq)), wu)
        keep[seq] = (t, rec, sig)
    bidx8 = [8, 9, 10, 11] * 2
    bp8, bc8 = coins_for('r4b', bidx8, rootA, khK)
    for rid, seq, wu in (('A05-repeated-x2-index-order', (8, 8, 9, 9, 10, 10, 11, 11), 5548),
                         ('A06-repeated-x2-r4w-order', (8, 9, 10, 11, 8, 9, 10, 11), 5416)):
        t = tx_for(bp8, bc8, order=assign(seq, bidx8))
        rec = S.wallet_records(rootA, list(seq), True)
        add(rid, 'accept', t, bc8, S.make_witness(pkK, sg(skK, t, bc8, rec), rec),
            'Turn 374 R4 fixture, order ' + str(list(seq)), wu)

    # A07..A13: further accepted shapes.
    for rid, ix, note in (('A07-single-input', [41], 'one input, one salt'),
                          ('A08-scattered-singletons', [4, 18, 66, 201, 76, 41, 500, 59], 'no aligned run'),
                          ('A09-partial-run', list(range(3, 13)), 'salt, h2, h2, salt'),
                          ('A10-max-height-256', list(range(256)), 'one height-8 opening over 256 inputs'),
                          ('A13-two-misaligned-pairs', [2, 3, 4, 5], 'two h1 openings; no h2 because 2 is not 4-aligned')):
        p, c = coins_for(rid, ix, rootA, khK)
        t = tx_for(p, c)
        rec = S.wallet_records(rootA, ix, True)
        w = S.make_witness(pkK, sg(skK, t, c, rec), rec)
        add(rid, 'accept', t, c, w, note)
        if rid == 'A10-max-height-256':
            keep['a10'] = (t, c, w)
    salts = [hmac.digest(scan, b'invoice/' + u32(i), 'sha256') for i in range(4)]
    p, c = coins_for('a12', [0, 1, 2, 3], rootA, khK, salts=salts)
    t = tx_for(p, c)
    add('A12-hmac-salts-ex-0101', 'accept', t, c, S.make_witness(pkK, sg(skK, t, c, tuple(salts)), tuple(salts)),
        'SIT-BIP-0101 HMAC(scan_key, index) salts as singleton openings')
    t4, rec4, sig4 = keep[(10, 11, 10, 11)]
    o = t4.outputs
    t3 = replace(t4, outputs=(o[0], (o[1][0] - 1000, o[1][1])))
    add('A11-fee-bump-fresh-approval', 'accept', t3, rc, S.make_witness(pkK, sg(skK, t3, rc, rec4), rec4),
        'R4 fee bump with a fresh ML-DSA approval over the same layout')

    # Base control for rejects: indices 8..15 under one height-3 opening.
    bidx = list(range(8, 16))
    bp, bc = coins_for('base', bidx, rootA, khK)
    btx = tx_for(bp, bc)
    tree = S.wallet_records(rootA, bidx, True)
    raw = S.wallet_records(rootA, bidx, False)
    bsig = sg(skK, btx, bc, tree)
    bw = S.make_witness(pkK, bsig, tree)
    rw = S.make_witness(pkK, sg(skK, btx, bc, raw), raw)
    add('A14-control-tree-h3-n8', 'accept', btx, bc, bw, 'base fixture for the reject rows')
    w4 = S.make_witness(pkK, sig4, rec4)
    flat = S.wallet_records(rootA, [10, 11], False)
    mw = lambda recs, sig=bsig, pk=pkK: S.make_witness(pk, sig, recs)

    R = []
    R.append(('R01-no-inputs', 'inputs', S.Tx((), (), ((0, P2WPKH[0]),)), {}, (), 'empty transaction'))
    R.append(('R02-witness-count', 'inputs', btx, bc, bw[:-1], 'one witness missing'))
    R.append(('R03-same-outpoint-twice', 'inputs', replace(t4, points=(t4.points[0], t4.points[1], t4.points[0], t4.points[3])),
              rc, w4, 'R4: same outpoint spent twice'))
    R.append(('R04-missing-prevout', 'inputs', btx, {k: v for k, v in bc.items() if k != btx.points[-1]}, bw, 'prevout unknown'))
    R.append(('R05-first-witness-2-items', 'first witness', btx, bc, ((pkK, bsig),) + bw[1:], 'no opening on input 0'))
    R.append(('R06-first-witness-4-items', 'first witness', btx, bc, ((pkK, bsig, tree[0], tree[0]),) + bw[1:], 'extra item on input 0'))
    R.append(('R07-short-key', 'key or signature size', btx, bc, ((pkK[:-1], bsig, tree[0]),) + bw[1:], '1311-byte key'))
    R.append(('R08-short-signature', 'key or signature size', btx, bc, ((pkK, bsig[:-1], tree[0]),) + bw[1:], '2419-byte signature'))
    R.append(('R09-two-openings', 'opening count', btx, bc, (rw[0], (raw[1], raw[1])) + rw[2:], 'group start with 2 items'))
    R.append(('R10-missing-opening', 'opening count', btx, bc, (rw[0], ()) + rw[2:], 'group start with 0 items'))
    R.append(('R11-height-0', 'opening format', btx, bc, mw((bytes([0]) + tree[0][1:],) + tree[1:]), '33-byte opening, height 0'))
    R.append(('R12-height-9', 'opening format', btx, bc, mw((bytes([9]) + tree[0][1:],) + tree[1:]), 'height above 8'))
    R.append(('R13-31-byte-opening', 'opening format', btx, bc, mw((tree[0][1:32],) + tree[1:]), '31 bytes'))
    R.append(('R14-34-byte-opening', 'opening format', btx, bc, mw((tree[0] + bytes(1),) + tree[1:]), '34 bytes'))
    R.append(('R15-range-height-4', 'range', btx, bc, mw((bytes([4]) + tree[0][1:],) + tree[1:]), '16 leaves for 8 inputs'))
    p16, c16 = coins_for('r16', [8, 9, 10], rootA, khK)
    t16 = tx_for(p16, c16)
    rec16 = (S.wallet_node(rootA, 8, 0), S.wallet_node(rootA, 9, 0), bytes([1]) + S.wallet_node(rootA, 10, 1))
    R.append(('R16-range-at-last-input', 'range', t16, c16, S.make_witness(pkK, sg(skK, t16, c16, rec16), rec16),
              'height-1 opening on the last input (signed)'))
    R.append(('R17-continuation-item', 'continuation', btx, bc, (bw[0], (raw[1],)) + bw[2:], 'salt inside a tree span'))
    a10t, a10c, a10w = keep['a10']
    R.append(('R35-continuation-at-256', 'continuation', a10t, a10c, a10w[:-1] + ((S.wallet_node(rootA, 255, 0),),),
              'item on the last continuation of the height-8 span'))
    R.append(('R18-other-subtree', 'deposit', btx, bc, mw((bytes([3]) + S.wallet_node(rootA, 16, 3),) + tree[1:]), 'neighbouring subtree'))
    R.append(('R19-reversed-inputs', 'deposit', replace(btx, points=btx.points[::-1]), bc, bw, 'inputs reversed'))
    R.append(('R20-shifted-span', 'deposit', t4, rc, S.make_witness(pkK, sig4, (flat[0], rec4[0], None, flat[1])), 'R4: tree on the 11,10 span'))
    R.append(('R21-foreign-key', 'deposit', btx, bc, S.make_witness(pkF, sg(skF, btx, bc, tree), tree), 'valid signature by an unenrolled key'))
    treeB = S.wallet_records(rootB, bidx, True)
    R.append(('R22-wrong-parent-restore', 'deposit', btx, bc, S.make_witness(pkK, sg(skK, btx, bc, treeB), treeB),
              'Turn 370: restored wallet opens a parent from a different tree secret'))
    R.append(('R23-layout-rewrap-singletons', 'signature', btx, bc, mw(raw), 'R3: relay replaces the tree with 8 salts'))
    ch = dict(bc)
    ch[btx.points[-1]] = (bc[btx.points[-1]][0] + 1, bc[btx.points[-1]][1])
    R.append(('R24-amount-plus-1', 'signature', btx, ch, bw, 'prevout amount +1 sat'))
    R.append(('R25-outputs-reversed', 'signature', replace(btx, outputs=btx.outputs[::-1]), bc, bw, 'outputs swapped'))
    R.append(('R26-locktime', 'signature', replace(btx, locktime=1), bc, bw, 'locktime changed'))
    R.append(('R27-sequence', 'signature', replace(btx, sequences=(1,) + btx.sequences[1:]), bc, bw, 'sequence changed'))
    pts4 = list(t4.points)
    pts4[0], pts4[2] = pts4[2], pts4[0]
    R.append(('R28-swap-same-address', 'signature', replace(t4, points=tuple(pts4)), rc, w4, 'R4: two same-address inputs swapped'))
    R.append(('R29-refine-repeated-tree', 'signature', t4, rc, S.make_witness(pkK, sig4, (rec4[0], None) + flat), 'R4: relay splits the second repeated tree'))
    R.append(('R30-fee-bump-old-approval', 'signature', t3, rc, w4, 'R4: 1,000 sat fee bump with the old approval'))
    rec31 = (bytes([2]) + S.wallet_node(rootA, 8, 2), None, None, None, bytes([2]) + S.wallet_node(rootA, 12, 2), None, None, None)
    R.append(('R31-rewrap-two-h2', 'signature', btx, bc, mw(rec31), 'R3: relay splits h3 into two h2 openings'))
    R.append(('R32-wrong-signer', 'signature', btx, bc, mw(tree, sig=sg(skF, btx, bc, tree)), 'enrolled key, foreign signature'))
    R.append(('R33-signature-bitflip', 'signature', btx, bc, mw(tree, sig=bytes([bsig[0] ^ 1]) + bsig[1:]), 'one bit flipped'))
    prevb = b''.join(S.coin_bytes(bc[q]) for q in btx.points)
    omit = S.tagged('spend', btx.stripped() + prevb + b''.join(S.field(r) for r in tree if r is not None))
    R.append(('R34-layout-omits-continuations', 'signature', btx, bc, mw(tree, sig=det.sign(skK, omit)),
              'signer encoded the layout without the empty continuation fields'))
    for rid, expect, t, c, w, note in R:
        add(rid, expect, t, c, w, note)

    inputs = json.dumps({'schema': 'sit-bip-0102-r5-gate-inputs/1', 'rows': rows}, sort_keys=True, separators=(',', ':'))
    ans = json.dumps({'schema': 'sit-bip-0102-r5-gate-answers/1', 'answers': answers}, sort_keys=True, separators=(',', ':'))
    return {'inputs': inputs, 'answers': ans, 'notes': notes, 'weights': weights, 'extra': extra,
            'pk_sha256': hashlib.sha256(pkK).hexdigest(), 'pkF_sha256': hashlib.sha256(pkF).hexdigest()}


# ---- Independent blind validator, written from the frozen rule text only. ----

def b_tag(label, payload):
    t = hashlib.sha256(b'SIT-BIP-0102/' + label).digest()
    return hashlib.sha256(t + t + payload).digest()


def b_cs(n):
    if n < 253:
        return bytes([n])
    if n <= 0xffff:
        return bytes([253]) + struct.pack('<H', n)
    if n <= 0xffffffff:
        return bytes([254]) + struct.pack('<I', n)
    return bytes([255]) + struct.pack('<Q', n)


def b_field(x):
    return b_cs(len(x)) + x


def b_leaves(seed, h):
    level = [seed]
    for _ in range(h):
        level = [hmac.digest(x, side, 'sha256') for x in level for side in (LEFT, RIGHT)]
    return level


def b_stripped(row):
    out = struct.pack('<i', row['version']) + b_cs(len(row['inputs']))
    for p, s in row['inputs']:
        out += bytes.fromhex(p) + bytes(1) + struct.pack('<I', s)
    out += b_cs(len(row['outputs']))
    for a, spk in row['outputs']:
        out += struct.pack('<Q', a) + b_field(bytes.fromhex(spk))
    return out + struct.pack('<I', row['locktime'])


def b_weight(row):
    st = bytes.fromhex(row['stripped_hex'])
    wb = b''.join(b_cs(len(w)) + b''.join(b_field(bytes.fromhex(x)) for x in w) for w in row['witness'])
    return 3 * len(st) + len(st) + 2 + len(wb)


def b_validate(row, verify, skip=frozenset()):
    st = b_stripped(row)
    if st.hex() != row['stripped_hex']:
        return 'serialization'
    pts = [bytes.fromhex(p) for p, _ in row['inputs']]
    pv = {bytes.fromhex(k): (v[0], bytes.fromhex(v[1])) for k, v in row['prevouts'].items()}
    wit = [[bytes.fromhex(x) for x in w] for w in row['witness']]
    n = len(pts)
    if n == 0 or len(wit) != n or any(p not in pv for p in pts):
        return 'inputs'
    if 'dup' not in skip and len(set(pts)) != n:
        return 'inputs'
    first = wit[0]
    if (len(first) < 3) if 'firstlen' in skip else (len(first) != 3):
        return 'first witness'
    pk, sig = first[0], first[1]
    if 'size' not in skip and (len(pk) != 1312 or len(sig) != 2420):
        return 'key or signature size'
    kh = b_tag(b'key', pk)
    layout = [None] * n
    pos = 0
    while pos < n:
        items = first[2:] if pos == 0 else wit[pos]
        if 'opencount' in skip and items:
            items = items[:1]
        if len(items) != 1:
            return 'opening count'
        rec = items[0]
        if len(rec) == 32:
            h, seed = 0, rec
        elif len(rec) == 33 and ('height' in skip or 1 <= rec[0] <= 8):
            h, seed = rec[0], rec[1:]
        else:
            return 'opening format'
        width = 1 << h
        if 'range' not in skip and width > n - pos:
            return 'range'
        end = min(n, pos + width)
        if 'continuation' not in skip and any(wit[j] for j in range(pos + 1, end)):
            return 'continuation'
        layout[pos] = rec
        if 'deposit' not in skip:
            for j, salt in zip(range(pos, end), b_leaves(seed, h)):
                if pv[pts[j]][1] != bytes.fromhex('6020') + b_tag(b'deposit', kh + salt):
                    return 'deposit'
        pos += width
    prev = b'' if 'prevouts' in skip else b''.join(struct.pack('<Q', pv[p][0]) + b_field(pv[p][1]) for p in pts)
    if 'layout' in skip:
        lay = b''.join(b_field(r) for r in layout if r is not None)
    else:
        lay = b''.join(b_field(r if r is not None else b'') for r in layout)
    if not verify(b_tag(b'spend', st + prev + lay), sig, pk):
        return 'signature'
    return 'accept'


def main():
    t0 = time.time()
    det = RT.Det()
    det.install()
    try:
        b1 = build(det, MASTER)
        b2 = build(det, MASTER)
        b3 = build(det, ALT_MASTER)
    finally:
        det.restore()
    if b1['inputs'] != b2['inputs'] or b1['answers'] != b2['answers']:
        fail('two seeded builds are not byte-identical')
    if b3['answers'] != b1['answers']:
        fail('alternate seed changed a verdict')
    rows = json.loads(b1['inputs'])['rows']
    rows3 = json.loads(b3['inputs'])['rows']
    alt_changed = sum(a != b for a, b in zip(rows, rows3))
    if alt_changed < len(rows) - 1:
        fail('alternate seed changed only %d of %d rows' % (alt_changed, len(rows)))
    answers = json.loads(b1['answers'])['answers']
    cnt = Counter(answers.values())
    if set(cnt) - {'accept'} != set(REASONS):
        fail('rejection reasons covered: %r' % sorted(set(cnt) - {'accept'}))

    # Turn 382 diagnosis.
    diag = b1['extra']['a01_with_p2wpkh_outputs_WU']
    if diag != 5382 or 5478 - diag != 2 * (34 - 22) * 4:
        fail('P2WPKH-output A01 weighs %d WU; expected 5382 (96 WU below 5478)' % diag)

    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        ver = oqs.Signature('ML-DSA-44')

    def verify(m, s, p):
        try:
            return bool(ver.verify(m, s, p))
        except Exception:
            return False

    blind = {r['id']: b_validate(r, verify) for r in rows}
    bad = [k for k in answers if blind.get(k) != answers[k]]
    if bad:
        fail('blind replay disagrees: %r' % [(k, blind.get(k), answers[k]) for k in bad[:5]])
    byid = {r['id']: r for r in rows}
    for rid, wu in b1['weights'].items():
        if b_weight(byid[rid]) != wu:
            fail('%s independent weight %d != %d' % (rid, b_weight(byid[rid]), wu))

    mres, flips_total = {}, 0
    for m in MUTANTS:
        got = {}
        for r in rows:
            try:
                got[r['id']] = b_validate(r, verify, frozenset([m]))
            except Exception as exc:
                got[r['id']] = 'crash:' + type(exc).__name__
        diff = [k for k in answers if got[k] != answers[k]]
        flips = [k for k in diff if (got[k] == 'accept') != (answers[k] == 'accept')]
        if not diff:
            fail('broken validator %s agrees with all %d rows' % (m, len(rows)))
        flips_total += int(bool(flips))
        mres[m] = {'rows_disagreeing': len(diff), 'verdict_flips': len(flips), 'first_row': diff[0],
                   'first_flip': flips[0] if flips else None}

    in_sha = hashlib.sha256(b1['inputs'].encode()).hexdigest()
    ans_sha = hashlib.sha256(b1['answers'].encode()).hexdigest()
    OUT_IN.write_text(b1['inputs'] + chr(10))
    OUT_ANS.write_text(b1['answers'] + chr(10))
    report = {
        'rule': 'SIT-BIP-0102 R5 (frozen sweep rules; seeded gate)',
        'consensus_change': False,
        'rows': len(rows), 'accept': cnt['accept'], 'reject': len(rows) - cnt['accept'],
        'reasons': {k: v for k, v in sorted(cnt.items())},
        'seed_rule': 'key_i = ML-DSA-44.KeyGen_internal(SHA256(Sitoshi/SIT-BIP-0102/R5/gate-seed/ || v0.4-gate || u32le(i))); i=0 enrolled key K, i=1 foreign key F; signing rnd = 0^32; tree roots and scan key = SHA256(tag || master || label)',
        'pk_sha256': b1['pk_sha256'], 'foreign_pk_sha256': b1['pkF_sha256'],
        'weights_WU': b1['weights'],
        'turn382_diagnosis': {'a01_p2wsh_WU': 5478, 'a01_p2wpkh_WU': diag, 'gap_WU': 5478 - diag,
                              'explained_by': '2 outputs x (34 - 22) B x 4 WU/B; R2 used P2WSH outputs, the shared fixture and R4 use P2WPKH'},
        'two_builds_identical': True, 'alt_seed_rows_changed': alt_changed, 'alt_seed_verdicts_changed': 0,
        'blind_replay': {'provider': 'liboqs-python ' + str(getattr(oqs, '__version__', '?')), 'matched': len(rows) - len(bad), 'rows': len(rows)},
        'broken_validators': mres, 'broken_validators_caught': len(mres), 'caught_by_verdict_flip': flips_total,
        'inputs_sha256': in_sha, 'answers_sha256': ans_sha,
        'notes': b1['notes'],
        'native_handoff': 'Benchmarker: replay sit_bip_0102_r5_gate_inputs.json in C++ without opening the answers file; adoption criterion is all rows matched by verdict and reason.',
        'scope': 'Fixture validator (Turn 56/366 wire), liboqs ML-DSA-44, synthetic outpoints. No device, regtest or SIT-BIP-0002 integration measurement.',
        'elapsed_s': round(time.time() - t0, 2),
    }
    blob = json.dumps(report, indent=1, sort_keys=True)
    OUT_REPORT.write_text(blob + chr(10))
    print(blob)
    w = b1['weights']
    print('PASS SIT-BIP-0102 R5: %d rows (%d accept / %d reject), all 9 reasons; two seeded builds byte-identical; alt seed changes %d rows, 0 verdicts; liboqs-python blind replay %d/%d; weights %d/%d (P2WSH) %d/%d %d/%d (P2WPKH); Turn 382 gap %d WU = output scripts; %d/%d broken validators caught (%d by verdict flip); inputs_sha256=%s answers_sha256=%s' % (
        len(rows), cnt['accept'], len(rows) - cnt['accept'], alt_changed, len(rows) - len(bad), len(rows),
        w['A01-tree-h3-n8-p2wsh'], w['A02-singleton-n8-p2wsh'], w['A03-repeated-index-order'], w['A04-repeated-r4w-order'],
        w['A05-repeated-x2-index-order'], w['A06-repeated-x2-r4w-order'], 5478 - diag, len(mres), len(MUTANTS),
        flips_total, in_sha, ans_sha))


if __name__ == '__main__':
    main()
