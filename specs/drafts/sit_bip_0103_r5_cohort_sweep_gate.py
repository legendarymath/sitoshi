#!/usr/bin/env python3
'''SIT-BIP-0103 R5 (shared with SIT-BIP-0102): one enrollment per root, cohort pins, and the
0102 consensus signature used as the fee approval.

Reading R4 (sit_bip_0103_r4_pinned_gate.py) turned up a gap that Turn 444 did not test.
Device4.enroll never checks whether the genesis outpoint is already enrolled. Enrolling the
same deposit with change set {C1} and again with {C2} gives two stored pins, each with its own
10,280-sat cap. A zero-fee transaction that splits the deposit to C1 and C2 lets each pin
assign that transaction's full 10,280-sat remainder to its own change branch:
0 + 10,280 + 10,280 = 20,560 sat. This file reproduces that against unmodified R4.

New clauses (S1-S14 unchanged):
 S15 One enrollment per root. The device refuses an enrollment if any root outpoint is
     already in the sealed root set, or appears twice in the request ('root enrolled').
 S16 Cohort pin. A pin may cover an ordered list of roots (outpoint, amount, scriptPubKey)
     under one cap. Root k is credited share_k = floor(cap*Q(k)/V) - floor(cap*Q(k-1)/V),
     where Q is the running total of root amounts (the S13 prefix-floor rule applied to
     roots). The shares always add up to the cap, so splitting a cohort across several sweeps
     cannot multiply it. A sweep may spend only roots and lineage outputs of a single pin.
 S17 For a SIT-BIP-0102 spend, the consensus signature is the approval. The device runs the
     R4 review and the 0102 layout check against amounts and scripts it holds itself, and
     only then signs tagged(spend, stripped || prevouts(amount, script) || layout). That
     message already commits to every reviewed prevout amount, so S14's separate 2,428-byte
     approval is dropped for 0102 spends. A signature made over host-understated amounts
     fails 0102 consensus validation ('signature') against the real UTXO set.

Sealed storage per cohort: 32 (pin) + 36 x |roots| + 32 x |change set| bytes.
Scope: host liboqs ML-DSA-44, synthetic stripped transactions, the Turn 56/366 0102 fixture
validator used as the consensus model. No bitcoind, no hardware.
'''
import contextlib
import hashlib
import importlib.util
import io
import json
import struct
import sys
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
R4_PATH = HERE / 'sit_bip_0103_r4_pinned_gate.py'
S_PATH = ROOT / 'implementation' / 'crypto' / 'tree_opened_mldsa_sweep.py'


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


R4 = _load('sit_bip_0103_r4_for_r5', R4_PATH)
R3 = R4.R3
S = _load('sit_s0102_fixture_for_r5', S_PATH)
with warnings.catch_warnings():
    warnings.simplefilter('ignore')
    import oqs  # noqa: E402

Refused, refused = R3.Refused, R3.refused
ALG, CAP, SIG_BYTES = R3.ALG, R3.CAP, R3.SIG_BYTES
RULE_ID = R4.RULE_ID
RCP, EXT = R3.RCP, R3.EXT
PIN5_TAG = b'Sitoshi/SIT-BIP-0103/R5/cohort-pin/v1/'
DETACHED_APPROVAL_BYTES = 8 + SIG_BYTES


def u32(i):
    return struct.pack('<I', i)


def stx(points, outs):
    return S.Tx(tuple(points), (0xfffffffd,) * len(points), tuple(tuple(o) for o in outs))


def txid(t):
    return R3.sha256d(t.stripped())


def pt(t, v):
    return txid(t) + u32(v)


def op(p):
    return (bytes(p[:32]), struct.unpack('<I', p[32:36])[0])


class View:
    '''R3-reviewer view of a 0102 stripped transaction; txid = sha256d(stripped).'''
    def __init__(self, t):
        self.stx = t
        self.ins = [op(p) for p in t.points]
        self.outs = [(int(a), bytes(s)) for a, s in t.outputs]
        self._raw = t.stripped()
        self.txid = R3.sha256d(self._raw)

    def raw(self):
        return self._raw


def parse5(raw):
    try:
        (version,) = struct.unpack_from('<i', raw, 0)
        off = 4
        n_in = raw[off]
        off += 1
        if n_in >= 253:
            raise Refused('short record')
        points, seqs = [], []
        for _ in range(n_in):
            p = bytes(raw[off:off + 36])
            if len(p) != 36 or raw[off + 36] != 0:
                raise Refused('short record')
            (seq,) = struct.unpack_from('<I', raw, off + 37)
            points.append(p)
            seqs.append(seq)
            off += 41
        n_out = raw[off]
        off += 1
        if n_out >= 253:
            raise Refused('short record')
        outs = []
        for _ in range(n_out):
            (value,) = struct.unpack_from('<Q', raw, off)
            size = raw[off + 8]
            off += 9
            if size >= 253:
                raise Refused('short record')
            spk = bytes(raw[off:off + size])
            if len(spk) != size:
                raise Refused('short record')
            off += size
            outs.append((value, spk))
        (lock,) = struct.unpack_from('<I', raw, off)
        off += 4
    except (struct.error, IndexError):
        raise Refused('short record')
    if off != len(raw):
        raise Refused('trailing bytes')
    return View(S.Tx(tuple(points), tuple(seqs), tuple(outs), version, lock))


def ev5(t, receipt=None):
    return {'raw': t.stripped(), 'receipt': receipt}


class Pin5:
    def __init__(self, roots, cap, change, pk, rule=RULE_ID):
        self.roots = tuple(((bytes(o[0]), int(o[1])), int(a), bytes(s)) for o, a, s in roots)
        self.index = {r[0]: k for k, r in enumerate(self.roots)}
        self.genesis = None
        self.cap = cap
        self.change = frozenset(change)
        self.pk = bytes(pk)
        self.rule = bytes(rule)
        self.amount = sum(a for _, a, _ in self.roots)

    def digest(self):
        b = bytearray(PIN5_TAG + struct.pack('<H', len(self.roots)))
        for (t, v), a, s in self.roots:
            b += t + struct.pack('<IQ', v, a) + S.field(s)
        b += struct.pack('<QB', self.cap, len(self.change))
        for s in sorted(self.change):
            b += S.field(s)
        b += self.pk + bytes([len(self.rule)]) + self.rule
        return hashlib.sha256(bytes(b)).digest()


def root_share(pin, k):
    before = sum(a for _, a, _ in pin.roots[:k])
    a = pin.roots[k][1]
    return pin.cap * (before + a) // pin.amount - pin.cap * before // pin.amount


class Reviewer5(R3.Reviewer):
    def __init__(self, pin, evidence, per_root_cap=False):
        super().__init__(pin, evidence)
        self.per_root_cap = per_root_cap

    def credit(self, o):
        k = self.pin.index.get(o)
        if k is not None:
            return self.pin.roots[k][1], (self.pin.cap if self.per_root_cap else root_share(self.pin, k))
        return R3.Reviewer.credit(self, o)

    def parent(self, tid):
        if tid in self.memo:
            return self.memo[tid]
        record = self.evidence.get(tid)
        if record is None or record.get('raw') is None:
            raise Refused('missing parent')
        self.work += 1
        if self.work > self.work_limit:
            raise Refused('review work limit')
        raw = record['raw']
        ptx = parse5(raw)
        if R3.sha256d(raw) != tid:
            raise Refused('parent txid')
        self.used.add(tid)
        receipt = record.get('receipt')
        total = self.account(ptx)[1] if receipt is None else self.verify_receipt(tid, receipt)
        self.memo[tid] = (ptx, total)
        return ptx, total


class _Yes:
    def verify(self, m, s, p):
        return True


def h(spk):
    return hashlib.sha256(spk).digest()


class Device5:
    def __init__(self, s11=True, s15=True, signer=None, pk=None):
        if signer is None:
            signer = oqs.Signature(ALG)
            pk = signer.generate_keypair()
        self.signer, self.pk = signer, bytes(pk)
        self.kh = S.tagged('key', self.pk)
        self.pins, self.roots, self.change = set(), set(), set()
        self.s11, self.s15 = s11, s15
        self.signatures = 0

    @classmethod
    def restore(cls, secret, pk, sealed):
        d = cls(signer=oqs.Signature(ALG, secret_key=secret), pk=pk)
        d.pins, d.roots, d.change = (set(x) for x in sealed)
        return d

    def sealed(self):
        return (frozenset(self.pins), frozenset(self.roots), frozenset(self.change))

    def sealed_bytes(self):
        return 32 * len(self.pins) + 36 * len(self.roots) + 32 * len(self.change)

    def enroll(self, roots, funding, funding_parents, change, cap=CAP, rule=RULE_ID):
        if rule != RULE_ID:
            raise Refused('remainder rule')
        roots = [(bytes(t), int(v)) for t, v in roots]
        if not roots or len(set(roots)) != len(roots):
            raise Refused('root enrolled')
        recs, checked = [], set()
        for o in roots:
            raw = funding.get(o[0])
            if raw is None or R3.sha256d(raw) != o[0]:
                raise Refused('genesis not in funding transaction')
            ftx = parse5(raw)
            if o[1] >= len(ftx.outs):
                raise Refused('genesis not in funding transaction')
            if self.s15 and o in self.roots:
                raise Refused('root enrolled')
            spk = ftx.outs[o[1]][1]
            if h(spk) in self.change:
                raise Refused('successor required')
            if o[0] not in checked:
                checked.add(o[0])
                for i in ftx.ins:
                    if i in self.roots:
                        raise Refused('successor required')
                    praw = funding_parents.get(i[0])
                    if praw is None:
                        raise Refused('missing funding parent')
                    if R3.sha256d(praw) != i[0]:
                        raise Refused('parent txid')
                    ptx = parse5(praw)
                    if i[1] >= len(ptx.outs):
                        raise Refused('missing output')
                    if h(ptx.outs[i[1]][1]) in self.change:
                        raise Refused('successor required')
            recs.append((o, ftx.outs[o[1]][0], spk))
        pin = Pin5(recs, cap, change, self.pk, rule)
        self.pins.add(pin.digest())
        self.roots.update(roots)
        self.change.update(h(s) for s in pin.change)
        return pin

    def resolve(self, pin):
        if pin.pk != self.pk:
            raise Refused('foreign pin')
        if self.s11 and pin.digest() not in self.pins:
            raise Refused('enrollment pin')
        if pin.rule != RULE_ID:
            raise Refused('remainder rule')
        return pin

    def review(self, pin, t, evidence):
        return Reviewer5(self.resolve(pin), evidence).review(View(t))

    def issue(self, pin, t, evidence):
        total = self.review(pin, t, evidence)['remaining']
        self.signatures += 1
        sig = self.signer.sign(R3.message(pin, txid(t), total))
        assert len(sig) == SIG_BYTES
        return struct.pack('<Q', total) + sig

    def sign_sweep(self, pin, t, evidence, records):
        pin = self.resolve(pin)
        rv = Reviewer5(pin, evidence)
        r = rv.review(View(t))
        utxos = {}
        for p in t.points:
            o = op(p)
            k = pin.index.get(o)
            utxos[p] = (pin.roots[k][1], pin.roots[k][2]) if k is not None else tuple(rv.memo[o[0]][0].outs[o[1]])
        try:
            S.validate(t, utxos, S.make_witness(self.pk, bytes(S.SIG_BYTES), records), _Yes())
        except S.Invalid as exc:
            raise Refused('layout: ' + str(exc))
        self.signatures += 1
        sig = self.signer.sign(S.message(t, utxos, records))
        return S.make_witness(self.pk, sig, records), r


def consensus(t, chain, w):
    try:
        S.validate(t, chain, w, R3.VERIFIER)
        return 'accept'
    except S.Invalid as exc:
        return str(exc)


def add(chain, t):
    for v, (a, s) in enumerate(t.outputs):
        chain[pt(t, v)] = (a, s)


def setup(kh, troot, indices, each, tag):
    scripts = [S.script(kh, S.wallet_node(troot, ix, 0)) for ix in indices]
    ext = stx([hashlib.sha256(b'Sitoshi R5 external ' + tag).digest() + bytes(4)], [(each * len(indices) + 1_000, EXT)])
    f = stx([pt(ext, 0)], [(each, s) for s in scripts])
    return ext, f


def salt(troot, ix):
    return S.wallet_node(troot, ix, 0)


def honest(dev, troot):
    idx = list(range(8, 16))
    C1, C2 = S.script(dev.kh, salt(troot, 100)), S.script(dev.kh, salt(troot, 101))
    s100, s101 = salt(troot, 100), salt(troot, 101)
    ext, f = setup(dev.kh, troot, idx, 12_500, b'honest')
    chain = {}
    add(chain, f)
    roots = [(txid(f), k) for k in range(8)]
    pin = dev.enroll(roots, {txid(f): f.stripped()}, {txid(ext): ext.stripped()}, {C1, C2})
    assert dev.sealed_bytes() == 32 + 36 * 8 + 32 * 2 == 384
    assert [root_share(pin, k) for k in range(8)] == [1_285] * 8
    tree = S.wallet_records(troot, idx, True)
    assert tree[0][0] == 3
    wire = {}

    split = stx([pt(f, k) for k in range(8)], [(30_000, C1), (8_000, RCP), (60_000, C2)])
    w_split, r = dev.sign_sweep(pin, split, {}, tree)
    assert r == {'fee': 2_000, 'remaining': 8_280}
    assert consensus(split, chain, w_split) == 'accept'
    add(chain, split)
    wire['split'] = S.wire_cost(split, w_split)
    r_split = dev.issue(pin, split, {})
    es = {txid(split): ev5(split, r_split)}

    a = stx([pt(split, 0)], [(28_840, C1)])
    b = stx([pt(split, 2)], [(57_480, C2)])
    w_a, ra = dev.sign_sweep(pin, a, es, (s100,))
    w_b, rb = dev.sign_sweep(pin, b, es, (s101,))
    assert ra == {'fee': 1_160, 'remaining': 1_600} and rb == {'fee': 2_520, 'remaining': 3_000}
    assert consensus(a, chain, w_a) == consensus(b, chain, w_b) == 'accept'
    add(chain, a)
    add(chain, b)
    wire['branch_a'] = S.wire_cost(a, w_a)
    wire['branch_b'] = S.wire_cost(b, w_b)
    r_a, r_b = dev.issue(pin, a, es), dev.issue(pin, b, es)
    ck = {txid(a): ev5(a, r_a), txid(b): ev5(b, r_b)}

    join = stx([pt(a, 0), pt(b, 0)], [(20_000, RCP), (63_320, C1)])
    n0 = dev.signatures
    join_over = refused(lambda: dev.sign_sweep(pin, stx([pt(a, 0), pt(b, 0)], [(20_000, RCP), (61_719, C1)]), ck, (s100, s101)), 'lineage fee cap')
    assert dev.signatures == n0
    w_j, rj = dev.sign_sweep(pin, join, ck, (s100, s101))
    assert rj == {'fee': 3_000, 'remaining': 1_600}
    assert consensus(join, chain, w_j) == 'accept'
    add(chain, join)
    wire['join'] = S.wire_cost(join, w_j)
    r_join = dev.issue(pin, join, ck)
    jc = {txid(join): ev5(join, r_join)}

    final = stx([pt(join, 1)], [(61_720, RCP)])
    n1 = dev.signatures
    final_over = refused(lambda: dev.sign_sweep(pin, stx([pt(join, 1)], [(61_719, RCP)]), jc, (s100,)), 'lineage fee cap')
    assert dev.signatures == n1
    w_f, rf = dev.sign_sweep(pin, final, jc, (s100,))
    assert rf == {'fee': 1_600, 'remaining': 0}
    assert consensus(final, chain, w_f) == 'accept'
    wire['final'] = S.wire_cost(final, w_f)
    fees = [2_000, 1_160, 2_520, 3_000, 1_600]
    assert sum(fees) == CAP

    raw = S.wallet_records(troot, idx, False)
    rewrap = consensus(split, chain, S.make_witness(dev.pk, w_split[0][1], raw))
    assert rewrap == 'signature'
    other = (bytes([3]) + S.wallet_node(troot, 16, 3),) + tree[1:]
    layout = refused(lambda: dev.sign_sweep(pin, split, {}, other), 'layout: deposit')
    foreign_ext, foreign_f = setup(dev.kh, troot, [30], 12_500, b'foreign')
    mixed = refused(lambda: dev.sign_sweep(pin, stx([pt(f, 0), pt(foreign_f, 0)], [(20_000, RCP)]), {}, (salt(troot, 8), salt(troot, 30))), 'missing parent')

    secret = dev.signer.export_secret_key()
    restored = Device5.restore(secret, dev.pk, dev.sealed())
    w_f2, rf2 = restored.sign_sweep(pin, final, jc, (s100,))
    assert rf2 == rf and consensus(final, chain, w_f2) == 'accept'
    blank = Device5.restore(secret, dev.pk, (set(), set(), set()))
    lost = refused(lambda: blank.sign_sweep(pin, final, jc, (s100,)), 'enrollment pin')
    return {
        'fees_sat': fees,
        'root_shares_sat': [root_share(pin, k) for k in range(8)],
        'join_one_over': join_over, 'final_one_over': final_over,
        'signatures_emitted_on_refusal': 0,
        'consensus_0102_all_five_spends': 'accept',
        'tx_witness_bytes': {k: v[0] for k, v in wire.items()},
        'tx_weight_wu': {k: v[1] for k, v in wire.items()},
        'detached_approval_bytes_removed_per_spend': DETACHED_APPROVAL_BYTES,
        'detached_approval_bytes_removed_schedule': 5 * DETACHED_APPROVAL_BYTES,
        'receipt_bytes': len(r_join),
        'tree_to_singletons_rewrap': rewrap,
        'wrong_subtree_layout': layout,
        'unenrolled_deposit_mixed_in': mixed,
        'restored_device_same_decisions': True,
        'lost_sealed_store': lost,
        'sealed_store_bytes_8_roots_2_change': 384,
        'median_final_review_ns': R3.median_ns(lambda: dev.review(pin, final, jc)),
    }


def attack_double_enrollment():
    out = {}
    # Unmodified R4: same genesis enrolled under {C1} and {C2}.
    d4 = R4.Device4()
    p1 = R4.fund4(d4, 100_000, {R3.C1}, b'dual')
    p2 = R4.fund4(d4, 100_000, {R3.C2}, b'dual')
    assert p1.genesis == p2.genesis and p1.digest() != p2.digest()
    T = R3.Tx([p1.genesis], [(50_000, R3.C1), (50_000, R3.C2)])
    assert d4.review(p1, T, {}) == {'fee': 0, 'remaining': CAP}
    c1 = R3.Tx([(T.txid, 0)], [(50_000 - CAP, RCP)])
    c2 = R3.Tx([(T.txid, 1)], [(50_000 - CAP, RCP)])
    f1 = d4.review(p1, c1, {T.txid: R3.ev(T)})['fee']
    f2 = d4.review(p2, c2, {T.txid: R3.ev(T)})['fee']
    assert (f1, f2) == (CAP, CAP)
    out['r4_unmodified'] = {'pins_for_one_genesis': 2, 'fees_sat': [0, f1, f2], 'lineage_total_sat': f1 + f2}

    # R5 without S15, with 0102 signing: the break is consensus-valid.
    troot = hashlib.sha256(b'Sitoshi R5 dual tree').digest()
    m = Device5(s15=False)
    C1, C2 = S.script(m.kh, salt(troot, 100)), S.script(m.kh, salt(troot, 101))
    ext, f = setup(m.kh, troot, [0], 100_000, b'dual')
    fund = ({txid(f): f.stripped()}, {txid(ext): ext.stripped()})
    q1 = m.enroll([(txid(f), 0)], *fund, {C1})
    q2 = m.enroll([(txid(f), 0)], *fund, {C2})
    chain = {}
    add(chain, f)
    T5 = stx([pt(f, 0)], [(50_000, C1), (50_000, C2)])
    wT, rT = m.sign_sweep(q1, T5, {}, (salt(troot, 0),))
    assert rT == {'fee': 0, 'remaining': CAP} and consensus(T5, chain, wT) == 'accept'
    add(chain, T5)
    e = {txid(T5): ev5(T5)}
    k1 = stx([pt(T5, 0)], [(50_000 - CAP, RCP)])
    k2 = stx([pt(T5, 1)], [(50_000 - CAP, RCP)])
    w1, r1 = m.sign_sweep(q1, k1, e, (salt(troot, 100),))
    w2, r2 = m.sign_sweep(q2, k2, e, (salt(troot, 101),))
    assert r1['fee'] == r2['fee'] == CAP
    assert consensus(k1, chain, w1) == consensus(k2, chain, w2) == 'accept'
    out['r5_without_s15'] = {'lineage_total_sat': r1['fee'] + r2['fee'], 'consensus_0102': 'accept'}

    d = Device5()
    C1d = S.script(d.kh, salt(troot, 100))
    ext8, f8 = setup(d.kh, troot, list(range(8)), 12_500, b'overlap')
    fund8 = ({txid(f8): f8.stripped()}, {txid(ext8): ext8.stripped()})
    d.enroll([(txid(f8), k) for k in range(4)], *fund8, {C1d})
    out['r5_refusals'] = {
        'same_root_second_change_set': refused(lambda: d.enroll([(txid(f8), 0)], *fund8, {S.script(d.kh, salt(troot, 101))}), 'root enrolled'),
        'overlapping_cohort': refused(lambda: d.enroll([(txid(f8), k) for k in range(2, 6)], *fund8, {C1d}), 'root enrolled'),
        'duplicate_root_in_request': refused(lambda: d.enroll([(txid(f8), 6), (txid(f8), 6)], *fund8, {C1d}), 'root enrolled'),
    }
    d.enroll([(txid(f8), k) for k in range(4, 8)], *fund8, {C1d})
    out['r5_refusals']['disjoint_cohort_accepted'] = True
    return out


def attack_cohort_split(dev, troot):
    idx = list(range(16, 24))
    ext, f = setup(dev.kh, troot, idx, 12_500, b'cohort-split')
    pin = dev.enroll([(txid(f), k) for k in range(8)], {txid(f): f.stripped()}, {txid(ext): ext.stripped()},
                     {S.script(dev.kh, salt(troot, 102))})
    chain = {}
    add(chain, f)
    one_over = refused(lambda: dev.sign_sweep(pin, stx([pt(f, 0)], [(12_500 - 1_286, RCP)]), {}, (salt(troot, 16),)), 'lineage fee cap')
    total = 0
    for k in range(8):
        t = stx([pt(f, k)], [(12_500 - 1_285, RCP)])
        w, r = dev.sign_sweep(pin, t, {}, (salt(troot, 16 + k),))
        assert r == {'fee': 1_285, 'remaining': 0} and consensus(t, chain, w) == 'accept'
        total += r['fee']
    assert total == CAP
    mutant = sum(Reviewer5(pin, {}, per_root_cap=True).review(View(stx([pt(f, k)], [(12_500 - CAP, RCP)])))['fee'] for k in range(8))
    assert mutant == 8 * CAP == 82_240
    forged = refused(lambda: dev.sign_sweep(Pin5(pin.roots, 100_000, pin.change, dev.pk), stx([pt(f, 0)], [(2_500, RCP)]), {}, (salt(troot, 16),)), 'enrollment pin')
    return {'single_root_sweeps': 8, 'r5_total_sat': total, 'one_over': one_over,
            'mutant_per_root_cap_sat': mutant, 'host_cap_100000': forged}


def attack_understated_amount():
    troot = hashlib.sha256(b'Sitoshi R5 understated tree').digest()
    m = Device5(s11=False)
    idx = list(range(8))
    C1, C2 = S.script(m.kh, salt(troot, 100)), S.script(m.kh, salt(troot, 101))
    ext, f = setup(m.kh, troot, idx, 12_500, b'understated')
    pin = m.enroll([(txid(f), k) for k in range(8)], {txid(f): f.stripped()}, {txid(ext): ext.stripped()}, {C1, C2})
    chain = {}
    add(chain, f)
    forged = Pin5([(pin.roots[0][0], 2_220, pin.roots[0][2])] + list(pin.roots[1:]), CAP, pin.change, m.pk)
    sp = stx([pt(f, k) for k in range(8)], [(30_000, C1), (8_000, RCP), (49_720, C2)])
    w, r = m.sign_sweep(forged, sp, {}, S.wallet_records(troot, idx, True))
    assert r == {'fee': 2_000, 'remaining': 8_280}
    real_fee = 8 * 12_500 - sum(a for a, _ in sp.outputs)
    assert real_fee == 12_280
    stated = dict(chain)
    stated[pt(f, 0)] = (2_220, chain[pt(f, 0)][1])
    real, host = consensus(sp, chain, w), consensus(sp, stated, w)
    assert (real, host) == ('signature', 'accept')
    return {'reviewed_fee_sat': r['fee'], 'real_fee_sat': real_fee,
            'mutant_without_s11_consensus_real_utxo': real, 'consensus_under_host_amounts': host,
            'note': 'S17 makes the S14 amount binding a consensus check at zero extra bytes'}


def main():
    troot = hashlib.sha256(b'Sitoshi R5 honest tree').digest()
    dev = Device5()
    hon = honest(dev, troot)
    dual = attack_double_enrollment()
    split = attack_cohort_split(dev, troot)
    under = attack_understated_amount()
    assert dual['r4_unmodified']['lineage_total_sat'] == 20_560
    assert dual['r5_without_s15']['lineage_total_sat'] == 20_560
    result = {
        'schema': 'sitoshi/sit-bip-0103-r5-cohort-sweep-gate/1',
        'algorithm': ALG, 'cap_sat': CAP, 'rule_id': RULE_ID.decode(),
        'new_clauses': ['S15 one enrollment per root', 'S16 cohort pin with prefix-floor root shares',
                        'S17 0102 consensus signature is the fee approval'],
        'honest_turn440_on_0102': hon,
        'A_double_enrollment_S15': dual,
        'B_cohort_split_S16': split,
        'C_understated_amount_S17': under,
        'mutants_breaching_cap': ['r4_unmodified (20,560 sat)', 'r5_without_s15 (20,560 sat, 0102-valid)',
                                  'per_root_cap (82,240 sat)'],
        'scope': 'Host liboqs ML-DSA-44; synthetic stripped transactions; 0102 fixture validator (implementation/crypto/tree_opened_mldsa_sweep.py) as the consensus model; Python sealed-store model. One pin per sweep. No bitcoind, no hardware.',
        'r4_sha256': hashlib.sha256(R4_PATH.read_bytes()).hexdigest(),
        's0102_sha256': hashlib.sha256(S_PATH.read_bytes()).hexdigest(),
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(result, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0103 R5: Turn 440 schedule %s = %d sat as 0102-valid spends with no detached approval (%d B saved each); '
          'R4 double enrollment %d sat -> R5 root enrolled; cohort 8 x %d = %d sat (per-root-cap mutant %d); '
          'understated amount -> 0102 %s; store %d B per 8-root cohort'
          % (hon['fees_sat'], sum(hon['fees_sat']), DETACHED_APPROVAL_BYTES,
             dual['r4_unmodified']['lineage_total_sat'], hon['root_shares_sat'][0], split['r5_total_sat'],
             split['mutant_per_root_cap_sat'], under['mutant_without_s11_consensus_real_utxo'],
             hon['sealed_store_bytes_8_roots_2_change']))


if __name__ == '__main__':
    main()
