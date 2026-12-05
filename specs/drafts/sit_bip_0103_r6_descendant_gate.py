#!/usr/bin/env python3
'''SIT-BIP-0103 R6 (shared with SIT-BIP-0102): close top-down enrollment and bound review depth.

Red-Team Turn 459 showed that R4's enrollment gate (S12) only looks backward. A host that
enrolls a chain of unsigned sweep hops from the top down gets one fresh 10,280-sat cap per hop
from a single deposit. R5's S15 (one enrollment per root) does not help, because every root in
that chain is a different outpoint. This file reproduces the break against unmodified R5 with
SIT-BIP-0102 consensus signatures, then closes it.

New clauses (S1-S17 unchanged):
 S18 No reviewed transaction creates an enrolled root. review, issue and sign_sweep refuse
     ('creates enrolled root') if the candidate's txid, or the txid of any parent record
     fetched during the walk, equals the funding txid of a root in the sealed root set.
     Every device-signed transaction spends only roots or change outputs of one enrolled pin,
     so S12 already refuses to enroll any of its outputs afterwards. S18 covers the opposite
     order, so no transaction is ever both signed and root-creating, whatever the enrollment
     order. The check uses the existing sealed root set: 0 extra bytes of storage.
     Applying S18 to fetched parents is defense in depth. The candidate check alone already
     limits Turn 459's exhaustive search to 10,280 sat. The parent check also stops the device
     from signing a spend whose unsigned parent would create an enrolled root.
 S19 Iterative parent walk. The reviewer resolves parents with an explicit stack in post-order,
     so review depth is bounded only by the 1,024-record work limit ('review work limit').
     R3/R5's recursive walk overflows the Python stack below that limit.

Scope: host liboqs ML-DSA-44, synthetic stripped transactions, the 0102 fixture validator as the
consensus model, a Python sealed-store model. No bitcoind, no hardware.
'''
import contextlib
import hashlib
import importlib.util
import io
import itertools
import json
import sys
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
R5_PATH = HERE / 'sit_bip_0103_r5_cohort_sweep_gate.py'


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


R5 = _load('sit_bip_0103_r5_for_r6', R5_PATH)
R3, S = R5.R3, R5.S
with warnings.catch_warnings():
    warnings.simplefilter('ignore')
    import oqs  # noqa: E402

Refused, refused = R5.Refused, R5.refused
ALG, CAP = R5.ALG, R5.CAP
View, stx, txid, pt, op, ev5 = R5.View, R5.stx, R5.txid, R5.pt, R5.op, R5.ev5
setup, salt, add, consensus = R5.setup, R5.salt, R5.add, R5.consensus
HONEST = [2_000, 1_160, 2_520, 3_000, 1_600]


class Reviewer6(R5.Reviewer5):
    '''R5 reviewer with S18 on fetched parents and an iterative (S19) parent walk.'''

    def __init__(self, pin, evidence, forbidden=frozenset()):
        super().__init__(pin, evidence)
        self.forbidden = frozenset(forbidden)

    def _fetch(self, tid):
        record = self.evidence.get(tid)
        if record is None or record.get('raw') is None:
            raise Refused('missing parent')
        self.work += 1
        if self.work > self.work_limit:
            raise Refused('review work limit')
        raw = record['raw']
        ptx = R5.parse5(raw)
        if R3.sha256d(raw) != tid:
            raise Refused('parent txid')
        if tid in self.forbidden:
            raise Refused('creates enrolled root')
        self.used.add(tid)
        return ptx, record.get('receipt')

    def _resolve(self, start):
        pending = {}
        stack = [(start, False)]
        while stack:
            tid, ready = stack.pop()
            if tid in self.memo:
                continue
            if ready:
                ptx, receipt = pending[tid]
                total = self.account(ptx)[1] if receipt is None else self.verify_receipt(tid, receipt)
                self.memo[tid] = (ptx, total)
                continue
            if tid in pending:
                raise Refused('parent cycle')
            ptx, receipt = self._fetch(tid)
            pending[tid] = (ptx, receipt)
            stack.append((tid, True))
            if receipt is None:
                for o in reversed(ptx.ins):
                    if o in self.pin.index or o[0] in self.memo:
                        continue
                    if o[0] in pending:
                        raise Refused('parent cycle')
                    stack.append((o[0], False))

    def parent(self, tid):
        if tid not in self.memo:
            self._resolve(tid)
        if tid not in self.memo:
            raise Refused('parent cycle')
        return self.memo[tid]


class Device6(R5.Device5):
    def _forbidden(self):
        return frozenset(t for t, _ in self.roots)

    def _gate(self, t):
        if txid(t) in self._forbidden():
            raise Refused('creates enrolled root')

    def review(self, pin, t, evidence):
        pin = self.resolve(pin)
        self._gate(t)
        return Reviewer6(pin, evidence, self._forbidden()).review(View(t))

    def sign_sweep(self, pin, t, evidence, records):
        pin = self.resolve(pin)
        self._gate(t)
        rv = Reviewer6(pin, evidence, self._forbidden())
        r = rv.review(View(t))
        utxos = {}
        for p in t.points:
            o = op(p)
            k = pin.index.get(o)
            utxos[p] = (pin.roots[k][1], pin.roots[k][2]) if k is not None else tuple(rv.memo[o[0]][0].outs[o[1]])
        try:
            S.validate(t, utxos, S.make_witness(self.pk, bytes(S.SIG_BYTES), records), R5._Yes())
        except S.Invalid as exc:
            raise Refused('layout: ' + str(exc))
        self.signatures += 1
        sig = self.signer.sign(S.message(t, utxos, records))
        return S.make_witness(self.pk, sig, records), r


class Chain6:
    '''T_0 = deposit funding tx; T_h spends T_{h-1}:0 and pays one fresh 0102 script.'''

    def __init__(self, kh, fees, tag, amount=1_000_000, base=200):
        self.troot = hashlib.sha256(b'Sitoshi R6 chain ' + tag).digest()
        self.ext, f = setup(kh, self.troot, [0], amount, b'r6-' + tag)
        self.txs, self.values = [f], [amount]
        self.salts, self.scripts = [salt(self.troot, 0)], [f.outputs[0][1]]
        for i, fee in enumerate(fees, 1):
            s = salt(self.troot, base + i)
            spk = S.script(kh, s)
            v = self.values[-1] - fee
            self.txs.append(stx([pt(self.txs[-1], 0)], [(v, spk)]))
            self.values.append(v)
            self.salts.append(s)
            self.scripts.append(spk)

    def enroll(self, dev, i, change):
        parent = self.ext if i == 0 else self.txs[i - 1]
        t = self.txs[i]
        return dev.enroll([(txid(t), 0)], {txid(t): t.stripped()}, {txid(parent): parent.stripped()}, change)

    def evidence(self, i, h):
        return {txid(self.txs[j]): ev5(self.txs[j]) for j in range(i + 1, h)}


def keypair():
    s = oqs.Signature(ALG)
    return s, bytes(s.generate_keypair())


def realizable(approved, k):
    total = 0
    for h in range(1, k + 1):
        if h not in approved:
            break
        total += approved[h]
    return total


def reverse_chain(k):
    signer, pk = keypair()
    ch = Chain6(S.tagged('key', pk), [CAP] * k, b'rev%d' % k)
    out = {}
    for name, cls in (('r5', R5.Device5), ('r6', Device6)):
        dev = cls(signer=signer, pk=pk)
        pins = {}
        for i in reversed(range(k)):
            pins[i] = ch.enroll(dev, i, {ch.scripts[i + 1]})
        chain = {}
        add(chain, ch.txs[0])
        approved, refusals, consensus_ok, unrealizable = {}, {}, 0, 0
        for i in range(k):
            t = ch.txs[i + 1]
            try:
                w, r = dev.sign_sweep(pins[i], t, {}, (ch.salts[i],))
            except Refused as e:
                refusals[str(e)] = refusals.get(str(e), 0) + 1
                continue
            assert r == {'fee': CAP, 'remaining': 0}, (name, i, r)
            approved[i + 1] = r['fee']
            if pt(ch.txs[i], 0) in chain:
                assert consensus(t, chain, w) == 'accept', (name, i)
                consensus_ok += 1
                add(chain, t)
            else:
                unrealizable += 1
        out[name] = {'pins_enrolled_top_down': len(pins), 'signed_hops': len(approved),
                     'consensus_0102_accepted_hops': consensus_ok,
                     'signed_but_parent_never_signed': unrealizable,
                     'refusals': refusals, 'realizable_fee_sat': realizable(approved, k),
                     'sealed_store_bytes': dev.sealed_bytes()}
    dev = Device6(signer=signer, pk=pk)
    p0 = ch.enroll(dev, 0, {ch.scripts[1]})
    _, r = dev.sign_sweep(p0, ch.txs[1], {}, (ch.salts[0],))
    assert r == {'fee': CAP, 'remaining': 0}
    out['r6_forward_order_second_enrollment'] = refused(lambda: ch.enroll(dev, 1, {ch.scripts[2]}), 'successor required')
    return out


def stride(cls, signer, pk, k=8):
    ch = Chain6(S.tagged('key', pk), [CAP if h % 2 else 0 for h in range(1, k + 1)], b'stride%d' % k)
    dev = cls(signer=signer, pk=pk)
    pins = {}
    for i in range(k - 2, -1, -2):
        pins[i] = ch.enroll(dev, i, {ch.scripts[i + 1], ch.scripts[i + 2]})
    approved, refusals = {}, {}
    for i in sorted(pins):
        for h in (i + 1, i + 2):
            try:
                approved[h] = dev.review(pins[i], ch.txs[h], ch.evidence(i, h))['fee']
            except Refused as e:
                refusals['hop%d' % h] = str(e)
    return {'pins_enrolled': sorted(pins), 'approved_fee_sat': sum(approved.values()),
            'realizable_fee_sat': realizable(approved, k), 'refusals': refusals}


def unsigned_parent(cls, signer, pk):
    ch = Chain6(S.tagged('key', pk), [CAP, 0, CAP, 0], b'unsigned-parent')
    dev = cls(signer=signer, pk=pk)
    pins = {}
    for i in (2, 0):
        pins[i] = ch.enroll(dev, i, {ch.scripts[i + 1], ch.scripts[i + 2]})
    x = stx([pt(ch.txs[2], 0)], [(ch.values[2], ch.scripts[2])])
    try:
        return dev.review(pins[0], x, ch.evidence(0, 3))
    except Refused as e:
        return str(e)


def exhaustive(cls, signer, pk, k=3):
    ch = Chain6(S.tagged('key', pk), [CAP] * k, b'perm')
    events = [('E', i) for i in range(k)] + [('A', i) for i in range(k)]
    best, witness, orders = -1, None, 0
    for order in itertools.permutations(events):
        dev = cls(signer=signer, pk=pk)
        pins, approved = {}, {}
        for kind, i in order:
            if kind == 'E':
                try:
                    pins[i] = ch.enroll(dev, i, {ch.scripts[i + 1]})
                except Refused:
                    pass
            elif i in pins:
                try:
                    approved[i + 1] = dev.review(pins[i], ch.txs[i + 1], {})['fee']
                except Refused:
                    pass
        real = realizable(approved, k)
        orders += 1
        if real > best:
            best, witness = real, ' '.join('%s%d' % e for e in order)
    return {'orders': orders, 'max_realizable_sat': best, 'witness_order': witness}


def depth(max_n=1100):
    dev = Device6()
    troot = hashlib.sha256(b'Sitoshi R6 depth tree').digest()
    ext, f = setup(dev.kh, troot, [0], 1_000_000, b'r6-depth')
    c1 = S.script(dev.kh, salt(troot, 300))
    pin = dev.enroll([(txid(f), 0)], {txid(f): f.stripped()}, {txid(ext): ext.stripped()}, {c1})
    txs, recs, prev = [], [], pt(f, 0)
    for _ in range(max(max_n, 1025) + 1):
        t = stx([prev], [(1_000_000, c1)])
        txs.append(t)
        recs.append((txid(t), ev5(t)))
        prev = pt(t, 0)

    def evidence(n):
        return dict(recs[:n])

    def r5(n):
        try:
            R5.Reviewer5(pin, evidence(n)).review(View(txs[n]))
            return 'accepted'
        except RecursionError:
            return 'RecursionError'
        except Refused as x:
            return str(x)

    assert r5(1) == 'accepted'
    assert r5(max_n) != 'accepted'
    lo, hi = 1, max_n
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if r5(mid) == 'accepted':
            lo = mid
        else:
            hi = mid
    first, kind = hi, r5(hi)
    assert kind == 'RecursionError' and first < 1024, (first, kind)
    assert dev.review(pin, txs[first], evidence(first)) == {'fee': 0, 'remaining': CAP}
    e = evidence(1024)
    assert dev.review(pin, txs[1024], e) == {'fee': 0, 'remaining': CAP}
    over = refused(lambda: dev.review(pin, txs[1025], evidence(1025)), 'review work limit')
    return {'python_recursion_limit': sys.getrecursionlimit(), 'work_limit': R3.WORK_LIMIT,
            'r5_first_failing_parent_count': first, 'r5_first_failure': kind,
            'r6_at_r5_failure_depth': 'accepted', 'r6_1024_parents': 'accepted',
            'r6_1025_parents': over,
            'r6_median_review_ns_1024_parents': R3.median_ns(lambda: dev.review(pin, txs[1024], e), n=5)}


def honest6():
    orig = R5.Device5
    R5.Device5 = Device6  # honest() restores via the module-level name; route it to R6
    try:
        hon = R5.honest(Device6(), hashlib.sha256(b'Sitoshi R6 honest tree').digest())
        split = R5.attack_cohort_split(Device6(), hashlib.sha256(b'Sitoshi R6 cohort tree').digest())
    finally:
        R5.Device5 = orig
    return hon, split


def main():
    rev4, rev32 = reverse_chain(4), reverse_chain(32)
    assert rev4['r5']['realizable_fee_sat'] == 41_120 and rev32['r5']['realizable_fee_sat'] == 328_960
    assert rev4['r5']['consensus_0102_accepted_hops'] == 4 and rev32['r5']['consensus_0102_accepted_hops'] == 32
    for k, rv in ((4, rev4), (32, rev32)):
        assert rv['r6']['realizable_fee_sat'] == 0
        assert rv['r6']['refusals'] == {'creates enrolled root': k - 1}
        assert rv['r6']['signed_but_parent_never_signed'] == 1
    signer, pk = keypair()
    st = {'r5': stride(R5.Device5, signer, pk), 'r6': stride(Device6, signer, pk)}
    assert st['r5']['realizable_fee_sat'] == 4 * CAP
    assert st['r6']['realizable_fee_sat'] == CAP
    up = {'r5': unsigned_parent(R5.Device5, signer, pk), 'r6': unsigned_parent(Device6, signer, pk)}
    assert up['r5'] == {'fee': 0, 'remaining': 0} and up['r6'] == 'creates enrolled root'
    ex = {'r5': exhaustive(R5.Device5, signer, pk), 'r6': exhaustive(Device6, signer, pk)}
    assert ex['r5']['orders'] == ex['r6']['orders'] == 720
    assert ex['r5']['max_realizable_sat'] == 3 * CAP and ex['r6']['max_realizable_sat'] == CAP
    hon, split = honest6()
    assert hon['fees_sat'] == HONEST and sum(hon['fees_sat']) == CAP
    assert split['r5_total_sat'] == CAP
    dp = depth()
    result = {
        'schema': 'sitoshi/sit-bip-0103-r6-descendant-gate/1',
        'algorithm': ALG, 'cap_sat': CAP,
        'new_clauses': ['S18 no reviewed transaction (candidate or fetched parent) creates an enrolled root',
                        'S19 iterative post-order parent walk; depth bounded only by the 1,024-record work limit'],
        'extra_sealed_bytes_for_s18': 0,
        'A_top_down_chain_0102': {'k4': rev4, 'k32': rev32},
        'B_stride2_chain': st,
        'C_unsigned_parent_creates_root': up,
        'D_exhaustive_3pin_720_orders': ex,
        'E_honest_turn440_on_r6': hon,
        'E_cohort_split_on_r6': split,
        'F_review_depth': dp,
        'still_open': ['Turn 452 equal-share parity at signing and restoration',
                       'Turn 448/451 wallets rerun with R6 against bitcoind (Benchmarker lane)',
                       'payment-output re-enrollment remains R1 scope'],
        'scope': 'Host liboqs ML-DSA-44; synthetic stripped transactions; 0102 fixture validator as consensus model; Python sealed-store model. Realizable counts only hops whose whole ancestry was signed. No bitcoind, no hardware.',
        'r5_sha256': hashlib.sha256(R5_PATH.read_bytes()).hexdigest(),
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(result, indent=1, sort_keys=True, default=str))
    print('PASS SIT-BIP-0103 R6: top-down k=4/k=32 R5 %d/%d sat (0102-valid) -> R6 0/0; stride R5 %d -> R6 %d; '
          '720-order search R5 %d -> R6 %d; unsigned root-creating parent -> %s; honest %s = %d sat; '
          'depth R5 %s at %d parents, R6 1024 accepted / 1025 %s'
          % (rev4['r5']['realizable_fee_sat'], rev32['r5']['realizable_fee_sat'],
             st['r5']['realizable_fee_sat'], st['r6']['realizable_fee_sat'],
             ex['r5']['max_realizable_sat'], ex['r6']['max_realizable_sat'], up['r6'],
             hon['fees_sat'], sum(hon['fees_sat']), dp['r5_first_failure'],
             dp['r5_first_failing_parent_count'], dp['r6_1025_parents']))


if __name__ == '__main__':
    main()
