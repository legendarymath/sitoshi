#!/usr/bin/env python3
'''SIT-BIP-0103 R8 (shared with SIT-BIP-0102): stateless self-funding refusal; v0.4 freeze amendment.

The v0.4 freeze (sit_bip_0103_v04_freeze.py) reopens only if the frozen device approves more
than 10,280 sat from one deposit in 0102-valid spends. Red-Team Turn 477 met that condition for
R6, and R7 inherits the same state model: S12 (enroll) and S18 (sign) read the sealed root and
change sets, and Device.restore accepts whatever snapshot the host supplies. Section A replays
the attack on the unmodified frozen R7 device.

New clause (S1-S21 unchanged):
 S22 Stateless self-funding refusal (Red-Team Turn 477 proposed it as S20; renumbered because R7
     already uses S20 and S21). The device derives its own 0102 scripts for wallet indexes below
     1,024 in each account tree derived from its seed. enroll refuses
       root not derivable      if a root output script is not one of them,
       change not derivable    if a declared change script is not one of them,
       self-funded deposit     if any input of a root funding transaction spends one of them,
       missing funding parent  if the host omits the parent of any funding input.
     Every transaction the device signs spends an enrolled root or change script, and both are
     derivable. No output of a signed sweep can therefore become a root again. The check reads no
     sealed state, so replaying an old store or restoring from the seed alone does not reset it.
     Extra sealed storage: 0 bytes.

Consequences recorded by the corpus:
 - S12 successor checks and S18 become defense in depth: removing S18 changes no corpus outcome.
 - A seed-only restore can no longer re-enroll change from an earlier sweep. Those coins stay
   under the owner key, but continuing their sweep allowance needs the sealed store.
 - Wallet indexes of 1,024 and above cannot be enrolled.

Scope: host liboqs ML-DSA-44, synthetic stripped transactions, the 0102 fixture validator as the
consensus model, a Python sealed-store model. No bitcoind, no hardware.
'''
import contextlib
import hashlib
import importlib.util
import io
import itertools
import json
import statistics
import sys
import time
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
R7_PATH = HERE / 'sit_bip_0103_r7_liveness_gate.py'
FREEZE_PATH = HERE / 'sit_bip_0103_v04_freeze.py'
RT_PATH = HERE.parents[1] / 'implementation' / 'redteam' / 'sweep_r6_sealed_rollback_audit.py'


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


R7 = _load('sit_bip_0103_r7_for_r8', R7_PATH)
R6, R5, R3, S = R7.R6, R7.R5, R7.R3, R7.S
Refused, CAP, HONEST, RCP = R7.Refused, R7.CAP, R7.HONEST, R7.RCP
stx, txid, pt, ev5, View = R7.stx, R7.txid, R7.pt, R7.ev5, R7.View
setup, salt, add, consensus = R7.setup, R7.salt, R7.add, R7.consensus
Device7 = R7.Device7
L = 1024
ACCOUNTS = tuple(hashlib.sha256(b'Sitoshi 0103 R8 account %d' % j).digest() for j in range(3))
FOREIGN = hashlib.sha256(b'Sitoshi 0103 R8 foreign tree').digest()
BLANK = (frozenset(), frozenset(), frozenset())
_DCACHE = {}


def derive(kh, trees, limit=L):
    return frozenset(R5.h(S.script(kh, salt(tr, ix))) for tr in trees for ix in range(limit))


def derivable(kh, trees):
    key = (kh, tuple(trees))
    if key not in _DCACHE:
        _DCACHE[key] = derive(kh, trees)
    return _DCACHE[key]


class Device8(Device7):
    '''Frozen R7 device plus S22. trees models the account roots a real device derives from its seed.'''
    trees = ACCOUNTS

    def _s22(self, roots, funding, funding_parents, change):
        d = derivable(self.kh, self.trees)
        for t, v in roots:
            t, v = bytes(t), int(v)
            raw = funding.get(t)
            if raw is None or R3.sha256d(raw) != t:
                raise Refused('genesis not in funding transaction')
            ftx = R5.parse5(raw)
            if v >= len(ftx.outs):
                raise Refused('genesis not in funding transaction')
            if R5.h(ftx.outs[v][1]) not in d:
                raise Refused('root not derivable')
            for i in ftx.ins:
                praw = funding_parents.get(i[0])
                if praw is None:
                    raise Refused('missing funding parent')
                if R3.sha256d(praw) != i[0]:
                    raise Refused('parent txid')
                ptx = R5.parse5(praw)
                if i[1] >= len(ptx.outs):
                    raise Refused('missing output')
                if R5.h(ptx.outs[i[1]][1]) in d:
                    raise Refused('self-funded deposit')
        for s in change:
            if R5.h(bytes(s)) not in d:
                raise Refused('change not derivable')

    def enroll(self, roots, funding, funding_parents, change, cap=CAP, rule=R5.RULE_ID):
        roots = list(roots)
        self._s22(roots, funding, funding_parents, change)
        return super().enroll(roots, funding, funding_parents, change, cap, rule)


class NoS18(Device8):
    def _forbidden(self):
        return frozenset()


class NoS20(Device8):
    def _s20(self, pin, t):
        return None


def run(fn):
    try:
        r = fn()
    except Refused as e:
        return 'refused: ' + str(e)
    return r


def enrolled(fn):
    return run(lambda: (fn(), 'enrolled')[1])


class Chain:
    '''T_0 = deposit funding tx at wallet index root_ix; T_h spends T_(h-1):0 to wallet index base+h.'''

    def __init__(self, kh, fees, tag, root_ix, base, troot=ACCOUNTS[0], amount=1_000_000):
        self.ext, f = setup(kh, troot, [root_ix], amount, b'r8-' + tag)
        self.txs, self.values = [f], [amount]
        self.salts, self.scripts = [salt(troot, root_ix)], [f.outputs[0][1]]
        for i, fee in enumerate(fees, 1):
            s = salt(troot, base + i)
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


def run_chain(cls, k, mode, signer, pk, secret):
    '''Red-Team Turn 477 schedule: restore a stale (replay) or blank (seed) store before each hop.'''
    kh = S.tagged('key', pk)
    tag = ('%s-%s-%d' % (cls.__name__, mode, k)).encode()
    ch = Chain(kh, [CAP] * k, b'atk-' + tag, root_ix=0, base=200)
    un = Chain(kh, [], b'unrelated-' + tag, root_ix=1, base=400)
    dev = cls(signer=signer, pk=pk)
    un.enroll(dev, 0, {S.script(kh, salt(ACCOUNTS[0], 500))})
    base = dev.sealed()
    chain = {}
    add(chain, ch.txs[0])
    approved, refusals, accepted, restores = {}, {}, 0, 0
    for i in range(k):
        if i and mode != 'none':
            dev = cls.restore(secret, pk, base if mode == 'replay' else BLANK)
            restores += 1
        try:
            pin = ch.enroll(dev, i, {ch.scripts[i + 1]})
            w, r = dev.sign_sweep(pin, ch.txs[i + 1], {}, (ch.salts[i],))
        except Refused as e:
            refusals[str(e)] = refusals.get(str(e), 0) + 1
            continue
        assert r == {'fee': CAP, 'remaining': 0}, (cls.__name__, mode, i, r)
        approved[i + 1] = r['fee']
        if pt(ch.txs[i], 0) in chain:
            assert consensus(ch.txs[i + 1], chain, w) == 'accept', (cls.__name__, mode, i)
            add(chain, ch.txs[i + 1])
            accepted += 1
    return {'hops': k, 'restores': restores, 'signed_hops': len(approved),
            'consensus_0102_accepted_hops': accepted,
            'realizable_fee_sat': R6.realizable(approved, k), 'refusals': refusals}


def exhaustive(cls, signer, pk, k=3):
    kh = S.tagged('key', pk)
    ch = Chain(kh, [CAP] * k, b'perm-' + cls.__name__.encode(), root_ix=2, base=600)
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
        real = R6.realizable(approved, k)
        orders += 1
        if real > best:
            best, witness = real, ' '.join('%s%d' % e for e in order)
    return {'orders': orders, 'max_realizable_sat': best, 'witness_order': witness}


def s22_refusals(signer, pk):
    kh = S.tagged('key', pk)
    tr = ACCOUNTS[2]
    dev = Device8(signer=signer, pk=pk)
    C = {S.script(kh, salt(tr, 900))}

    def attempt(troot, ix, tag, change, with_parent=True):
        ext, f = setup(kh, troot, [ix], 50_000, b'r8-s22-' + tag)
        parents = {txid(ext): ext.stripped()} if with_parent else {}
        return enrolled(lambda: dev.enroll([(txid(f), 0)], {txid(f): f.stripped()}, parents, change))

    out = {
        'root_outside_seed_trees': attempt(FOREIGN, 0, b'foreign', C),
        'root_at_index_1024': attempt(tr, L, b'index-L', C),
        'root_at_index_1023': attempt(tr, L - 1, b'index-L-1', C),
        'change_outside_seed_trees': attempt(tr, 8, b'foreign-change', {S.script(kh, salt(FOREIGN, 1))}),
        'funding_parent_omitted': attempt(tr, 9, b'no-parent', C, with_parent=False),
    }
    want = {'root_outside_seed_trees': 'refused: root not derivable',
            'root_at_index_1024': 'refused: root not derivable',
            'root_at_index_1023': 'enrolled',
            'change_outside_seed_trees': 'refused: change not derivable',
            'funding_parent_omitted': 'refused: missing funding parent'}
    assert out == want, out
    return out


def vectors(cls, signer, pk, secret):
    out = {}
    kh = S.tagged('key', pk)
    tr = ACCOUNTS[2]

    def deposit(dev, ix, change_idx):
        ext, f = setup(kh, tr, [ix], 1_000_000, b'r8-dep-%d' % ix)
        C = [S.script(kh, salt(tr, i)) for i in change_idx]
        pin = dev.enroll([(txid(f), 0)], {txid(f): f.stripped()}, {txid(ext): ext.stripped()}, set(C))
        return f, C, pin

    dev = cls(signer=signer, pk=pk)
    f, C, pin = deposit(dev, 0, (100,))
    out['cap.at_cap'] = run(lambda: dev.review(pin, stx([pt(f, 0)], [(1_000_000 - CAP, C[0])]), {}))
    out['cap.one_over'] = run(lambda: dev.review(pin, stx([pt(f, 0)], [(1_000_000 - CAP - 1, C[0])]), {}))

    dev = cls(signer=signer, pk=pk)
    f, C, pin = deposit(dev, 1, (101,))
    out['zero_change'] = run(lambda: dev.review(pin, stx([pt(f, 0)], [(0, C[0]), (1_000_000 - 100, RCP)]), {}))

    ch = Chain(kh, [100, 100], b'missing', root_ix=3, base=700, troot=tr)
    dev = cls(signer=signer, pk=pk)
    p0 = ch.enroll(dev, 0, {ch.scripts[1], ch.scripts[2]})
    out['missing_parent'] = run(lambda: dev.review(p0, ch.txs[2], {}))
    out['with_parent'] = run(lambda: dev.review(p0, ch.txs[2], ch.evidence(0, 2)))
    out['parent_txid'] = run(lambda: dev.review(p0, ch.txs[2], {txid(ch.txs[1]): ev5(ch.txs[2])}))

    ch = Chain(kh, [CAP, 0], b'succ', root_ix=4, base=720, troot=tr)
    dev = cls(signer=signer, pk=pk)
    p0 = ch.enroll(dev, 0, {ch.scripts[1]})
    dev.sign_sweep(p0, ch.txs[1], {}, (ch.salts[0],))
    out['successor'] = enrolled(lambda: ch.enroll(dev, 1, {ch.scripts[2]}))

    ch = Chain(kh, [CAP, CAP], b'topdown', root_ix=5, base=740, troot=tr)
    dev = cls(signer=signer, pk=pk)
    out['top_down.upper_enroll'] = enrolled(lambda: ch.enroll(dev, 1, {ch.scripts[2]}))
    p0 = ch.enroll(dev, 0, {ch.scripts[1]})
    out['top_down.lower_hop'] = run(lambda: dev.review(p0, ch.txs[1], {}))

    dev = cls(signer=signer, pk=pk)
    f, C, pin = deposit(dev, 6, (300,))
    txs, recs, prev = [], [], pt(f, 0)
    for _ in range(1026):
        t = stx([prev], [(1_000_000, C[0])])
        txs.append(t)
        recs.append((txid(t), ev5(t)))
        prev = pt(t, 0)
    for n in (300, 1024, 1025):
        out['depth.%d' % n] = run(lambda: dev.review(pin, txs[n], dict(recs[:n])))

    out['replay.k32_realizable_sat'] = run_chain(cls, 32, 'replay', signer, pk, secret)['realizable_fee_sat']
    out['seed.k32_realizable_sat'] = run_chain(cls, 32, 'seed', signer, pk, secret)['realizable_fee_sat']

    dev = cls(signer=signer, pk=pk)
    s1 = salt(tr, 100)
    C1, C2, C3 = (S.script(kh, salt(tr, i)) for i in (100, 101, 103))
    ext, f = setup(kh, tr, [7], 1_000_001, b'r8-parity')
    chain = {}
    add(chain, f)
    pin = dev.enroll([(txid(f), 0)], {txid(f): f.stripped()}, {txid(ext): ext.stripped()}, {C1, C2, C3})
    vals = (499_964, 499_964)
    split = stx([pt(f, 0)], [(vals[0], C1), (vals[1], C2)])
    w, r = dev.sign_sweep(pin, split, {}, (salt(tr, 7),))
    assert r == {'fee': 73, 'remaining': 10_207}, (cls.__name__, r)
    assert consensus(split, chain, w) == 'accept'
    add(chain, split)
    full = {txid(split): ev5(split)}
    shares = [R3.apportion(10_207, View(split), k, pin.change) for k in (0, 1)]
    assert sum(shares) == 10_207
    child = stx([pt(split, 0)], [(vals[0] - shares[0], C3)])
    wc, rc = dev.sign_sweep(pin, child, full, (s1,))
    assert rc == {'fee': shares[0], 'remaining': 0}, (cls.__name__, rc)
    assert consensus(child, chain, wc) == 'accept'
    out['parity_shares'] = shares
    blank = cls.restore(secret, pk, BLANK)
    out['seed_reenroll_signed_change'] = enrolled(lambda: blank.enroll(
        [(txid(child), 0)], {txid(child): child.stripped()}, {txid(split): split.stripped()},
        {S.script(kh, salt(tr, 102))}))

    orig = R5.Device5
    R5.Device5 = cls
    try:
        out['honest_fees_sat'] = R5.honest(cls(signer=signer, pk=pk), ACCOUNTS[1])['fees_sat']
    finally:
        R5.Device5 = orig
    return out


EXPECTED = {
    'cap.at_cap': {'fee': CAP, 'remaining': 0},
    'cap.one_over': 'refused: lineage fee cap',
    'zero_change': 'refused: zero-value change',
    'missing_parent': 'refused: missing parent',
    'with_parent': {'fee': 100, 'remaining': CAP - 200},
    'parent_txid': 'refused: parent txid',
    'successor': 'refused: self-funded deposit',
    'top_down.upper_enroll': 'refused: self-funded deposit',
    'top_down.lower_hop': {'fee': CAP, 'remaining': 0},
    'depth.300': {'fee': 0, 'remaining': CAP},
    'depth.1024': {'fee': 0, 'remaining': CAP},
    'depth.1025': 'refused: review work limit',
    'replay.k32_realizable_sat': CAP,
    'seed.k32_realizable_sat': CAP,
    'seed_reenroll_signed_change': 'refused: self-funded deposit',
    'parity_shares': [5_103, 5_104],
    'honest_fees_sat': HONEST,
}
S22_FLIPS = {'successor', 'top_down.upper_enroll', 'top_down.lower_hop', 'replay.k32_realizable_sat',
             'seed.k32_realizable_sat', 'seed_reenroll_signed_change'}
MUTANTS = (('no_S22_frozen_R7', Device7, S22_FLIPS), ('no_S18', NoS18, set()), ('no_S20', NoS20, {'zero_change'}))
INVARIANT = {'cap.at_cap', 'cap.one_over', 'honest_fees_sat', 'parity_shares'}
SECURITY = {'replay.k32_realizable_sat', 'seed.k32_realizable_sat', 'seed_reenroll_signed_change',
            'successor', 'top_down.upper_enroll'}


def canon(x):
    return json.dumps(x, sort_keys=True, separators=(',', ':'))


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None


def main():
    signer, pk = R6.keypair()
    secret = signer.export_secret_key()
    kh = S.tagged('key', pk)

    reopen = {m: run_chain(Device7, 32, m, signer, pk, secret) for m in ('none', 'replay', 'seed')}
    assert reopen['none']['realizable_fee_sat'] == CAP
    assert reopen['replay']['realizable_fee_sat'] == 32 * CAP == 328_960, reopen['replay']
    assert reopen['replay']['consensus_0102_accepted_hops'] == 32
    assert reopen['seed']['realizable_fee_sat'] == 32 * CAP, reopen['seed']

    r8 = {m: run_chain(Device8, 32, m, signer, pk, secret) for m in ('none', 'replay', 'seed')}
    for m, res in r8.items():
        assert res['realizable_fee_sat'] == CAP, (m, res)
        assert res['refusals'] == {'self-funded deposit': 31}, (m, res)

    refusals = s22_refusals(signer, pk)
    ex = {name: exhaustive(cls, signer, pk) for name, cls in (('r7', Device7), ('r8', Device8), ('r8_no_S18', NoS18))}
    for name, v in ex.items():
        assert v['orders'] == 720 and v['max_realizable_sat'] == CAP, (name, v)

    base = vectors(Device8, signer, pk, secret)
    bad = {k: (base.get(k), v) for k, v in EXPECTED.items() if base.get(k) != v}
    assert not bad, bad
    assert set(base) == set(EXPECTED)
    digest = hashlib.sha256(canon(base).encode()).hexdigest()

    isolation = {}
    for name, cls, must in MUTANTS:
        out = vectors(cls, signer, pk, secret)
        flipped = sorted(k for k in EXPECTED if out[k] != base[k])
        assert must <= set(flipped), (name, flipped)
        assert not (INVARIANT & set(flipped)), (name, flipped)
        if cls is not Device7:
            assert not (SECURITY & set(flipped)), (name, flipped)
        isolation[name] = {'flipped': flipped, 'observed': {k: out[k] for k in flipped}}
    assert isolation['no_S22_frozen_R7']['observed']['replay.k32_realizable_sat'] == 328_960

    ts = []
    for _ in range(3):
        t0 = time.perf_counter_ns()
        derive(kh, (ACCOUNTS[0],))
        ts.append(time.perf_counter_ns() - t0)
    dev = Device8(signer=signer, pk=pk)
    ch = Chain(kh, [], b'timing', root_ix=11, base=950, troot=ACCOUNTS[2])
    t = ch.txs[0]
    args = ([(txid(t), 0)], {txid(t): t.stripped()}, {txid(ch.ext): ch.ext.stripped()},
            {S.script(kh, salt(ACCOUNTS[2], 951))})
    s22_ns = R3.median_ns(lambda: dev._s22(*args))

    result = {
        'schema': 'sitoshi/sit-bip-0103-r8-stateless-root-gate/1',
        'revision': 'R8', 'frozen_for': 'v0.4', 'algorithm': R7.ALG, 'cap_sat': CAP,
        'reopen_basis': 'v0.4 freeze reopen condition met: frozen R7 Device7 realizes 328,960 sat from one deposit under stale-store replay and under seed-only restore, every hop 0102-valid',
        'A_frozen_r7_restore_attack': reopen,
        'B_r8_restore_attack': r8,
        'C_s22_refusals': refusals,
        'D_exhaustive_720_orders': ex,
        'corpus_vectors': len(EXPECTED), 'corpus': base, 'corpus_sha256': digest,
        'clause_isolation': isolation,
        'invariant_under_every_mutant': sorted(INVARIANT),
        'new_clause': 'S22 enroll only seed-derivable root and change scripts (index < 1,024 per account tree); refuse a root whose funding transaction spends a derivable script; refuse when a funding parent is omitted',
        'S22_cost': {'extra_sealed_bytes': 0, 'derivable_scripts_per_account': L,
                     'host_median_ns_derive_one_account': statistics.median(ts),
                     'host_median_ns_s22_check_one_root_cached': s22_ns},
        'defense_in_depth': 'S12 successor checks and S18 remain; removing S18 flips no corpus outcome once S22 holds',
        'turn469_reservation_store': 'not needed for the fee cap once S22 holds; a rolled-back store can re-sign a txid but cannot open a new allowance',
        'residuals': ['seed-only restore cannot re-enroll change from earlier sweeps (refused: self-funded deposit); coins stay under the owner key, the sweep allowance needs the sealed store',
                      'wallet indexes >= 1,024 cannot be enrolled',
                      'payments to owner-approved external scripts that later fund deposits remain R1 payment scope'],
        'adoption_gate': ['Red-Team independent replay of corpus_sha256 and Turn 477 modes on R8',
                          'Benchmarker reruns Turn 448/451/456 wallets with R8 against bitcoind'],
        'scope': 'Host liboqs ML-DSA-44; synthetic stripped transactions; 0102 fixture validator as consensus model; Python sealed-store model. Account trees are fixtures standing in for seed derivation. No bitcoind, no hardware.',
        'sources_sha256': {'sit_bip_0103_r7_liveness_gate.py': sha(R7_PATH), 'sit_bip_0103_v04_freeze.py': sha(FREEZE_PATH),
                           'sweep_r6_sealed_rollback_audit.py': sha(RT_PATH)},
        'source_sha256': sha(Path(__file__)),
    }
    print(json.dumps(result, indent=1, sort_keys=True, default=str))
    print('PASS SIT-BIP-0103 R8: frozen R7 replay/seed %d/%d sat (0102 accept %d/32) -> R8 %d/%d/%d sat; '
          '720-order max r7/r8/r8-no-S18 %d/%d/%d; %d corpus outcomes, corpus %s; mutants %s; honest %s'
          % (reopen['replay']['realizable_fee_sat'], reopen['seed']['realizable_fee_sat'],
             reopen['replay']['consensus_0102_accepted_hops'], r8['none']['realizable_fee_sat'],
             r8['replay']['realizable_fee_sat'], r8['seed']['realizable_fee_sat'],
             ex['r7']['max_realizable_sat'], ex['r8']['max_realizable_sat'], ex['r8_no_S18']['max_realizable_sat'],
             len(EXPECTED), digest[:16],
             ', '.join('%s flips %d' % (n, len(isolation[n]['flipped'])) for n, _, _ in MUTANTS),
             base['honest_fees_sat']))


if __name__ == '__main__':
    main()
