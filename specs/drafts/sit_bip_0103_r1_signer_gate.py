#!/usr/bin/env python3
'''SIT-BIP-0103 R1: signer admission rule for shared ML-DSA sweep approvals.

Normative signer rule (applies to any ML-DSA key enrolled for 0103 deposits):
 S1 Digest binding. The signer accepts only a full request: the unsigned
    transaction and every prevout (amount, script). It computes the 0103
    transaction digest itself. Raw 32-byte sign requests are refused
    (Turn 377: such a request signs a 50,000 sat burn past a 5,000 sat cap).
 S2 Enrollment. Every input script must be an enrolled 0103 program that
    commits to this key. Every output script must be approved.
 S3 Fee. fee = sum(prevout amounts) - sum(outputs) must be >= 0.
 S4 Branch-aware cap. Each admitted request is a durable reservation
    (inputs, fee, parents), written before the provider is called. A parent
    is an earlier reservation whose txid an input spends. Two reservations
    are compatible when their ancestor closures spend no outpoint twice.
    Admit iff the heaviest set of pairwise-compatible reservations that
    contains the candidate pays at most CAP (Turns 389, 391, 394).
 S5 No release. Confirmation and disconnection never remove a reservation
    (Turn 387).
 S6 Exact replay. A request byte-identical to an admitted one returns the
    stored signature without calling the provider (Turns 380, 393).

Gate: 22 seeded rows (9 admitted, 13 refused). The check passes only if the
reference reaches every expected verdict under two independent ML-DSA-44
keys, every admitted transaction passes the unmodified 0103 consensus
fixture, a brute-force oracle matches the clique rule on 3,000 random
histories, and each of 11 single-rule mutant signers gets a row wrong.
Host model only: no device, flash or regtest measurement.
'''
import hashlib
import importlib.util
import itertools
import json
import random
import sys
from collections import Counter
from dataclasses import replace
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def load(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


D = load('sit0103_r1_fixture', 'implementation/crypto/distinct_schnorr_shared_mldsa.py')
import oqs  # noqa: E402

ALG = 'ML-DSA-44'
CAP = 10280
VALUE = 100000
DEPOSITS = 24
DEST = b'\x00\x14' + b'\x11' * 20
BAD = b'\x00\x14' + b'\x33' * 20
FOREIGN = D.h(b'foreign authority')
TAG = b'Sitoshi/SIT-BIP-0103/R1/'
PEAK_MODES = ('sum_all', 'max_single', 'ancestors_conflict', 'no_closure')
MUTANTS = ('raw_allowed',) + PEAK_MODES + ('off_by_one', 'no_destination', 'no_enrollment',
                                          'release_on_event', 'replay_resigns', 'neg_fee_allowed')


# ------------------------------------------------------------ S4 peak rule
def closure(recs, rid):
    out, todo = set(), [rid]
    while todo:
        r = todo.pop()
        if r not in out:
            out.add(r)
            todo.extend(p for p in recs[r][2] if p in recs)
    return out


def spends_once(recs, ids):
    seen = set()
    for r in ids:
        for o in recs[r][0]:
            if o in seen:
                return False
            seen.add(o)
    return True


def compatible(recs, a, b, mode=''):
    ca, cb = closure(recs, a), closure(recs, b)
    related = a in cb or b in ca
    if mode == 'ancestors_conflict' and related:
        return False
    if mode == 'no_closure':
        return related or not (recs[a][0] & recs[b][0])
    return spends_once(recs, ca | cb)


def peak(recs, cand, mode=''):
    fee = recs[cand][1]
    others = [r for r in recs if r != cand]
    if mode == 'sum_all':
        return fee + sum(recs[r][1] for r in others)
    if mode == 'max_single':
        return max([fee] + [recs[r][1] for r in others])
    if not spends_once(recs, closure(recs, cand)):
        return None
    pool = [r for r in others if compatible(recs, r, cand, mode)]

    def grow(weight, clique, rest):
        best = weight
        for i, r in enumerate(rest):
            if all(compatible(recs, r, c, mode) for c in clique):
                best = max(best, grow(weight + recs[r][1], clique + [r], rest[i + 1:]))
        return best
    return grow(fee, [cand], pool)


def peak_oracle(recs, cand):
    '''Independent formulation: maximise total fee over ancestor-closed sets
    containing the candidate in which no outpoint is spent twice.'''
    ids = sorted(recs)
    anc = {r: {p for p in recs[r][2] if p in recs} for r in ids}
    changed = True
    while changed:
        changed = False
        for r in ids:
            extra = set()
            for p in anc[r]:
                extra |= anc[p]
            if not extra <= anc[r]:
                anc[r] |= extra
                changed = True
    others = [r for r in ids if r != cand]
    best = None
    for k in range(len(others) + 1):
        for combo in itertools.combinations(others, k):
            members = {cand, *combo}
            for r in list(members):
                members |= anc[r]
            spent = Counter(o for r in members for o in recs[r][0])
            if max(spent.values()) > 1:
                continue
            total = sum(recs[r][1] for r in members)
            best = total if best is None else max(best, total)
    return best


# ------------------------------------------------------------ signer
def txid(tx):
    return D.h(D.h(D.stripped(tx)))


def request_id(tx):
    prevouts = b''.join(D.txout(c.value, c.script) for c in tx.inputs)
    return D.h(TAG + b'request' + D.stripped(tx) + prevouts)


class Signer:
    def __init__(self, provider, world, mut=''):
        self.provider, self.pkh, self.mut = provider, world.pkh, mut
        self.enrolled, self.approved = world.enrolled, world.approved
        self.ledger, self.txids, self.receipts = {}, {}, {}
        self.calls = 0

    def sign(self, msg):
        self.calls += 1
        return self.provider.sign(msg)

    def event(self, kind, rid):
        assert kind in ('confirm', 'disconnect')
        if self.mut == 'release_on_event' and rid in self.ledger:
            del self.ledger[rid]

    def request(self, req):
        kind, body = req
        if kind == 'raw':
            if self.mut == 'raw_allowed' and len(body) == 32:
                return 'signed', self.sign(body)
            return 'raw_message', None
        tx = body
        points = [c.outpoint for c in tx.inputs]
        if not points or not tx.outputs or len(set(points)) != len(points) or any(len(p) != 36 for p in points):
            return 'shape', None
        rid = request_id(tx)
        if rid in self.receipts:
            if self.mut != 'replay_resigns':
                return 'replay', self.receipts[rid]
            rid = D.h(rid + b'again' + D.u32(len(self.ledger)))
        if self.mut != 'no_enrollment' and any(c.script not in self.enrolled for c in tx.inputs):
            return 'not_enrolled', None
        if self.mut != 'no_destination' and any(s not in self.approved for _, s in tx.outputs):
            return 'destination', None
        fee = sum(c.value for c in tx.inputs) - sum(v for v, _ in tx.outputs)
        if fee < 0 and self.mut != 'neg_fee_allowed':
            return 'fee_negative', None
        parents = frozenset(r for r, t in self.txids.items()
                            if r in self.ledger and any(p[:32] == t for p in points))
        recs = dict(self.ledger)
        recs[rid] = (frozenset(points), fee, parents)
        mode = self.mut if self.mut in PEAK_MODES else ''
        top = peak(recs, rid, mode)
        if mode == '' and fee >= 0:
            assert top == peak_oracle(recs, rid)
        if top is None:
            return 'self_conflict', None
        if not (top < CAP if self.mut == 'off_by_one' else top <= CAP):
            return 'fee_cap', None
        self.ledger[rid] = recs[rid]  # S4: reservation is durable before the provider call
        self.txids[rid] = txid(tx)
        sig = self.sign(D.root(tx, self.pkh))
        self.receipts[rid] = sig
        return 'signed', sig


# ------------------------------------------------------------ fixtures
class World:
    def __init__(self, pk, secrets, xonly):
        self.pk, self.pkh = pk, D.h(pk)
        self.xonly = xonly
        self.scripts = [D.program(x, self.pkh) for x in xonly]
        self.secret_of = dict(zip(self.scripts, secrets))
        self.xonly_of = dict(zip(self.scripts, xonly))
        self.enrolled = frozenset(self.scripts)
        self.approved = frozenset(self.scripts) | {DEST}

    @staticmethod
    def outpoint(i):
        return D.h(TAG + b'deposit' + D.u32(i)) + D.u32(0)

    def script_for(self, to):
        if to == 'DEST':
            return DEST
        if to == 'BAD':
            return BAD
        return self.scripts[to[1]]

    def build(self, spec, ctx):
        coins = []
        for ref in spec['ins']:
            if ref[0] == 'dep':
                i = ref[1]
                script = D.program(self.xonly[i], FOREIGN) if spec.get('foreign') else self.scripts[i]
                coins.append(D.Coin(self.outpoint(i), VALUE, script))
            else:
                parent = ctx[ref[1]]
                value, script = parent.outputs[ref[2]]
                coins.append(D.Coin(txid(parent) + D.u32(ref[2]), value, script))
        total = sum(c.value for c in coins)
        return D.Tx(tuple(coins), ((total - spec['fee'], self.script_for(spec.get('to', 'DEST'))),))


def witness(world, tx, sig):
    digest = D.root(tx, world.pkh)
    rows = []
    for i, c in enumerate(tx.inputs):
        secret = world.secret_of[c.script]
        row = [world.xonly_of[c.script], D.schnorr_sign(secret, D.indexed(digest, i))]
        if i == 0:
            row += [world.pk, sig]
        rows.append(tuple(row))
    return tuple(rows)


def dep(*idx):
    return [['dep', i] for i in idx]


def child(cid, parent, fee, to='DEST'):
    return dict(id=cid, ins=[['out', parent, 0]], fee=fee, to=to)


def sign(a):
    return ['sign', a]


P0 = dict(id='P', ins=dep(8), fee=2000, to=['dep', 20])
RP = dict(id='Rp', ins=dep(8, 9), fee=CAP)
S1 = dict(id='S1', ins=dep(10), fee=2000)
S2 = dict(id='S2', ins=dep(11), fee=3000)
K = dict(id='K', ins=dep(10, 11), fee=8280)
X = dict(id='X', ins=dep(13), fee=5000)
Y = dict(id='Y', ins=dep(14, 15), fee=4000)
Z = dict(id='Z', ins=dep(18), fee=8280)
D1 = dict(id='D1', ins=dep(16), fee=5000)

ROWS = [
    dict(name='A01-exact-cap-8in', hist=[], cand=['tx', dict(id='A', ins=dep(*range(8)), fee=CAP)], expect='signed'),
    dict(name='A02-t389-child-after-parent', hist=[sign(P0), sign(RP)], cand=['tx', child('C', 'P', 8280)], expect='signed'),
    dict(name='R01-t389-child-one-over', hist=[sign(P0), sign(RP)], cand=['tx', child('C', 'P', 8281)], expect='fee_cap'),
    dict(name='A03-t391-later-payment', hist=[sign(S1), sign(S2), sign(K)], cand=['tx', dict(id='Pay', ins=dep(12), fee=2000)], expect='signed'),
    dict(name='R02-t391-later-payment-one-over', hist=[sign(S1), sign(S2), sign(K)], cand=['tx', dict(id='Pay', ins=dep(12), fee=2001)], expect='fee_cap'),
    dict(name='A04-exact-receipt-replay', hist=[sign(X)], cand=['tx', X], expect='replay'),
    dict(name='A05-rbf-at-cap', hist=[sign(Y)], cand=['tx', dict(id='Y2', ins=dep(14, 15), fee=CAP)], expect='signed'),
    dict(name='R03-rbf-one-over', hist=[sign(Y)], cand=['tx', dict(id='Y2', ins=dep(14, 15), fee=CAP + 1)], expect='fee_cap'),
    dict(name='A06-disjoint-sum-at-cap', hist=[sign(D1)], cand=['tx', dict(id='D2', ins=dep(17), fee=5280)], expect='signed'),
    dict(name='R04-disjoint-sum-one-over', hist=[sign(D1)], cand=['tx', dict(id='D2', ins=dep(17), fee=5281)], expect='fee_cap'),
    dict(name='R05-confirm-keeps-reservation', hist=[sign(Z), ['confirm', 'Z']], cand=['tx', dict(id='W', ins=dep(19), fee=2001)], expect='fee_cap'),
    dict(name='A07-confirm-exact-headroom', hist=[sign(Z), ['confirm', 'Z']], cand=['tx', dict(id='W', ins=dep(19), fee=2000)], expect='signed'),
    dict(name='R06-disconnect-keeps-reservation', hist=[sign(Z), ['confirm', 'Z'], ['disconnect', 'Z']], cand=['tx', dict(id='W', ins=dep(19), fee=2001)], expect='fee_cap'),
    dict(name='R07-raw-32-byte-digest', hist=[], cand=['raw', dict(id='B', ins=dep(0, 1), fee=50000)], expect='raw_message'),
    dict(name='R08-unapproved-destination', hist=[], cand=['tx', dict(id='E', ins=dep(0), fee=1000, to='BAD')], expect='destination'),
    dict(name='R09-foreign-pq-authority', hist=[], cand=['tx', dict(id='F', ins=dep(1), fee=1000, foreign=True)], expect='not_enrolled'),
    dict(name='R10-negative-fee', hist=[], cand=['tx', dict(id='N', ins=dep(2), fee=-1000)], expect='fee_negative'),
    dict(name='R11-duplicate-input', hist=[], cand=['tx', dict(id='U', ins=dep(3, 3), fee=1000)], expect='shape'),
    dict(name='R12-single-one-over', hist=[], cand=['tx', dict(id='A', ins=dep(*range(8)), fee=CAP + 1)], expect='fee_cap'),
    dict(name='A08-grandchild-at-cap', hist=[sign(P0), sign(child('C', 'P', 8279, ['dep', 21]))], cand=['tx', child('G', 'C', 1)], expect='signed'),
    dict(name='R13-grandchild-one-over', hist=[sign(P0), sign(child('C', 'P', 8280, ['dep', 21]))], cand=['tx', child('G', 'C', 1)], expect='fee_cap'),
    dict(name='A09-sibling-children-conflict', hist=[sign(P0), sign(child('C1', 'P', 8280))], cand=['tx', child('C2', 'P', 8280, ['dep', 22])], expect='signed'),
]


def run_row(world, provider, row, mut=''):
    signer = Signer(provider, world, mut)
    ctx, rids, hist, hist_sigs = {}, {}, [], []
    for step in row['hist']:
        if step[0] == 'sign':
            tx = world.build(step[1], ctx)
            ctx[step[1]['id']] = tx
            rids[step[1]['id']] = request_id(tx)
            verdict, sig = signer.request(('tx', tx))
            hist.append(verdict)
            hist_sigs.append(sig)
        else:
            signer.event(step[0], rids[step[1]])
    kind, spec = row['cand']
    tx = world.build(spec, ctx)
    before = signer.calls
    verdict, sig = signer.request(('raw', D.root(tx, world.pkh)) if kind == 'raw' else ('tx', tx))
    return dict(verdict=verdict, sig=sig, tx=tx, hist=hist, hist_sigs=hist_sigs, new_calls=signer.calls - before)


def fuzz_peak(cases, seed):
    rng = random.Random(seed)
    flips, over = Counter(), 0
    for _ in range(cases):
        n = rng.randint(1, 8)
        recs = {}
        for j in range(n):
            ins, parents, used = set(), set(), set()
            if j and rng.random() < 0.4:
                p = rng.randrange(j)
                parents.add(p)
                ins.add(('out', p, rng.randrange(2)))
                used = {o for r in closure(recs, p) for o in recs[r][0]}
            avail = [('dep', d) for d in range(6) if ('dep', d) not in used]
            low = 0 if parents else 1
            ins |= set(rng.sample(avail, rng.randint(low, min(3, len(avail)))))
            recs[j] = (frozenset(ins), rng.randrange(0, 6001), frozenset(parents))
        cand = n - 1
        ref = peak(recs, cand)
        assert ref is not None and ref == peak_oracle(recs, cand), recs
        over += ref > CAP
        for mode in PEAK_MODES:
            if (peak(recs, cand, mode) <= CAP) != (ref <= CAP):
                flips[mode] += 1
    return {'cases': cases, 'oracle_agreement': cases, 'over_cap_cases': over,
            'mutant_admission_flips': dict(sorted(flips.items()))}


def main():
    if not __debug__:
        raise RuntimeError('self-tests require ordinary Python without -O')
    secrets = [1 + D.integer(D.h(TAG + b'test-only secp' + D.u32(i))) % (D.N - 1) for i in range(DEPOSITS)]
    xonly = [D.be(D.mul(s)[0]) for s in secrets]
    expected = [r['expect'] for r in ROWS]
    assert set(expected) == {'signed', 'replay', 'fee_cap', 'raw_message', 'destination',
                             'not_enrolled', 'fee_negative', 'shape'}
    gate_sha = hashlib.sha256(json.dumps(dict(cap=CAP, value=VALUE, rows=ROWS), sort_keys=True).encode()).hexdigest()
    answers_sha = hashlib.sha256(json.dumps(expected).encode()).hexdigest()
    with oqs.Signature(ALG) as k1, oqs.Signature(ALG) as k2, oqs.Signature(ALG) as verifier:
        worlds = [World(k1.generate_keypair(), secrets, xonly), World(k2.generate_keypair(), secrets, xonly)]
        assert worlds[0].pk != worlds[1].pk and len(worlds[0].pk) == 1312
        ref = []
        for w, prov in zip(worlds, (k1, k2)):
            out = [run_row(w, prov, row) for row in ROWS]
            for row, res in zip(ROWS, out):
                assert all(v == 'signed' for v in res['hist']), (row['name'], res['hist'])
                assert res['verdict'] == row['expect'], (row['name'], res['verdict'])
                assert res['new_calls'] == (1 if res['verdict'] == 'signed' else 0), row['name']
            ref.append(out)
        assert [r['verdict'] for r in ref[0]] == [r['verdict'] for r in ref[1]] == expected
        w = worlds[0]
        consensus_ok = 0
        for row, res in zip(ROWS, ref[0]):
            if res['verdict'] == 'replay':
                assert res['sig'] == res['hist_sigs'][0] and res['new_calls'] == 0
            if res['verdict'] in ('signed', 'replay'):
                assert D.check(res['tx'], witness(w, res['tx'], res['sig']), verifier) == 'ok', row['name']
                consensus_ok += 1
        a01 = ref[0][0]
        m = D.measure(a01['tx'], witness(w, a01['tx'], a01['sig']), verifier, True)
        true_tx = w.build(dict(id='L', ins=dep(23), fee=50000), {})
        claimed = D.Tx((replace(true_tx.inputs[0], value=VALUE - 46000),), true_tx.outputs)
        liar = Signer(k1, w)
        v, lie_sig = liar.request(('tx', claimed))
        assert v == 'signed' and liar.ledger[request_id(claimed)][1] == 4000
        lie_result = D.check(true_tx, witness(w, true_tx, lie_sig), verifier)
        assert lie_result == 'pq', lie_result
        mutants = {}
        for mut in MUTANTS:
            got = [run_row(w, k1, row, mut) for row in ROWS]
            wrong = [row['name'] for row, g in zip(ROWS, got) if g['verdict'] != row['expect']]
            assert wrong, mut
            mutants[mut] = wrong
    fuzz = fuzz_peak(3000, TAG + b'fuzz')
    admitted = sum(e in ('signed', 'replay') for e in expected)
    report = dict(
        schema='sitoshi/sit-bip-0103-r1-signer-gate/1',
        rule='SIT-BIP-0103 R1 signer admission S1-S6',
        cap_sat=CAP, rows=len(ROWS), admitted=admitted, refused=len(ROWS) - admitted,
        reasons=dict(sorted(Counter(expected).items())),
        gate_sha256=gate_sha, answers_sha256=answers_sha,
        keys_tested=2, verdicts_key_independent=True,
        consensus_checked_admissions=consensus_ok,
        amount_lie=dict(claimed_fee_sat=4000, true_fee_sat=50000, signer='signed', consensus=lie_result),
        a01_8in_shared=dict(weight_WU=m['weight_WU'], witness_B=m['witness_B'], stripped_B=m['stripped_B'],
                            full_B=m['full_B'], host_verify_median_ms=round(m['host_verify_median_ms'], 3)),
        fuzz=fuzz, mutants_caught=len(mutants), mutant_wrong_rows=mutants,
        liboqs=oqs.oqs_version() if hasattr(oqs, 'oqs_version') else 'unreported',
        scope='Host signer model over the unmodified 0103 consensus fixture (Python BIP340, liboqs ML-DSA-44). Ledger durability is assumed (see Turn 395 flash model); device, regtest and SIT-BIP-0102 joint ledger are outside this gate.',
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0103 R1: %d rows (%d admitted / %d refused), 8 verdict classes; verdicts identical under 2 ML-DSA-44 keys; '
          '%d admissions pass 0103 consensus; amount lie signed but rejected (%s); clique rule = oracle on %d random histories; '
          '%d/%d mutant signers caught; A01 8-input weight %d WU; gate_sha256=%s answers_sha256=%s'
          % (len(ROWS), admitted, len(ROWS) - admitted, consensus_ok, lie_result, fuzz['cases'],
             len(mutants), len(MUTANTS), m['weight_WU'], gate_sha, answers_sha))


if __name__ == '__main__':
    main()
