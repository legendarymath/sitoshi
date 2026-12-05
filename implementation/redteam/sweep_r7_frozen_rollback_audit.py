#!/usr/bin/env python3
'''Red-Team independent replay of the frozen SIT-BIP-0103 v0.4 signer (R7) plus the rollback attack.

Turn 478 froze R7 and named a Red-Team replay of its corpus as an adoption gate. The freeze reopens
only if the frozen Device7 approves more than 10,280 sat from one deposit in 0102-valid spends.

Part A  Replays the unmodified freeze corpus: 14 expected outcomes, Turn 452 parity shares, the
        corpus digest (compared with the 16-hex prefix Turn 478 printed) and the three
        clause-removal checks (no_S18, no_S19, no_S20).
Part B  Runs Turn 477's stale-state attack against the frozen R7 Device7. R7's S20 (zero-value
        change) and S21 (receipt per signature) do not touch enrollment. S12/S18 still read the
        sealed root set that restore() accepts from the host, so a host that replays one old snapshot,
        or performs a blank seed-only restore, before each step gets every hop enrolled as a fresh
        deposit.
Part C  Counter-clause S22 (Turn 477 called it 'S20'; renamed here because R7 already uses S20):
        the device enrolls a root only if the root script and every change script derive from its
        own seed at wallet index < L, and refuses a funding transaction that spends such a script.
        It is stateless, so replayed or blank sealed state cannot reopen an allowance.

Scope: unmodified freeze/R7/R6/R5 sources imported by path; host liboqs ML-DSA-44; synthetic
stripped transactions; the 0102 fixture validator as the consensus model. No bitcoind, no hardware,
no secure-element counter.
'''
import contextlib
import hashlib
import importlib.util
import io
import json
import statistics
import sys
import time
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FZ_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0103_v04_freeze.py'
R7_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0103_r7_liveness_gate.py'
TURN478_DIGEST_PREFIX = '6f37777874d7d6c9'
TURN478_R7_SHA256 = '89a28f71dac624e70960e93e025f1f9152cf9c8f534fc9b32eb4a5bf79fd9dd6'


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


FZ = _load('sit_bip_0103_v04_freeze_for_redteam_replay', FZ_PATH)
R7 = FZ.R7
R6, R5, S = R7.R6, R7.R5, R7.S
R3 = R6.R3
Refused, CAP, HONEST = R7.Refused, R7.CAP, R7.HONEST
stx, txid, pt, ev5 = R7.stx, R7.txid, R7.pt, R7.ev5
setup, salt, add, consensus = R7.setup, R7.salt, R7.add, R7.consensus
WALLET = hashlib.sha256(b'Sitoshi redteam R7 frozen rollback wallet').digest()
OTHER = hashlib.sha256(b'Sitoshi redteam R7 foreign tree').digest()
L = 1024
_DCACHE = {}


def derive_set(kh, troot=WALLET, limit=L):
    return frozenset(R5.h(S.script(kh, salt(troot, ix))) for ix in range(limit))


def derivable(kh, troot=WALLET, limit=L):
    key = (kh, troot, limit)
    if key not in _DCACHE:
        _DCACHE[key] = derive_set(kh, troot, limit)
    return _DCACHE[key]


def outcome(fn):
    try:
        fn()
        return 'accepted'
    except Refused as e:
        return str(e)


class Device7S22(R7.Device7):
    '''Frozen R7 plus S22: stateless own-script enrollment and self-funding refusal.'''
    troot = WALLET

    def enroll(self, roots, funding, funding_parents, change, cap=CAP, rule=R5.RULE_ID):
        d = derivable(self.kh, self.troot)
        for t, v in roots:
            t, v = bytes(t), int(v)
            raw = funding.get(t)
            if raw is None or R3.sha256d(raw) != t:
                break
            ftx = R5.parse5(raw)
            if v < len(ftx.outs) and R5.h(ftx.outs[v][1]) not in d:
                raise Refused('root not derivable')
            for i in ftx.ins:
                praw = funding_parents.get(i[0])
                if praw is None or R3.sha256d(praw) != i[0]:
                    continue
                ptx = R5.parse5(praw)
                if i[1] < len(ptx.outs) and R5.h(ptx.outs[i[1]][1]) in d:
                    raise Refused('self-funded deposit')
        for s in change:
            if R5.h(s) not in d:
                raise Refused('change not derivable')
        return super().enroll(roots, funding, funding_parents, change, cap, rule)


class Chain:
    '''T_0 = deposit funding tx at wallet index root_ix; T_h spends T_{h-1}:0 to wallet index base+h.'''

    def __init__(self, kh, fees, tag, root_ix, base, troot=WALLET, amount=1_000_000):
        self.ext, f = setup(kh, troot, [root_ix], amount, b'r7rb-' + tag)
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
    kh = S.tagged('key', pk)
    tag = ('%s-%s-%d' % (cls.__name__, mode, k)).encode()
    ch = Chain(kh, [CAP] * k, b'atk-' + tag, root_ix=0, base=200)
    un = Chain(kh, [], b'unrelated-' + tag, root_ix=1, base=400)
    dev = cls(signer=signer, pk=pk)
    pin_u = un.enroll(dev, 0, {S.script(kh, salt(WALLET, 500))})
    base = dev.sealed()
    blank = (frozenset(), frozenset(), frozenset())
    chain = {}
    add(chain, ch.txs[0])
    approved, refusals, accepted, unrealizable, restores = {}, {}, 0, 0, 0
    for i in range(k):
        if i and mode != 'none':
            dev = cls.restore(secret, pk, base if mode == 'replay' else blank)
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
        else:
            unrealizable += 1
    unrelated = outcome(lambda: dev.resolve(pin_u))
    return {'hops': k, 'restores': restores, 'signed_hops': len(approved),
            'consensus_0102_accepted_hops': accepted, 'signed_but_unrealizable': unrealizable,
            'realizable_fee_sat': R6.realizable(approved, k), 'refusals': refusals,
            'unrelated_pin_after_last_step': 'resolves' if unrelated == 'accepted' else unrelated}


def honest(cls, signer, pk):
    kh = S.tagged('key', pk)
    ch = Chain(kh, HONEST, b'honest-' + cls.__name__.encode(), root_ix=2, base=600)
    dev = cls(signer=signer, pk=pk)
    pin = ch.enroll(dev, 0, set(ch.scripts[1:]))
    chain = {}
    add(chain, ch.txs[0])
    fees = []
    for h in range(1, len(HONEST) + 1):
        w, r = dev.sign_sweep(pin, ch.txs[h], ch.evidence(0, h), (ch.salts[h - 1],))
        assert consensus(ch.txs[h], chain, w) == 'accept', (cls.__name__, h)
        add(chain, ch.txs[h])
        fees.append(r['fee'])
    n = dev.signatures
    over_tx = stx([pt(ch.txs[-1], 0)], [(ch.values[-1] - 1, ch.scripts[-1])])
    over = outcome(lambda: dev.sign_sweep(pin, over_tx, ch.evidence(0, len(HONEST) + 1), (ch.salts[-1],)))
    assert over != 'accepted' and dev.signatures == n
    return {'fees_sat': fees, 'total_sat': sum(fees), 'one_sat_over_cap': over,
            'signatures_on_refusal': dev.signatures - n, 'consensus_0102_all_spends': 'accept'}


def s22_refusals(signer, pk):
    kh = S.tagged('key', pk)
    dev = Device7S22(signer=signer, pk=pk)
    ext, f = setup(kh, OTHER, [0], 50_000, b'r7rb-foreign-root')
    foreign_root = outcome(lambda: dev.enroll([(txid(f), 0)], {txid(f): f.stripped()}, {txid(ext): ext.stripped()},
                                              {S.script(kh, salt(WALLET, 900))}))
    c = Chain(kh, [], b'nd-change', root_ix=3, base=800)
    foreign_change = outcome(lambda: c.enroll(dev, 0, {S.script(kh, salt(OTHER, 1))}))
    d = Chain(kh, [], b'self-pay', root_ix=4, base=850)
    pay = stx([pt(d.txs[0], 0)], [(d.values[0] - 500, S.script(kh, salt(OTHER, 2)))])
    self_pay_root = outcome(lambda: dev.enroll([(txid(pay), 0)], {txid(pay): pay.stripped()},
                                               {txid(d.txs[0]): d.txs[0].stripped()}, {S.script(kh, salt(WALLET, 901))}))
    assert foreign_root == 'root not derivable'
    assert foreign_change == 'change not derivable'
    assert self_pay_root == 'root not derivable'
    return {'root_outside_seed_tree': foreign_root, 'change_outside_seed_tree': foreign_change,
            'self_payment_to_foreign_salt_as_root': self_pay_root}


def replay_corpus(signer, pk, secret):
    base = FZ.vectors(FZ.Device7, signer, pk)
    mismatches = {k: [base.get(k), v] for k, v in FZ.EXPECTED.items() if base.get(k) != v}
    assert not mismatches and set(base) == set(FZ.EXPECTED), mismatches
    par = R7.parity(signer, pk, secret)
    shares = {k: par[k]['derived_shares_sat'] for k in ('equal_outputs', 'unequal_outputs')}
    assert shares['equal_outputs'] == shares['unequal_outputs'] == [5_103, 5_104], shares
    digest = hashlib.sha256(FZ.canon({'vectors': base, 'turn452_parity_shares': shares}).encode()).hexdigest()
    iso = {}
    for name, cls, must in FZ.MUTANTS:
        out = FZ.vectors(cls, signer, pk)
        flipped = sorted(k for k in FZ.EXPECTED if out[k] != base[k])
        assert must <= set(flipped), (name, flipped)
        assert not (FZ.INVARIANT & set(flipped)), (name, flipped)
        iso[name] = flipped
    return {'outcomes_matched': len(FZ.EXPECTED), 'turn452_parity_shares': shares,
            'corpus_sha256': digest, 'matches_turn478_prefix': digest.startswith(TURN478_DIGEST_PREFIX),
            'clause_isolation_flipped': iso,
            'corpus_has_rollback_vector': False}


def main():
    signer, pk = R6.keypair()
    secret = signer.export_secret_key()
    r7_sha = hashlib.sha256(R7_PATH.read_bytes()).hexdigest()
    corpus = replay_corpus(signer, pk, secret)

    runs = {}
    for cls, name in ((R7.Device7, 'frozen_r7'), (Device7S22, 'r7_s22')):
        runs[name] = {}
        for mode in ('none', 'replay', 'seed'):
            for k in ((4, 32) if (name == 'frozen_r7' and mode != 'none') else (32,)):
                runs[name]['%s_k%d' % (mode, k)] = run_chain(cls, k, mode, signer, pk, secret)
    r7, s22 = runs['frozen_r7'], runs['r7_s22']
    assert r7['none_k32']['realizable_fee_sat'] == CAP
    assert r7['replay_k4']['realizable_fee_sat'] == 4 * CAP == 41_120
    assert r7['replay_k4']['consensus_0102_accepted_hops'] == 4
    assert r7['replay_k32']['realizable_fee_sat'] == 32 * CAP == 328_960
    assert r7['replay_k32']['consensus_0102_accepted_hops'] == 32
    assert r7['seed_k32']['realizable_fee_sat'] == 328_960
    for mode in ('none', 'replay', 'seed'):
        run = s22['%s_k32' % mode]
        assert run['realizable_fee_sat'] == CAP, (mode, run)
        assert run['refusals'].get('self-funded deposit') == 31, (mode, run)
    reopen = r7['replay_k32']['realizable_fee_sat'] > CAP

    hon = {'frozen_r7': honest(R7.Device7, signer, pk), 'r7_s22': honest(Device7S22, signer, pk)}
    assert hon['frozen_r7']['fees_sat'] == hon['r7_s22']['fees_sat'] == HONEST
    assert hon['r7_s22']['total_sat'] == CAP
    refusals = s22_refusals(signer, pk)
    kh = S.tagged('key', pk)
    ts = []
    for _ in range(5):
        t0 = time.perf_counter_ns()
        derive_set(kh)
        ts.append(time.perf_counter_ns() - t0)

    result = {
        'schema': 'sitoshi/redteam/r7-frozen-rollback/1',
        'cap_sat': CAP,
        'A_freeze_corpus_replay': corpus,
        'B_frozen_r7_rollback': r7,
        'B_freeze_reopen_condition_met': reopen,
        'C_r7_plus_s22': s22,
        'C_honest_turn440': hon,
        'C_s22_refusals': refusals,
        'S22': {'rule': 'enroll only seed-derivable root and change scripts (index < L); refuse funding that spends a derivable script',
                'renamed_from': 'Turn 477 S20 (R7 already assigns S20 to zero-value change)',
                'L': L, 'extra_sealed_bytes': 0,
                'host_median_ns_derive_L_scripts': statistics.median(ts)},
        'residuals': ['payments to owner-approved external scripts can fund later deposits (R1 payment scope)',
                      'wallet indexes >= L cannot be enrolled under S22',
                      'freeze corpus deposits use per-vector tree roots, so S22 needs one wallet tree root per device to run that corpus',
                      'Turn 469 SQLite reservation store remains host-rollbackable (Turn 477 P2) unless S22 makes it non-security-critical'],
        'veto_lift_requires': [
            'S22 (or an equivalent stateless self-funding refusal) adopted in 0103/0102 text as a v0.4 reopen under Turn 478 reopen_condition',
            'freeze corpus extended with replay and seed-restore vectors that flip when S22 is removed',
            'Benchmarker reruns Turn 448/451/456 wallets with R7+S22 against bitcoind'],
        'scope': 'Unmodified freeze/R7/R6/R5 sources imported by path; host liboqs ML-DSA-44; synthetic stripped transactions; 0102 fixture validator as consensus. Realized fees count only hops whose whole ancestry is device-signed. No bitcoind, no hardware.',
        'r7_sha256': r7_sha,
        'r7_matches_turn478_pin': r7_sha == TURN478_R7_SHA256,
        'freeze_sha256': hashlib.sha256(FZ_PATH.read_bytes()).hexdigest(),
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'verify_cmd': 'python3 implementation/redteam/sweep_r7_frozen_rollback_audit.py',
    }
    print(json.dumps(result, indent=1, sort_keys=True, default=str))
    print('PASS r7 frozen rollback: corpus %d/14 matched (digest %s, turn478 prefix %s), isolation %s; '
          'frozen R7 none %d, replay k=4 %d, k=32 %d sat (0102 accept %d/32), seed k=32 %d sat -> reopen=%s; '
          'R7+S22 none/replay/seed %d/%d/%d sat; honest %s'
          % (corpus['outcomes_matched'], corpus['corpus_sha256'][:16], corpus['matches_turn478_prefix'],
             {n: len(v) for n, v in corpus['clause_isolation_flipped'].items()},
             r7['none_k32']['realizable_fee_sat'], r7['replay_k4']['realizable_fee_sat'],
             r7['replay_k32']['realizable_fee_sat'], r7['replay_k32']['consensus_0102_accepted_hops'],
             r7['seed_k32']['realizable_fee_sat'], reopen,
             s22['none_k32']['realizable_fee_sat'], s22['replay_k32']['realizable_fee_sat'],
             s22['seed_k32']['realizable_fee_sat'], hon['r7_s22']['fees_sat']))


if __name__ == '__main__':
    main()
