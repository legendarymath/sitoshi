#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0103 R6: replaying an old sealed store restores fresh fee caps.

R6 S12 (enroll) and S18 (sign) both consult the device's sealed root/change sets. Neither the
R5/R6 Device.restore path nor Turn 469's SQLite reservation store detects a stale copy. A host
that keeps one old snapshot can replay it before each enrollment: the device forgets that it
already signed a spend of the previous root, accepts the next hop as a fresh deposit, and signs
another 10,280-sat approval. Every hop is a 0102-consensus-valid spend whose whole ancestry is
device-signed.

Counter-design checked here (S20, stateless self-funding refusal): the device derives its own
0102 scripts for wallet indexes < L from the seed-held tree root. It enrolls a root only if the
root script and every change script are derivable, and refuses any funding transaction that
spends a derivable script. A sweep the device signed always spends a derivable script, so its
outputs can never be re-enrolled, whatever sealed state the host restores, including a blank
seed-only restore. S20 adds no sealed storage.

Scope: unmodified R6 Device6 and Turn 469 reservation functions imported by path; host liboqs
ML-DSA-44; synthetic stripped transactions; 0102 fixture validator as the consensus model.
No bitcoind, no hardware, no secure-element counter.
'''
import contextlib
import hashlib
import importlib.util
import io
import json
import sqlite3
import statistics
import sys
import tempfile
import time
import warnings
from contextlib import closing
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
R6_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0103_r6_descendant_gate.py'
RSV_PATH = ROOT / 'implementation' / 'crypto' / 'sweep_signature_release_reservation.py'


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


R6 = _load('sit_bip_0103_r6_for_rollback_audit', R6_PATH)
RSV = _load('sweep_reservation_for_rollback_audit', RSV_PATH)
R5, R3, S = R6.R5, R6.R3, R6.S
Refused, CAP, HONEST = R6.Refused, R6.CAP, R6.HONEST
stx, txid, pt, ev5 = R6.stx, R6.txid, R6.pt, R6.ev5
setup, salt, add, consensus = R6.setup, R6.salt, R6.add, R6.consensus
WALLET = hashlib.sha256(b'Sitoshi redteam R6 rollback wallet').digest()
OTHER = hashlib.sha256(b'Sitoshi redteam foreign tree').digest()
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


class Device7(R6.Device6):
    '''R6 plus S20: roots and change must be seed-derivable; funding may not spend a derivable script.'''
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
        self.ext, f = setup(kh, troot, [root_ix], amount, b'rb-' + tag)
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
    return {'fees_sat': fees, 'total_sat': sum(fees), 'one_sat_over_cap': over, 'consensus_0102_all_spends': 'accept'}


def s20_refusals(signer, pk):
    kh = S.tagged('key', pk)
    dev = Device7(signer=signer, pk=pk)
    ext, f = setup(kh, OTHER, [0], 50_000, b'rb-foreign-root')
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


def copy_db(src, dst):
    for suffix in ('', '-wal', '-shm'):
        p = Path(str(dst) + suffix)
        if p.exists():
            p.unlink()
    with closing(sqlite3.connect(str(src))) as a, closing(sqlite3.connect(str(dst))) as b:
        a.backup(b)


def sqlite_rollback(signer, pk):
    with tempfile.TemporaryDirectory() as tmp:
        live, stale = Path(tmp) / 'live.sqlite', Path(tmp) / 'stale.sqlite'
        RSV.initialize(live)
        f0, t1 = RSV.label('rollback deposit funding'), RSV.label('rollback hop 1')
        m1, m2 = b'reviewed/1/' + t1, b'reviewed/2/' + t1
        steps = {'enroll_deposit': RSV.enroll(live, f0, 0, RSV.label('pin A'))}
        copy_db(live, stale)
        s1 = RSV.release(live, t1, m1, signer.sign)
        steps['enroll_output_of_signed_txid'] = RSV.result(lambda: RSV.enroll(live, t1, 0, RSV.label('pin B')))
        steps['second_message_for_signed_txid'] = RSV.result(lambda: RSV.release(live, t1, m2, signer.sign))
        copy_db(stale, live)
        steps['after_rollback_enroll_output_of_signed_txid'] = RSV.result(lambda: RSV.enroll(live, t1, 0, RSV.label('pin B')))
        copy_db(stale, live)
        s2 = RSV.result(lambda: RSV.release(live, t1, m2, signer.sign))
        assert steps['enroll_deposit'] == 'enrolled'
        assert steps['enroll_output_of_signed_txid'] == 'funding transaction already authorized'
        assert steps['second_message_for_signed_txid'] == 'reviewed message changed'
        assert steps['after_rollback_enroll_output_of_signed_txid'] == 'enrolled'
        assert isinstance(s2, (bytes, bytearray)), s2
        assert signer.verify(m1, s1, pk) and signer.verify(m2, s2, pk) and m1 != m2
        steps['after_rollback_second_message'] = 'signed and verified'
        steps['distinct_messages_signed_for_one_txid'] = 2
        return steps


def main():
    signer, pk = R6.keypair()
    secret = signer.export_secret_key()
    runs = {}
    for cls in (R6.Device6, Device7):
        name = 'r6' if cls is R6.Device6 else 'r6_s20'
        runs[name] = {}
        for mode in ('none', 'replay', 'seed'):
            for k in ((4, 32) if (name == 'r6' and mode != 'none') else (32,)):
                runs[name]['%s_k%d' % (mode, k)] = run_chain(cls, k, mode, signer, pk, secret)
    r6, s20 = runs['r6'], runs['r6_s20']
    assert r6['none_k32']['realizable_fee_sat'] == CAP
    assert r6['replay_k4']['realizable_fee_sat'] == 41_120 and r6['replay_k4']['consensus_0102_accepted_hops'] == 4
    assert r6['replay_k32']['realizable_fee_sat'] == 328_960 and r6['replay_k32']['consensus_0102_accepted_hops'] == 32
    assert r6['replay_k32']['unrelated_pin_after_last_step'] == 'resolves'
    assert r6['seed_k32']['realizable_fee_sat'] == 328_960
    assert r6['seed_k32']['unrelated_pin_after_last_step'] == 'enrollment pin'
    for mode in ('none', 'replay', 'seed'):
        run = s20['%s_k32' % mode]
        assert run['realizable_fee_sat'] == CAP, (mode, run)
        assert run['refusals'].get('self-funded deposit') == 31, (mode, run)
    hon = {'r6': honest(R6.Device6, signer, pk), 'r6_s20': honest(Device7, signer, pk)}
    assert hon['r6']['fees_sat'] == hon['r6_s20']['fees_sat'] == HONEST and hon['r6_s20']['total_sat'] == CAP
    refusals = s20_refusals(signer, pk)
    db = sqlite_rollback(signer, pk)
    kh = S.tagged('key', pk)
    ts = []
    for _ in range(5):
        t0 = time.perf_counter_ns()
        derive_set(kh)
        ts.append(time.perf_counter_ns() - t0)
    result = {
        'schema': 'sitoshi/redteam/r6-sealed-rollback/1',
        'cap_sat': CAP,
        'P1_sealed_snapshot_replay': runs,
        'P2_turn469_sqlite_rollback': db,
        'P3_s20_honest_turn440': hon,
        'P4_s20_refusals': refusals,
        'S20': {'rule': 'enroll only seed-derivable root and change scripts (index < L); refuse funding that spends a derivable script',
                'L': L, 'extra_sealed_bytes': 0,
                'host_median_ns_derive_L_scripts': statistics.median(ts)},
        'residuals': ['payments to owner-approved external scripts can fund later deposits (R1 payment scope)',
                      'wallet indexes >= L cannot be enrolled under S20',
                      'one seed shared across distinct 0102 signers is treated as one lineage domain'],
        'veto_lift_requires': [
            'S20 (or an equivalent stateless self-funding refusal) in SIT-BIP-0103/0102 R7 text: R6 S12/S18 rely on sealed state that restore() accepts from the host',
            'Turn 469 reservation store moved behind a device-held anti-rollback counter, or declared non-security-critical once S20 holds',
            'S20 rerun against Turn 467 top-down, stride and 720-order searches plus Turn 448/451/456 Core wallets'],
        'scope': 'Unmodified R6 Device6 and Turn 469 reservation functions imported by path; host liboqs ML-DSA-44; synthetic stripped transactions; 0102 fixture validator as consensus. Realized fees count only hops whose whole ancestry is device-signed. No bitcoind, no hardware.',
        'r6_sha256': hashlib.sha256(R6_PATH.read_bytes()).hexdigest(),
        'reservation_sha256': hashlib.sha256(RSV_PATH.read_bytes()).hexdigest(),
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'verify_cmd': 'python3 implementation/redteam/sweep_r6_sealed_rollback_audit.py',
    }
    print(json.dumps(result, indent=1, sort_keys=True, default=str))
    print('PASS r6 sealed rollback: no-rollback %d sat; snapshot replay k=4 %d, k=32 %d sat (0102 accept %d/32); '
          'seed restore k=32 %d sat; sqlite rollback re-enrolls signed txid and signs 2 messages; '
          'S20 none/replay/seed %d/%d/%d sat; honest %s'
          % (r6['none_k32']['realizable_fee_sat'], r6['replay_k4']['realizable_fee_sat'],
             r6['replay_k32']['realizable_fee_sat'], r6['replay_k32']['consensus_0102_accepted_hops'],
             r6['seed_k32']['realizable_fee_sat'], s20['none_k32']['realizable_fee_sat'],
             s20['replay_k32']['realizable_fee_sat'], s20['seed_k32']['realizable_fee_sat'],
             hon['r6_s20']['fees_sat']))


if __name__ == '__main__':
    main()
