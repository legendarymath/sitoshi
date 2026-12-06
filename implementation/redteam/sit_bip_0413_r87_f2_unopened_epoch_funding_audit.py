#!/usr/bin/env python3
'''Red-Team 0413-R87-F2: R8.7 advances F on funding for unopened epochs and on sub-dust outputs.

Target: specs/drafts/sit_bip_0413_r8_7_funded_epoch_gap_cap.py (Turn 1414), imported directly.

R87-F1 closure check: the Turn 1414 receipt needs K+1 = 144 headers at the floor. With the
R8.6.1 floor of 4*T_ckpt (0.25 checkpoint blocks each) that is 36 checkpoint blocks, equal to
R8.7.1. The draft binds only a test floor (2^252), so the mainnet constant must be pinned.

F2a: verify_funding never checks e < next_unopened, and the draft's epoch program
tagged(L, e) is computable from the public anchor wtxid L (R8.6.1 used HMAC(K_OTS)).
A third party pays 330 sat to unopened epoch 10 with a genuine receipt; F jumps past the
unpaid run 1..3 and the signer opens epochs that seed-only restore never reaches.
F2b: a 0-sat output to an invoiced epoch advances F, while a restore that filters dust
does not see it.
Model gap: the draft's Z3 model bounds fv <= i-1, but simulate() updates F unbounded.

Proposed R8.7.2 (0 consensus bytes): F advances only if e < next_unopened, the epoch
program uses R8.6.1 HMAC(K_OTS) derivation, and F and restore share one funded predicate
(output value >= 330 sat).
'''
import hashlib, hmac, importlib.util, inspect, json, random, struct, sys, time
from pathlib import Path
from z3 import And, Bool, Implies, Int, Not, Or, RealVal, Solver

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs' / 'drafts' / 'sit_bip_0413_r8_7_funded_epoch_gap_cap.py'
GAP = 3
DUST = 330
N_HIST = 2000
K_OTS = hashlib.sha256(b'redteam-r87-f2-fixture-seed').digest()


def log(m):
    print('[rt-r87f2 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr)


def load_draft():
    spec = importlib.util.spec_from_file_location('r87_draft', str(DRAFT))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


D = load_draft()
PUBLIC_SPK = D.ots_spk


def hmac_spk(L, e):
    sec = hmac.new(K_OTS, b'SIT0413/E|' + L + b'|' + struct.pack('<Q', e), hashlib.sha256).digest()
    return bytes([0x52, 0x20]) + hashlib.sha256(b'SIT0413/spk' + sec + bytes([0])).digest()


def receipt_for(rng, outs, salt):
    ins = [(rng.randbytes(32) + struct.pack('<I', 0), b'', 0xfffffffd)]
    stripped, _full = D.ser_tx(ins, outs, [[rng.randbytes(64)]])
    cb = D.coinbase(900000 + salt, bytes(32))
    levels = D.merkle_levels([D.sha256d(cb[0]), D.sha256d(stripped)])
    chain, tries = D.mine_chain(levels[-1][0], True, rng, salt)
    return D.ser_receipt(stripped, 1, D.merkle_path(levels, 1), chain), tries


def verify_r87(rb, L, e, nxt):
    D.ots_spk = PUBLIC_SPK
    return D.verify_funding(rb, L, e)


def verify_r872(rb, L, e, nxt):
    if not (0 <= e < nxt):
        return False, 'unopened_epoch'
    D.ots_spk = hmac_spk
    try:
        ok, why = D.verify_funding(rb, L, e)
        if not ok:
            return ok, why
        tx = D.parse_receipt(rb)[0]
        vals = [v for v, s in D.parse_outputs(tx) if s == hmac_spk(L, e)]
        if max(vals) < DUST:
            return False, 'below_dust'
        return True, 'ok'
    finally:
        D.ots_spk = PUBLIC_SPK


class Signer:
    def __init__(self, rule, L):
        self.rule, self.L, self.F, self.nxt, self.stateless = rule, L, -1, 0, 0
        self.spk = PUBLIC_SPK if rule == 'r87' else hmac_spk
        self.verify = verify_r87 if rule == 'r87' else verify_r872

    def open(self):
        if self.nxt - self.F <= GAP:
            self.nxt += 1
            return self.nxt - 1
        self.stateless += 1
        return None

    def receipt(self, rb, e):
        ok, why = self.verify(rb, self.L, e, self.nxt)
        if ok:
            self.F = max(self.F, e)
        return ok, why


def funded_set(ledger, spk_fn, L, min_value):
    return {e for e in range(64) if any(sp == spk_fn(L, e) and v >= min_value for sp, v in ledger)}


def scenario_a(rule, seed):
    rng = random.Random(seed)
    L = D.tagged('SIT/0413/anchor-wtxid-fixture', rng.randbytes(32))
    s = Signer(rule, L)
    ledger, tries = [], 0

    def pay(e, v, salt):
        spk = s.spk(L, e)
        rb, t = receipt_for(rng, [(v, spk), (5000, bytes([0x51, 0x20]) + rng.randbytes(32))], salt)
        ledger.append((spk, v))
        return rb, t

    e0 = s.open()
    rb0, t = pay(e0, 100000, 1)
    tries += t
    honest0 = s.receipt(rb0, e0)
    for _ in range(GAP):
        s.open()
    blocked_before = s.open() is None
    att_spk = PUBLIC_SPK(L, 10)
    rba, t = receipt_for(rng, [(DUST, att_spk)], 2)
    tries += t
    ledger.append((att_spk, DUST))
    att = s.receipt(rba, 10)
    att_spk3 = PUBLIC_SPK(L, 3)
    rb3, t = receipt_for(rng, [(DUST, att_spk3)], 3)
    tries += t
    att3_reason = s.verify(rb3, L, 3, s.nxt)[1]
    customers = []
    for i in range(6):
        e = s.open()
        if e is None:
            continue
        rbc, t = pay(e, 50000, 10 + i)
        tries += t
        customers.append(e)
        s.receipt(rbc, e)
    funded = funded_set(ledger, s.spk, L, DUST)
    found = D.recover(funded)
    return dict(honest_receipt=list(honest0), blocked_before_attack=blocked_before,
                attack_receipt=list(att), attacker_public_formula_epoch3=att3_reason,
                F_after=s.F, customer_epochs=customers, funded=sorted(funded),
                restore_found=sorted(found), stranded_customer=sorted(set(customers) - found),
                stateless=s.stateless, header_tries=tries, receipt_bytes=len(rba))


def scenario_b(rule, seed):
    rng = random.Random(seed)
    L = D.tagged('SIT/0413/anchor-wtxid-fixture', rng.randbytes(32))
    s = Signer(rule, L)
    ledger = []

    def pay(e, v, salt):
        spk = s.spk(L, e)
        rb, _ = receipt_for(rng, [(v, spk), (5000, bytes([0x51, 0x20]) + rng.randbytes(32))], salt)
        ledger.append((spk, v))
        return rb

    e0 = s.open()
    s.receipt(pay(e0, 100000, 1), e0)
    for _ in range(GAP):
        s.open()
    F_before_zero = s.F
    zero = s.receipt(pay(3, 0, 2), 3)
    # F must be sampled here: the later honest customer receipt legitimately raises F again,
    # which would mask whether the 0-sat output itself advanced F.
    F_after_zero = s.F
    customers = []
    e = s.open()
    if e is not None:
        customers.append(e)
        s.receipt(pay(e, 50000, 3), e)
    found_f = D.recover(funded_set(ledger, s.spk, L, DUST))
    found_nf = D.recover(funded_set(ledger, s.spk, L, 0))
    return dict(zero_value_receipt=list(zero), F_before_zero_receipt=F_before_zero,
                F_after_zero_receipt=F_after_zero, F_after=s.F, customer_epochs=customers,
                restore_dust_filter_found=sorted(found_f),
                stranded_dust_filter=sorted(set(customers) - found_f),
                stranded_no_filter=sorted(set(customers) - found_nf), stateless=s.stateless)


def mc(rule, attack, seed, T=120):
    rng = random.Random(seed)
    F, nxt, stateless, issued, att_done = -1, 0, 0, 0, 0
    paid, visible, pend = set(), set(), []
    for t in range(T):
        due = [p for p in pend if p[0] == t]
        pend = [p for p in pend if p[0] != t]
        for _, e in due:
            paid.add(e)
            visible.add(e)
            F = max(F, e)
        if attack and att_done < 4 and nxt - F > GAP and rng.random() < 0.5:
            att_done += 1
            if attack == 'unopened_dust':
                e = nxt + rng.randint(0, 6)
                visible.add(e)
                if rule == 'r87':
                    F = max(F, e)
            else:
                cands = [e for e in range(max(0, F + 1), nxt) if e not in paid]
                if cands and rule == 'r87':
                    F = max(F, max(cands))
        if rng.random() < 0.35:
            if nxt - F <= GAP:
                e = nxt
                nxt += 1
                issued += 1
                if rng.random() < 0.55:
                    pend.append((t + rng.randint(1, 10), e))
            else:
                stateless += 1
    for _, e in pend:
        paid.add(e)
        visible.add(e)
    found = D.recover(visible)
    return issued, stateless, len(paid - found)


def mc_all():
    out = {}
    for rule in ('r87', 'r872'):
        for attack in (None, 'unopened_dust', 'zero_value'):
            tot = dict(issued=0, stateless=0, stranded_coins=0, stranded_histories=0)
            for seed in range(N_HIST):
                i, st, sc = mc(rule, attack, seed)
                tot['issued'] += i
                tot['stateless'] += st
                tot['stranded_coins'] += sc
                tot['stranded_histories'] += 1 if sc else 0
            out['%s_%s' % (rule, attack or 'honest')] = tot
    return out


def z3_check(mode, N=12):
    s = Solver()
    s.set(timeout=60000)
    cust = [Bool('c%d' % i) for i in range(N)]
    att = [Bool('a%d' % i) for i in range(N)]
    opened = [Bool('o%d' % i) for i in range(N)]
    for i in range(N):
        if i + 1 < N:
            s.add(Implies(opened[i + 1], opened[i]))
        s.add(Implies(cust[i], opened[i]))
    if mode.startswith('zero'):
        vis = cust
        for i in range(N):
            s.add(Implies(att[i], opened[i]))
    else:
        vis = [Or(cust[i], att[i]) for i in range(N)]
    for e in range(N):
        fb = Int('fb%d' % e)
        if mode == 'unopened_r87':
            src = [And(fb == j, vis[j]) for j in range(e)] + [And(fb == j, att[j]) for j in range(e, N)]
        elif mode == 'zero_r87':
            src = [And(fb == j, Or(cust[j], att[j])) for j in range(e)]
        else:
            src = [And(fb == j, vis[j]) for j in range(e)]
        s.add(Or([fb == -1] + src))
        s.add(Implies(opened[e], e - fb <= GAP))
    strand = []
    for j in range(N):
        for e in range(j + GAP, N):
            strand.append(And(cust[e], *[Not(vis[j + k]) for k in range(GAP)]))
    s.add(Or(strand))
    return str(s.check())


def z3_k143_work():
    s = Solver()
    s.add(RealVal(D.K + 1) / 4 != 36)
    return str(s.check())


def main():
    log('scenario A (unopened-epoch dust)')
    a = {r: scenario_a(r, 0x4130872) for r in ('r87', 'r872')}
    log('scenario B (zero-value output, dust-filter restore)')
    b = {r: scenario_b(r, 0x4130873) for r in ('r87', 'r872')}
    log('monte carlo')
    m = mc_all()
    log('z3')
    z3r = {'unopened_r87_strands': z3_check('unopened_r87'),
           'unopened_r872_strands': z3_check('unopened_r872'),
           'zero_r87_strands': z3_check('zero_r87'),
           'zero_r872_strands': z3_check('zero_r872'),
           'k143_floor_work_ne_36_ckpt': z3_k143_work()}
    z3x = {'unopened_r87_strands': 'sat', 'unopened_r872_strands': 'unsat',
           'zero_r87_strands': 'sat', 'zero_r872_strands': 'unsat',
           'k143_floor_work_ne_36_ckpt': 'unsat'}
    sim_src = inspect.getsource(D.simulate)
    z3_src = inspect.getsource(D.z3_missed)
    model_gap = ('fv <= i - 1' in z3_src and 'F = max(F, item[1])' in sim_src
                 and 'nxt' not in inspect.getsource(D.verify_funding))
    checks = {
        'a_r87_honest_receipt_ok': a['r87']['honest_receipt'][0] is True,
        'a_r87_attack_accepted': a['r87']['attack_receipt'][0] is True and a['r87']['F_after'] == 10,
        'a_r87_strands_4_to_9': a['r87']['stranded_customer'] == [4, 5, 6, 7, 8, 9],
        'a_r872_rejects_unopened': a['r872']['attack_receipt'] == [False, 'unopened_epoch'],
        'a_r872_public_formula_no_match': a['r872']['attacker_public_formula_epoch3'] == 'no_epoch_output',
        'a_r872_zero_stranded': a['r872']['stranded_customer'] == [],
        'b_r87_zero_value_accepted': (b['r87']['zero_value_receipt'][0] is True
                                      and b['r87']['F_before_zero_receipt'] == 0
                                      and b['r87']['F_after_zero_receipt'] == 3
                                      and b['r87']['customer_epochs'] == [4]),
        'b_r87_dust_filter_strands_4': b['r87']['stranded_dust_filter'] == [4],
        'b_r87_no_filter_clean': b['r87']['stranded_no_filter'] == [],
        'b_r872_below_dust': (b['r872']['zero_value_receipt'] == [False, 'below_dust']
                              and b['r872']['F_after_zero_receipt'] == 0
                              and b['r872']['stranded_dust_filter'] == []),
        'mc_r87_honest_zero': m['r87_honest']['stranded_coins'] == 0,
        'mc_r87_attacks_strand': m['r87_unopened_dust']['stranded_coins'] > 0 and m['r87_zero_value']['stranded_coins'] > 0,
        'mc_r872_all_zero': all(m[k]['stranded_coins'] == 0 for k in m if k.startswith('r872')),
        'z3_match': z3r == z3x,
        'draft_model_gap_detected': model_gap,
        'draft_floor_is_test_only': D.FLOOR == (1 << 252) and D.K == 143,
    }
    ok = all(checks.values())
    verdict = ('VETO: R8.7 (Turn 1414) closes the R87-F1 phantom receipt at 144 floor headers = 36 ckpt blocks '
               '(pin FLOOR = 4*T_ckpt normatively; draft uses test floor 2^252). New F2: F advances on funding for '
               'unopened epochs (public tagged(L,e) program) and on 0-sat outputs; restore strands %s (A) and %s (B); '
               'MC r87 strands %d/%d coins under attack. R8.7.2 (e < next_unopened, HMAC(K_OTS) program, >= 330 sat '
               'for F and restore) strands 0.' % (a['r87']['stranded_customer'], b['r87']['stranded_dust_filter'],
                                               m['r87_unopened_dust']['stranded_coins'], m['r87_zero_value']['stranded_coins']))
    out = {'status': 'PASS' if ok else 'FAIL', 'target': str(DRAFT.relative_to(ROOT)),
           'scenario_a_unopened_dust': a, 'scenario_b_zero_value': b, 'monte_carlo': m, 'histories': N_HIST,
           'z3': z3r, 'z3_expected': z3x, 'checks': checks,
           'r87_f1_closure': {'headers': D.K + 1, 'ckpt_blocks_at_4x_floor': (D.K + 1) / 4,
                              'forge_current_blocks_g5': (D.K + 1) / 4 / 5, 'forge_current_blocks_g10': (D.K + 1) / 4 / 10,
                              'reorg_depth_needed': D.K + 1},
           'r872': {'F_advance': 'valid R8.7 receipt AND e < next_unopened AND output value >= 330 sat',
                    'epoch_program': 'R8.6.1 HMAC(K_OTS, SIT0413/E|L|e) derivation, never computable from L alone',
                    'restore_predicate': 'identical: output to epoch program with value >= 330 sat',
                    'normative_floor': '4*T_ckpt per R8.6.1', 'consensus_bytes': 0, 'weight_units': 0},
           'scope': 'Real floor-mined receipts (test floor 2^252) checked by the R8.7 draft verify_funding; abstract MC and Z3 over 12 epochs.',
           'verdict': verdict, 'runtime_s': round(time.time() - T0, 3)}
    print(json.dumps(out, indent=1, sort_keys=True))
    log('done')
    if not ok:
        print('FAIL: ' + json.dumps(checks))
        sys.exit(1)
    print('PASS: ' + verdict)


if __name__ == '__main__':
    main()
