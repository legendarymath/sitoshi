#!/usr/bin/env python3
'''SIT-BIP-0501 R7.15: max-of-two transport ledger, standard-weight statement cap,
canonical FRI wire. SR-1 rule FREEZE for v0.8.

Answers Red-Team SR1-F24 (Turn 1319). R7.13 schema gate and R7.14 coset shift
(lde_shift = 31) stay in force unchanged.

R7.15a (normative) Transport bytes. The shared transport term is
       max(T1310 measured 7-layer wire, F24 repair-A model with the 2^19 oracle
       committed). This is F24 fix #2: derive n_min from the corrected model
       AND the measured wire, then take the max. The quotient oracle, the
       co-committed R7.9 mask column and OOD values (R7.14b) are added on top.
R7.15b (normative) Layer 0 is a committed coset-leaf oracle. The descriptor
       key l0_committed MUST be the int 1. A virtual layer 0, which F24
       repair C measured at 4*64*E[distinct] > 30,720 B per statement, is not
       a conforming layout.
R7.15c (normative) Canonical FRI wire. The descriptor key fri_inherit MUST be
       the int 1. Each FRI value the verifier has already computed from the
       previous fold is omitted (Turn 1314). Sending that value redundantly is
       non-canonical, which also removes a wire-malleability degree of freedom.
R7.15d (normative) statements is in [1, N_STD], where N_STD is the largest n
       whose R7.15 ledger weight is <= 400,000 WU. Under R7.14's framing model
       every conforming batch is standard, closing F23/F24's 22..64 gap. The
       30,720 B per-recovery class is [n_min, N_STD]. Any n below n_min is still
       valid and pays its weight.
FREEZE   Per standing directive 9 (6-turn cap), the SR-1 descriptor, ledger and
       window are frozen for v0.8. Remaining work is one measurement, not
       a rule change: a full masked, shifted (31*g^i) batched wire with a
       quotient and inherited encoding at n_min.
'''
import hashlib
import importlib.util
import json
import math
import os
import sys
import time

import z3

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
R714_PATH = os.path.join(HERE, 'sit_bip_0501_r7_14_coset_shift_full_oracle_ledger.py')
F24_PATH = os.path.join(ROOT, 'implementation', 'redteam', 'sit_bip_0501_sr1_f24_ledger_missing_fold_audit.py')
FAILS = []


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R714 = load('sit_r714_for_r715', R714_PATH)
F24 = load('sit_f24_for_r715', F24_PATH)
BUDGET, STD = R714.BUDGET, R714.STD
T1310_NMIN = 10


# ---- R7.15a ledger ----
def build_ledger():
    terms, sc714 = R714.ledger()
    need(not R714.FAILS, 'R7.14 internal checks: %s' % R714.FAILS)
    a = F24.analysis()
    need(not F24.FAILS, 'F24 internal checks: %s' % F24.FAILS)
    t1310 = terms['t1310_shared_max']
    f24_a = a['ints']['shared_a_int']
    transport = max(t1310, f24_a)
    q = int(math.ceil(terms['quotient_mc_max']))
    mask = terms['mask_column']
    per = terms['per_statement']
    save = terms['t1314_saving_used']
    full = transport + mask + q
    norm = full - save
    rows = dict(r714_inherited_control=sc714['inherited_q_mc_max'],
                r715_no_inherit=R714.window(full, per),
                r715_normative=R714.window(norm, per))
    nr = rows['r715_normative']
    n_floor = max(x for x in (a['repair_A_committed']['n_min'], T1310_NMIN) if x is not None)
    if nr['n_min'] is not None:
        need(nr['n_min'] >= n_floor, 'ledger n_min %s below F24/T1310 floor %d' % (nr['n_min'], n_floor))
        need(nr['n_min'] >= sc714['inherited_q_mc_max']['n_min'], 'R7.15 n_min below R7.14')
    need(a['repair_C_virtual']['per_statement_rows_expected'] > BUDGET, 'virtual L0 unexpectedly fits')
    comp = dict(t1310_shared_max=t1310, f24_repair_a_shared=f24_a,
                transport_source='f24_model' if f24_a > t1310 else 't1310_measured',
                transport=transport, quotient_mc_max=q, mask_column=mask, t1314_saving_min=save,
                per_statement=per, normative_shared=norm, no_inherit_shared=full,
                f24_repair_a_n_min=a['repair_A_committed']['n_min'],
                f24_virtual_rows_per_statement=a['repair_C_virtual']['per_statement_rows_expected'],
                n_floor_f24_t1310=n_floor)
    return comp, rows


COMP, ROWS = build_ledger()
NORM = ROWS['r715_normative']
N_STD = NORM['n_max_standard']
SHARED, PER = COMP['normative_shared'], COMP['per_statement']


# ---- R7.15b-d descriptor ----
NEW_KEYS = ('fri_inherit', 'l0_committed')
KEYS = set(R714.KEYS) | set(NEW_KEYS)
REF = dict(R714.REF)
REF['offsets'] = list(R714.REF['offsets'])
REF['fri_inherit'] = 1
REF['l0_committed'] = 1


def conforms(d):
    if not isinstance(d, dict) or set(d) != KEYS:
        return 'schema'
    for k in NEW_KEYS:
        if type(d[k]) is not int:
            return 'type'
        if d[k] != 1:
            return 'layout'
    r = R714.conforms({k: d[k] for k in R714.KEYS})
    if r != 'ok':
        return r
    if d['statements'] > N_STD:
        return 'standard'
    return 'ok'


def descriptor_hash(d):
    if conforms(d) != 'ok':
        raise ValueError('non-conforming descriptor')
    canon = json.dumps(d, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()
    tag = hashlib.sha256(b'SIT-BIP-0501/R7.15/air-descriptor').digest()
    return hashlib.sha256(tag + tag + canon).hexdigest()


def with_(**chg):
    d = dict(REF)
    d['offsets'] = list(REF['offsets'])
    d.update(chg)
    return d


def descriptor_tests():
    out = {}
    miss = with_()
    del miss['fri_inherit']
    ctl = [('reference', with_(), 'ok'),
           ('statements_1', with_(statements=1), 'ok'),
           ('statements_n_std', with_(statements=N_STD), 'ok'),
           ('statements_n_std_plus_1', with_(statements=N_STD + 1), 'standard'),
           ('statements_64', with_(statements=64), 'standard'),
           ('statements_65', with_(statements=65), 'statements'),
           ('statements_0', with_(statements=0), 'statements'),
           ('fri_inherit_0', with_(fri_inherit=0), 'layout'),
           ('fri_inherit_bool', with_(fri_inherit=True), 'type'),
           ('fri_inherit_float', with_(fri_inherit=1.0), 'type'),
           ('l0_virtual_0', with_(l0_committed=0), 'layout'),
           ('l0_str', with_(l0_committed='1'), 'type'),
           ('missing_fri_inherit', miss, 'schema'),
           ('r714_reference_only', dict(R714.REF), 'schema'),
           ('unshifted_lde', with_(lde_shift=1), 'shift')]
    if N_STD < 21:
        ctl.append(('statements_21_f23_nmax', with_(statements=21), 'standard'))
    res = {}
    for label, d, want in ctl:
        got = conforms(d)
        need(got == want, 'control %s: %s want %s' % (label, got, want))
        res[label] = got
    out['controls'] = res
    att = {}
    for label, chg in R714.R713.F20.ATTACKS:
        got = conforms(with_(**chg))
        need(got != 'ok', 'R7.15 accepts F19/F20 attack %s' % label)
        att[label] = got
    out['f19_f20_attacks'] = att
    nonstd = [n for n in range(1, 65) if conforms(with_(statements=n)) == 'ok'
              and R714.weight(n, SHARED, PER) > STD]
    need(not nonstd, 'non-standard statement counts conform: %s' % nonstd)
    out['nonstandard_statement_counts_admitted'] = len(nonstd)
    out['conforming_statement_range'] = [1, N_STD]
    variants = [with_(fri_inherit=a, l0_committed=b, statements=s)
                for a in (1, 1.0, True, 0) for b in (1, True, '1') for s in (1, 1.0, True)]
    acc = {json.dumps(d, sort_keys=True, separators=(',', ':'), allow_nan=False)
           for d in variants if conforms(d) == 'ok'}
    need(len(acc) == 1, 'accepted encodings %d' % len(acc))
    out['malleability'] = dict(variants=len(variants), accepted_distinct_encodings=len(acc),
                               descriptor_sha256=descriptor_hash(REF))
    return out


# ---- Z3 ----
def z3_facts():
    out = {}
    n = z3.Int('n')

    def chk(label, want, *cs):
        s = z3.Solver()
        s.add(*cs)
        r = s.check()
        need(r == want, 'z3 %s: %s' % (label, r))
        out[label] = str(r)

    fits = SHARED + PER * n <= BUDGET * n
    std = 219 + SHARED + n * (PER + 237) <= STD
    need(R714.weight(N_STD, SHARED, PER) <= STD and R714.weight(N_STD + 1, SHARED, PER) > STD,
         'N_STD is not the standard boundary')
    chk('conforming_range_all_standard', z3.unsat, n >= 1, n <= N_STD, z3.Not(std))
    chk('above_n_std_standard', z3.unsat, n >= N_STD + 1, std)
    chk('window_30kib', z3.sat if NORM['nonempty'] else z3.unsat, n >= 1, n <= N_STD, fits)
    if NORM['n_min'] is not None:
        chk('below_n_min_fits', z3.unsat, n >= 1, n <= NORM['n_min'] - 1, fits)
    nf = COMP['f24_repair_a_n_min']
    chk('f24_n_min_minus1_fits_r715', z3.unsat, n == nf - 1, fits)
    return out


def main():
    t0 = time.time()
    desc = descriptor_tests()
    z = z3_facts()
    win = ('%s-%s' % (NORM['n_min'], N_STD)) if NORM['nonempty'] else \
        'empty (n_min %s > N_STD %s)' % (NORM['n_min'], N_STD)
    out = dict(spec='SIT-BIP-0501 R7.15 max-of-two ledger, standard cap, canonical FRI wire; SR-1 v0.8 freeze',
               target='Red-Team SR1-F24 (Turn 1319) + carried SR1-F23 window', reference_descriptor=REF,
               ledger=COMP, windows=ROWS, n_std=N_STD, normative_window=win, descriptor=desc, z3=z,
               closed=dict(sr1_f24='transport = max(T1310 wire, F24 repair-A); l0_committed=1 binds layer 0',
                           sr1_f23_shift='lde_shift=31 in descriptor hash (R7.14a, carried)',
                           sr1_f23_window='statements capped at N_STD=%d; 0 non-standard counts conform' % N_STD),
               freeze='SR-1 descriptor/ledger/window frozen for v0.8; open item = measured full batched wire at n_min',
               scope=('Ledger: T1310 measured shared bytes, F24 repair-A expected-value model, R7.14 Q-oracle MC max, '
                      'min Turn 1314 saving (transferred; Benchmarker re-measure pending). Weight: R7.14 P2TR model.'),
               z3_version=z3.get_version_string())
    out['elapsed_s'] = round(time.time() - t0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: R7.15 transport=%d B (%s; T1310 %d, F24-A %d); normative shared %d + %d/statement; '
          '30 KiB window %s; statements capped at %d, 0 non-standard conform; %d F19/F20 attacks rejected; '
          '1 encoding; SR-1 frozen for v0.8'
          % (COMP['transport'], COMP['transport_source'], COMP['t1310_shared_max'], COMP['f24_repair_a_shared'],
             SHARED, PER, win, N_STD, len(desc['f19_f20_attacks'])))


if __name__ == '__main__':
    main()
