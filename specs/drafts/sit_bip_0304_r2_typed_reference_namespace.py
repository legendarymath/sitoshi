#!/usr/bin/env python3
'''SIT-BIP-0304 R2: typed key references for FE-1 (tapleaf 0xc4).

Closes Red-Team blockers B1 and B2 of Turn 1085 and supplies the missing FE-1
reference-path code for B3. FE-1.1-FE-1.3, FE-1.5, FE-1.6 and R1.1-R1.3 are unchanged.

Normative text (replaces FE-1.4)
  FE-1.4.1 Table. Each transaction keeps one disclosure table D keyed by the pair
           (leaf_version, commitment). A valid 0xc2 disclosure (R6.7) inserts
           (0xc2, key_id) -> pk, key_id = TaggedHash('SitoshiPQKey/v0', 0x02 || pk).
           A valid 0xc4 FE-1 disclosure (FE-1.2) inserts (0xc4, K_E) -> E.
  FE-1.4.2 Redundancy. A disclosure whose (leaf_version, commitment) is already in D
           makes the transaction invalid. One Falcon key disclosed once under 0xc2
           and once under 0xc4 occupies two different slots, and both are valid.
  FE-1.4.3 Resolution. A reference input under leaf version v whose leaf commits to C
           resolves only to D[(v, C)] inserted by an earlier input of the same
           transaction; otherwise the input is invalid. A 0xc4 entry never resolves a
           0xc2 reference and a 0xc2 entry never resolves a 0xc4 reference.
  FE-1.4.4 Verification. A 0xc4 reference is valid iff stock Falcon-padded-512 accepts
           (msg, sig) under h = NTT^-1(E). Nodes may check this in the evaluation
           domain: s1 = c - NTT^-1(NTT(s2) * E), then the norm bound. The commitment
           was checked at disclosure and the slot is typed, so references never rehash.
  FE-1.4.5 Charge. A 0xc4 reference is charged max(weight, 1,446 WU), the R6.8 Falcon
           floor. Its work is a subset of a stock check (no key decode, no NTT(h)).

Soft-fork lemma. Restricted to slots with leaf_version 0xc2, D equals the table a
0xc2-only node builds, because that node skips 0xc4 inputs (BIP-341 unknown leaf
version). Every 0xc2 lookup gets the same answer on both nodes, so upgraded-node
acceptance implies old-node acceptance.

Scope: real liboqs Falcon-padded-512 keys and signatures, stand-in sighashes, the
Turn 1085 Red-Team model as the independent oracle. No native C++ table, timing,
block replay or Bitcoin Core relay in this script.
'''
import hashlib
import importlib.util
import itertools
import json
import math
import random
import time
from fractions import Fraction as F
from pathlib import Path

import numpy as np
import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
T1085 = ROOT / 'implementation' / 'redteam' / 'sit_bip_0304_fe1_reference_namespace_audit.py'
T1075 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_falcon_evaluation_committed_key.py'
T1081 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r1f_freeze_regression.py'
R67 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r67_alg_binding.py'
SCHEME = 'Falcon-padded-512'
C2, C4 = 0xc2, 0xc4
FALCON_ALG = 0x02
INPUTS_MAX = 3
SYM_INPUTS = 4
DIFF_KEYS, DIFF_MSGS, DIFF_FLIPS = 8, 4, 6
SEED = 1087


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None


rt = load(T1085, 't1085_model')
t = rt.t
Q, N = t.Q, t.N
VER = oqs.Signature(SCHEME)


def tagged_hash(tag, data):
    h = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(h + h + data).digest()


def key_id(pk):
    return tagged_hash('SitoshiPQKey/v0', bytes([FALCON_ALG]) + pk)


RINV = [pow(r, Q - 2, Q) for r in t.ROOTS]


def _inverse_matrix():
    rows, cur = [], [1] * N
    for _ in range(N):
        rows.append(list(cur))
        cur = [c * r % Q for c, r in zip(cur, RINV)]
    return np.array(rows, dtype=np.int64)


WI = _inverse_matrix()  # WI[i][j] = r_j^(-i)
NINV = pow(N, Q - 2, Q)


def intt(E):
    v = (WI @ np.array(E, dtype=np.int64)) % Q
    return [int(x) * NINV % Q for x in v]


def eval_ref_verify(E, msg, sig):
    '''FE-1.4.4 in the evaluation domain; independent of liboqs.'''
    try:
        s2 = t.parse_sig(sig)
    except t.Reject:
        return False
    c = t.hash_to_point(sig[1:41], msg)
    eb = t.evals(s2)
    s2h = intt([eb[j] * E[j] % Q for j in range(N)])
    n1 = 0
    for ci, v in zip(c, s2h):
        w = (ci - v) % Q
        if w > Q // 2:
            w -= Q
        n1 += w * w
    return n1 + sum(y * y for y in s2) <= t.NORM_BOUND


_fe, _ev = {}, {}
STATS = {'distinct_eval_reference_checks': 0, 'distinct_eval_reference_accepts': 0}


def fe1_open(commit, m, sig, op):
    k = (commit, m, sig, op)
    if k not in _fe:
        try:
            _fe[k] = tuple(t.fe1_verify(commit, m, sig, op))
        except t.Reject as e:
            _fe[k] = str(e)
    return _fe[k]


def eval_ref(commit, E, m, sig):
    k = (commit, m, sig)
    if k not in _ev:
        _ev[k] = eval_ref_verify(E, m, sig)
        STATS['distinct_eval_reference_checks'] += 1
        STATS['distinct_eval_reference_accepts'] += int(_ev[k])
    return _ev[k]


def r2_validate(tx):
    '''Normative FE-1.4.1-FE-1.4.4 validator (0xc2 rule as frozen in R6.23).'''
    D = {}
    for i, x in enumerate(tx):
        ver, kind, commit, m, sig = x['ver'], x['kind'], x['commit'], x['m'], x['sig']
        if ver not in (C2, C4):
            return ('reject', i, 'leaf_version')
        slot = (ver, commit)
        if kind == 'disc':
            if slot in D:
                return ('reject', i, 'redundant_disclosure')
            if ver == C2:
                pk = x['payload']
                if len(pk) != 897 or key_id(pk) != commit:
                    return ('reject', i, 'key_mismatch')
                if not rt.falcon_ok(m, sig, pk):
                    return ('reject', i, 'bad_signature')
                D[slot] = pk
            else:
                r = fe1_open(commit, m, sig, x['payload'])
                if isinstance(r, str):
                    return ('reject', i, 'fe1_' + r)
                D[slot] = r
            continue
        ent = D.get(slot)
        if ent is None:
            return ('reject', i, 'missing_disclosure')
        ok = rt.falcon_ok(m, sig, ent) if ver == C2 else eval_ref(commit, ent, m, sig)
        if not ok:
            return ('reject', i, 'bad_signature')
    return ('accept', None, None)


def sym_lemmas(n):
    ver = [z3.Int('v%d' % i) for i in range(n)]
    disc = [z3.Bool('d%d' % i) for i in range(n)]
    com = [z3.Int('c%d' % i) for i in range(n)]
    dom = [z3.Or(v == 2, v == 4) for v in ver]

    def anyof(xs):
        return z3.Or(*xs) if xs else z3.BoolVal(False)

    def new_rule(typed):
        cl = []
        for i in range(n):
            prior = anyof([z3.And(disc[j], com[j] == com[i], *([ver[j] == ver[i]] if typed else []))
                           for j in range(i)])
            cl.append(z3.If(disc[i], z3.Not(prior), prior))
        return z3.And(*cl)

    old_cl = []
    for i in range(n):
        prior = anyof([z3.And(disc[j], ver[j] == 2, com[j] == com[i]) for j in range(i)])
        old_cl.append(z3.Implies(ver[i] == 2, z3.If(disc[i], z3.Not(prior), prior)))
    old = z3.And(*old_cl)
    orphan = anyof([z3.And(ver[i] == 4, z3.Not(disc[i]),
                           z3.Not(anyof([z3.And(disc[j], ver[j] == 4, com[j] == com[i]) for j in range(i)])))
                    for i in range(n)])

    def chk(*cs):
        s = z3.Solver()
        s.add(*dom)
        s.add(*cs)
        return str(s.check())

    return {
        'typed_accept_and_old_reject': chk(new_rule(True), z3.Not(old)),
        'naive_accept_and_old_reject_control': chk(new_rule(False), z3.Not(old)),
        'typed_c4_reference_without_c4_disclosure': chk(new_rule(True), orphan),
        'naive_c4_reference_without_c4_disclosure_control': chk(new_rule(False), orphan),
    }


def qr(fr):
    return z3.Q(fr.numerator, fr.denominator)


def main():
    t0 = time.time()
    r67_src = R67.read_text() if R67.exists() else ''
    require('SitoshiPQKey/v0' in r67_src, 'R6.7.1 key_id tag present in the 0xc2 draft')
    ref_overhead = None
    for line in r67_src.splitlines():
        if line.startswith('REF_OVERHEAD_WU'):
            ref_overhead = int(line.split('=')[1].split('#')[0])
    require(ref_overhead is not None, 'R6.7 reference byte model')

    fd1 = load(t.T1060, 'r6_21_for_r2')
    FLOOR = fd1.FLOOR_WU
    budget = F(12, 10) * fd1.H_FALCON
    K = F(fd1.BLOCK_WU) / budget
    require(math.ceil(K) == FLOOR == 1446, 'R6.5 Falcon floor')

    def input_wu(n_key):
        w = (fd1.STRIPPED_INPUT_WU + 1 + fd1.cs_len(fd1.SIG_BYTES) + fd1.SIG_BYTES
             + 1 + fd1.SCRIPT_B + 1 + fd1.CONTROL_B)
        return w + (fd1.cs_len(n_key) + n_key if n_key else 0)

    require(input_wu(t.FD1_FRAME) == t.FD1_INPUT_WU, 'FD-1 weight drift')
    w_fe_min = input_wu(1 + (N * 9 + 7) // 8)
    require(w_fe_min == 1483, 'FE-1 minimum legal input weight')
    ref_w = input_wu(0)
    ref_w_r67 = fd1.SIG_BYTES + ref_overhead
    require(max(ref_w, ref_w_r67) < FLOOR, 'every 0xc4 reference is charged at the floor')

    msgs = [hashlib.sha256(b'SIT-BIP-0304 R2 typed reference stand-in sighash ' + bytes([i])).digest()
            for i in range(INPUTS_MAX)]
    keys = []
    for name in ('A', 'B'):
        with oqs.Signature(SCHEME) as s:
            pk = s.generate_keypair()
            sigs = [s.sign(m) for m in msgs]
        h = t.key_from_pk(pk)
        E = tuple(t.evals(h))
        require(intt(list(E)) == h, 'inverse evaluation map restores h')
        KE = t.eval_commitment(list(E))
        k2 = key_id(pk)
        require(k2 == rt.key_id(FALCON_ALG, pk), 'R6.7.1 key_id matches the Red-Team model')
        ops = []
        for m, sg in zip(msgs, sigs):
            require(rt.falcon_ok(m, sg, pk), 'stock verify')
            require(eval_ref_verify(E, m, sg), 'evaluation-domain verify accepts honest signature')
            op = rt.build_op(pk, m, sg, E)
            r = fe1_open(KE, m, sg, op)
            require(not isinstance(r, str) and r == E, 'FE-1 operand opens K_E')
            ops.append(op)
        keys.append({'n': name, 'pk': pk, 'E': E, 'KE': KE, 'k2': k2, 'sig': sigs, 'op': ops})
    A, B = keys
    require(len({A['k2'], A['KE'], B['k2'], B['KE']}) == 4, 'four distinct commitments')

    cross_domain = {
        'r671_key_id_as_K_E': fe1_open(A['k2'], msgs[0], A['sig'][0], A['op'][0]),
        'note': 'typed slots make a key_id/K_E collision irrelevant to soft-fork safety',
    }
    require(cross_domain['r671_key_id_as_K_E'] == 'commitment', 'R6.7.1 key_id must not open as K_E (B2)')

    def cands(i):
        out = []
        for Kk in keys:
            O = B if Kk is A else A
            s, m, n = Kk['sig'][i], msgs[i], Kk['n']
            base = [
                ('c2_disc', C2, 'disc', Kk['k2'], Kk['pk'], s),
                ('c2_ref', C2, 'ref', Kk['k2'], None, s),
                ('c4_disc', C4, 'disc', Kk['KE'], Kk['op'][i], s),
                ('c4_ref', C4, 'ref', Kk['KE'], None, s),
                ('x_c2_ref_to_KE', C2, 'ref', Kk['KE'], None, s),
                ('x_c4_ref_to_k2', C4, 'ref', Kk['k2'], None, s),
                ('c4_disc_under_k2', C4, 'disc', Kk['k2'], Kk['op'][i], s),
                ('c4_ref_foreign_sig', C4, 'ref', Kk['KE'], None, O['sig'][i]),
            ]
            for lab, ver, kind, com, pay, sg in base:
                out.append({'name': lab + '_' + n, 'ver': ver, 'kind': kind, 'commit': com,
                            'payload': pay, 'sig': sg, 'm': m})
        return out

    C = [cands(i) for i in range(INPUTS_MAX)]
    txs = []
    for L in range(1, INPUTS_MAX + 1):
        txs.extend(itertools.product(*C[:L]))
    acc = {'old': 0, 'rt_typed': 0, 'r2': 0}
    viol, disagree, reasons = [], [], {}
    for tx in txs:
        o = rt.validate(tx, 'old')[0] == 'accept'
        ty = rt.validate(tx, 'typed')[0] == 'accept'
        v = r2_validate(tx)
        r = v[0] == 'accept'
        key = v[2] or 'accept'
        reasons[key] = reasons.get(key, 0) + 1
        acc['old'] += int(o)
        acc['rt_typed'] += int(ty)
        acc['r2'] += int(r)
        names = [x['name'] for x in tx]
        if r and not o:
            viol.append(names)
        if r != ty:
            disagree.append(names)
        if r:
            for x in tx:
                if x['ver'] == C4:
                    require(x['commit'] in (A['KE'], B['KE']), 'R2 accepted a 0xc4 input with no K_E opening')
    require(not viol, 'R2 broke soft-fork inclusion: ' + json.dumps(viol[:3]))
    require(not disagree, 'R2 vs Red-Team typed model: ' + json.dumps(disagree[:3]))

    def byname(i, nm):
        return next(x for x in C[i] if x['name'] == nm)

    honest = {
        'c2_disc+c2_ref': (byname(0, 'c2_disc_A'), byname(1, 'c2_ref_A')),
        'c4_disc+c4_ref': (byname(0, 'c4_disc_A'), byname(1, 'c4_ref_A')),
        'c4_disc+c4_ref+c4_ref': (byname(0, 'c4_disc_A'), byname(1, 'c4_ref_A'), byname(2, 'c4_ref_A')),
        'c2_disc_A+c4_disc_A_same_key': (byname(0, 'c2_disc_A'), byname(1, 'c4_disc_A')),
    }
    honest_out = {k: r2_validate(tx)[0] for k, tx in honest.items()}
    require(all(v == 'accept' for v in honest_out.values()), 'honest pattern rejected: ' + json.dumps(honest_out))
    t_b = (byname(0, 'c4_disc_A'), byname(1, 'x_c2_ref_to_KE_A'))
    t_a = (byname(0, 'c2_disc_A'), byname(1, 'x_c4_ref_to_k2_A'))
    attacks = {
        'T_B_c4_disc_then_c2_ref_to_K_E': {'r2': list(r2_validate(t_b)), 'naive': rt.validate(t_b, 'naive')[0],
                                           'old': rt.validate(t_b, 'old')[0]},
        'T_A_c2_disc_then_c4_ref_to_k2': {'r2': list(r2_validate(t_a)), 'naive': rt.validate(t_a, 'naive')[0],
                                          'old': rt.validate(t_a, 'old')[0]},
    }
    require(all(a['r2'][0] == 'reject' for a in attacks.values()), 'R2 must reject T_A and T_B')

    rng = random.Random(SEED)
    dkeys = []
    for k in range(DIFF_KEYS):
        with oqs.Signature(SCHEME) as s:
            pk = s.generate_keypair()
            ms = [hashlib.sha256(b'SIT-BIP-0304 R2 differential ' + bytes([k, j])).digest() for j in range(DIFF_MSGS)]
            sg = [s.sign(m) for m in ms]
        dkeys.append((pk, tuple(t.evals(t.key_from_pk(pk))), ms, sg))
    diff = {}

    def rec(label, E, pk, m, sig):
        a = eval_ref_verify(E, m, sig)
        b = bool(VER.verify(m, sig, pk))
        d = diff.setdefault(label, {'cases': 0, 'eval_accepts': 0, 'liboqs_accepts': 0, 'disagreements': 0})
        d['cases'] += 1
        d['eval_accepts'] += int(a)
        d['liboqs_accepts'] += int(b)
        d['disagreements'] += int(a != b)

    for k, (pk, E, ms, sg) in enumerate(dkeys):
        opk, oE = dkeys[(k + 1) % DIFF_KEYS][:2]
        for m, s in zip(ms, sg):
            rec('honest', E, pk, m, s)
            rec('wrong_message', E, pk, bytes([m[0] ^ 1]) + m[1:], s)
            rec('wrong_key', oE, opk, m, s)
            rec('header_flip', E, pk, m, bytes([s[0] ^ 1]) + s[1:])
            for _ in range(DIFF_FLIPS):
                pos = rng.randrange(8, len(s) * 8)
                b = bytearray(s)
                b[pos // 8] ^= 1 << (7 - pos % 8)
                rec('sig_bit_flip', E, pk, m, bytes(b))
    diff_cases = sum(v['cases'] for v in diff.values())
    diff_dis = sum(v['disagreements'] for v in diff.values())
    require(diff_dis == 0, 'evaluation-domain reference vs liboqs C: ' + json.dumps(diff))
    require(diff['honest']['eval_accepts'] == DIFF_KEYS * DIFF_MSGS, 'honest differential accepts')

    zs = sym_lemmas(SYM_INPUTS)
    want_s = {'typed_accept_and_old_reject': 'unsat', 'naive_accept_and_old_reject_control': 'sat',
              'typed_c4_reference_without_c4_disclosure': 'unsat',
              'naive_c4_reference_without_c4_disclosure_control': 'sat'}
    require(zs == want_s, 'z3 namespace lemmas ' + json.dumps(zs))

    if t.T1032_DATA.exists():
        d = json.loads(t.T1032_DATA.read_text())['profiles']
        base = F(d['standard']['median_cpu_ns_per_payment'])
        extra = F(d['radix_stream32']['median_paired_extra_cpu_ns_per_payment'])
    else:
        base, extra = F(37813.6328125), F(1570.4453125)
    r_fd1 = (base + extra) / base
    require(r_fd1 * K <= t.FD1_INPUT_WU, 'FD-1 weight-bound')
    a, b, c, d4 = z3.Ints('n_fd1 n_fe n_ref_c2 n_ref_c4')
    cap = [a >= 0, b >= 0, c >= 0, d4 >= 0,
           t.FD1_INPUT_WU * a + w_fe_min * b + FLOOR * (c + d4) <= fd1.BLOCK_WU]

    def over(r_ref):
        s = z3.Solver()
        s.add(*cap)
        s.add(z3.ToReal(a) * qr(r_fd1) + z3.ToReal(b) * qr(F(w_fe_min) / K) + z3.ToReal(c)
              + z3.ToReal(d4) * qr(r_ref) > qr(budget))
        return str(s.check())

    zb = {'mixed_block_over_budget_r_ref_1': over(F(1)), 'control_r_ref_1p001': over(F(1001, 1000))}
    require(zb == {'mixed_block_over_budget_r_ref_1': 'unsat', 'control_r_ref_1p001': 'sat'}, 'z3 block ' + json.dumps(zb))

    honest_fe_w = sorted(input_wu(len(op)) for kk in keys for op in kk['op'])
    out = {
        'status': 'PASS',
        'rule': 'SIT-BIP-0304 R2: FE-1.4 replaced by a (leaf_version, commitment)-typed disclosure table; references resolve only within their own leaf version; 0xc4 references verify against cached E and pay the 1,446 WU floor',
        'imports': {'t1085_sha256': sha(T1085), 't1075_sha256': sha(T1075), 't1081_sha256': sha(T1081),
                    'r67_sha256': sha(R67)},
        'blockers': {
            'B1': 'closed in rule text and code: typed table; 4,368-tx check and Z3 lemma',
            'B2': 'closed: cross-domain control uses the R6.7.1 tagged key_id',
            'B3': 'partially closed: Python reference path, differential vs liboqs C and the Red-Team model; native C++ typed table and timing still open',
        },
        'enumeration': {'transactions': len(txs), 'candidates_per_input': len(C[0]), 'accepted': acc,
                        'soft_fork_violations': len(viol), 'r2_vs_redteam_typed_disagreements': len(disagree),
                        'r2_verdicts': reasons},
        'eval_reference_stats': STATS,
        'honest': honest_out,
        'attacks': attacks,
        'cross_domain_control': cross_domain,
        'eval_vs_liboqs_differential': {'cases': diff_cases, 'disagreements': diff_dis, 'by_label': diff},
        'pricing': {'floor_wu': FLOOR, 'K_wu_per_standard_check': round(float(K), 4),
                    'c4_reference_weight_wu_fd1_framing': ref_w, 'c4_reference_weight_wu_r67_model': ref_w_r67,
                    'c4_reference_charge_wu': FLOOR, 'fe1_min_input_wu': w_fe_min,
                    'fe1_honest_input_wu_min_max': [honest_fe_w[0], honest_fe_w[-1]],
                    'r_fd1': round(float(r_fd1), 4),
                    'transform_count_reference_vs_stock': [2, 3]},
        'z3_namespace': zs,
        'z3_block': zb,
        'z3_version': z3.get_version_string(),
        'scope': 'Python consensus model; real liboqs Falcon-padded-512 keys/signatures; stand-in sighashes. r_ref <= 1 rests on the reference doing a subset of stock-verify work; native timing, C++ table, block replay and Core relay remain open.',
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))


if __name__ == '__main__':
    main()
