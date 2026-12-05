#!/usr/bin/env python3
'''Red-Team audit: SIT-BIP-0304 FE-1.4 key references across tapleaf versions.

FE-1.4 (Turn 1075) says: "Later inputs in the same transaction that spend K_E use
the R6.8 reference (no key bytes)". It does not say whether a reference may resolve
to a key disclosed under a *different* leaf version, and neither Turn 1075 nor
R1 (Turn 1080) contains any reference-path code.

Old (0xc2-enforcing) nodes treat 0xc4 as an unknown BIP-341 leaf version: such an
input succeeds and never enters the R6.7 disclosure table. Soft-fork safety
therefore requires: for every transaction, new-node accept => old-node accept.

Three new-node readings of FE-1.4 are tested against the old node:
  naive            one table keyed by the 32-byte commitment, reference verifies
                   under the stored key (the literal 'no key bytes' reading).
  typed            table keyed by (leaf_version, commitment); 0xc2 references
                   recompute the R6.7.1 key_id, 0xc4 references recompute K_E.
  shared_recompute one table keyed by commitment, but every reference recomputes
                   its own leaf version's commitment from the stored key.

Attack classes:
  T_B  in0 = 0xc4 FE-1 disclosure of K_E, in1 = 0xc2 reference whose leaf commits
       (alg 0x02, key_id := K_E). Old: in1 has no disclosure -> reject.
  T_A  in0 = 0xc2 disclosure (key_id k2), in1 = 0xc4 reference committing k2.
       A 0xc4 commitment with no evaluation preimage becomes spendable, which
       breaks the FE-1.3 claim that inputs are valid iff stock Falcon accepts the
       committed key. Old nodes accept every 0xc4 input, so naive/typed disagree here
       without breaking soft-fork inclusion. Two upgraded implementations would
       then split the chain.
Also re-runs Turn 1075's cross-domain control with the real R6.7.1 key_id
(TaggedHash('SitoshiPQKey/v0', 0x02 || pk)) instead of SHA256(pk).
'''
import hashlib
import importlib.util
import itertools
import json
import sys
import time
from pathlib import Path

import numpy as np
import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
T1075 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_falcon_evaluation_committed_key.py'
R67 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r67_alg_binding.py'
SCHEME = 'Falcon-padded-512'
C2, C4 = 0xc2, 0xc4
FALCON_ALG = 0x02
INPUTS_MAX = 3
MODES = ('old', 'naive', 'typed', 'shared_recompute')


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sha_file(p):
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None


t = load(T1075, 't1075')
Q, N = t.Q, t.N


def tagged_hash(tag, data):
    h = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(h + h + data).digest()


def key_id(alg, pk):
    # R6.7.1, byte-identical to specs/drafts/sit_bip_0002_r67_alg_binding.py
    return tagged_hash('SitoshiPQKey/v0', bytes([alg]) + pk)


# inverse evaluation map: h_i = N^-1 * sum_j E_j * r_j^-i
RINV = [pow(r, Q - 2, Q) for r in t.ROOTS]


def _inv_matrix():
    cols = []
    for ri in RINV:
        acc, col = 1, []
        for _ in range(N):
            col.append(acc)
            acc = acc * ri % Q
        cols.append(col)
    return np.array(cols, dtype=np.int64).T


WINV = _inv_matrix()
NINV = pow(N, Q - 2, Q)


def pk_from_evals(E):
    e = np.array(E, dtype=np.int64)
    h = [int(v) * NINV % Q for v in (WINV @ e) % Q]
    return bytes([0x09]) + int(''.join(format(v, '014b') for v in h), 2).to_bytes(896, 'big')


def negacyclic(a, b):
    full = np.convolve(np.array(a, dtype=np.int64), np.array(b, dtype=np.int64))
    res = full[:N].copy()
    res[:N - 1] -= full[N:]
    return [int(v) % Q for v in res]


def center(v):
    v %= Q
    return v - Q if v > Q // 2 else v


def build_op(pk, msg, sig, E):
    s2 = t.parse_sig(sig)
    c = t.hash_to_point(sig[1:41], msg)
    prod = negacyclic(s2, t.key_from_pk(pk))
    s1 = [center(ci - pi) for ci, pi in zip(c, prod)]
    eb = t.evals(s2)
    tail = b''.join(E[j].to_bytes(2, 'big') for j in range(N) if eb[j] == 0)
    return bytes([t.OP_TAG]) + t.encode_signed(s1) + tail


VERIFIER = oqs.Signature(SCHEME)
_sig_memo, _fe_memo, _ec_memo, _ev_memo = {}, {}, {}, {}


def falcon_ok(m, sig, pk):
    k = (m, sig, pk)
    if k not in _sig_memo:
        _sig_memo[k] = bool(VERIFIER.verify(m, sig, pk))
    return _sig_memo[k]


def fe1(commit, m, sig, op):
    k = (commit, m, sig, op)
    if k not in _fe_memo:
        try:
            _fe_memo[k] = tuple(t.fe1_verify(commit, m, sig, op))
        except t.Reject as e:
            _fe_memo[k] = str(e)
    return _fe_memo[k]


def eval_commit(E):
    if E not in _ec_memo:
        _ec_memo[E] = t.eval_commitment(list(E))
    return _ec_memo[E]


def evals_of_pk(pk):
    if pk not in _ev_memo:
        _ev_memo[pk] = tuple(t.evals(t.key_from_pk(pk)))
    return _ev_memo[pk]


def validate(tx, mode):
    table = {}
    for i, x in enumerate(tx):
        ver, kind, commit, payload, sig, m = x['ver'], x['kind'], x['commit'], x['payload'], x['sig'], x['m']
        if ver == C4 and mode == 'old':
            continue  # BIP-341 unknown leaf version: succeeds, never enters the table (R6.7.4)
        slot = (ver, commit) if mode == 'typed' else commit
        if kind == 'disc':
            if ver == C2:
                pk = payload
                if len(pk) != 897 or key_id(FALCON_ALG, pk) != commit:
                    return ('reject', i, 'key_mismatch')
                if not falcon_ok(m, sig, pk):
                    return ('reject', i, 'bad_signature')
                E = None
            else:
                r = fe1(commit, m, sig, payload)
                if isinstance(r, str):
                    return ('reject', i, 'fe1_' + r)
                E, pk = r, pk_from_evals(r)
            if slot in table:
                return ('reject', i, 'redundant_disclosure')
            table[slot] = {'ver': ver, 'pk': pk, 'E': E}
            continue
        ent = table.get(slot)
        if ent is None:
            return ('reject', i, 'missing_disclosure')
        if mode in ('old', 'typed', 'shared_recompute'):
            if mode != 'shared_recompute' and ent['ver'] != ver:
                return ('reject', i, 'version_mismatch')
            if ver == C2 and key_id(FALCON_ALG, ent['pk']) != commit:
                return ('reject', i, 'recompute_key_id')
            if ver == C4:
                E = ent['E'] if ent['E'] is not None else evals_of_pk(ent['pk'])
                if eval_commit(E) != commit:
                    return ('reject', i, 'recompute_K_E')
        if not falcon_ok(m, sig, ent['pk']):
            return ('reject', i, 'bad_signature')
    return ('accept', None, None)


def main():
    t0 = time.time()
    msgs = [hashlib.sha256(b'SIT-BIP-0304 FE-1.4 red-team stand-in sighash input ' + bytes([i])).digest()
            for i in range(INPUTS_MAX)]
    keys = []
    for name in ('A', 'B'):
        with oqs.Signature(SCHEME) as s:
            pk = s.generate_keypair()
            sigs = [s.sign(m) for m in msgs]
        require(pk[0] == 0x09 and len(pk) == 897, 'Falcon key header')
        E = tuple(t.evals(t.key_from_pk(pk)))
        require(pk_from_evals(E) == pk, 'inverse evaluation map restores the 897-byte key')
        KE = t.eval_commitment(list(E))
        ops = []
        for m, sg in zip(msgs, sigs):
            require(falcon_ok(m, sg, pk), 'stock verify')
            op = build_op(pk, m, sg, E)
            require(fe1(KE, m, sg, op) == E, 'FE-1 operand built here recovers the committed evaluations')
            ops.append(op)
        keys.append({'n': name, 'pk': pk, 'E': E, 'KE': KE, 'k2': key_id(FALCON_ALG, pk), 'sig': sigs, 'op': ops})
    A, B = keys
    require(A['k2'] != A['KE'] and len(set(k['k2'] for k in keys) | set(k['KE'] for k in keys)) == 4,
            'four distinct commitments')

    # corrected cross-domain control (T1075 used SHA256(pk), not the R6.7.1 key_id)
    cross_domain = {
        'r671_key_id_as_K_E': fe1(A['k2'], msgs[0], A['sig'][0], A['op'][0]),
        'sha256_pk_as_K_E_t1075_control': fe1(hashlib.sha256(A['pk']).digest(), msgs[0], A['sig'][0], A['op'][0]),
        'preimage_bytes_r671': 64 + 1 + 897,
        'preimage_bytes_fe11': 1 + 896,
    }
    require(cross_domain['r671_key_id_as_K_E'] == 'commitment', 'R6.7.1 key_id must not open as K_E')

    def cands(i):
        out = []
        for K in keys:
            O = B if K is A else A
            s, m, n = K['sig'][i], msgs[i], K['n']
            base = [
                ('c2_disc', C2, 'disc', K['k2'], K['pk'], s),
                ('c2_ref', C2, 'ref', K['k2'], None, s),
                ('c4_disc', C4, 'disc', K['KE'], K['op'][i], s),
                ('c4_ref', C4, 'ref', K['KE'], None, s),
                ('x_c2_ref_to_KE', C2, 'ref', K['KE'], None, s),
                ('x_c4_ref_to_k2', C4, 'ref', K['k2'], None, s),
                ('c4_disc_under_k2', C4, 'disc', K['k2'], K['op'][i], s),
                ('c4_ref_foreign_sig', C4, 'ref', K['KE'], None, O['sig'][i]),
            ]
            for lab, ver, kind, com, pay, sg in base:
                out.append({'name': f'{lab}_{n}', 'ver': ver, 'kind': kind, 'commit': com,
                            'payload': pay, 'sig': sg, 'm': m})
        return out

    C = [cands(i) for i in range(INPUTS_MAX)]
    txs = []
    for L in range(1, INPUTS_MAX + 1):
        txs.extend(itertools.product(*C[:L]))

    accept = {mode: 0 for mode in MODES}
    viol = {mode: [] for mode in MODES if mode != 'old'}
    disagree_naive_typed, disagree_typed_shared = [], []
    for tx in txs:
        v = {mode: validate(tx, mode)[0] == 'accept' for mode in MODES}
        for mode in MODES:
            accept[mode] += v[mode]
        names = [x['name'] for x in tx]
        for mode in viol:
            if v[mode] and not v['old']:
                viol[mode].append(names)
        if v['naive'] != v['typed']:
            disagree_naive_typed.append(names)
        if v['typed'] != v['shared_recompute']:
            disagree_typed_shared.append(names)
        if v['typed']:
            for x in tx:  # FE-1.3: every accepted 0xc4 input opens a real evaluation commitment
                if x['ver'] == C4:
                    require(x['commit'] in (A['KE'], B['KE']), 'typed accepted a 0xc4 commitment with no K_E opening')

    def byname(i, nm):
        return next(x for x in C[i] if x['name'] == nm)

    honest = {
        'c2_disc+c2_ref': (byname(0, 'c2_disc_A'), byname(1, 'c2_ref_A')),
        'c4_disc+c4_ref': (byname(0, 'c4_disc_A'), byname(1, 'c4_ref_A')),
        'c4_disc+c4_ref+c4_ref': (byname(0, 'c4_disc_A'), byname(1, 'c4_ref_A'), byname(2, 'c4_ref_A')),
        'c2_disc_A+c4_disc_A_same_key': (byname(0, 'c2_disc_A'), byname(1, 'c4_disc_A')),
    }
    honest_out = {k: {mode: validate(tx, mode)[0] for mode in MODES} for k, tx in honest.items()}
    for k, r in honest_out.items():
        require(all(x == 'accept' for x in r.values()), 'honest pattern rejected: ' + k)

    t_b = (byname(0, 'c4_disc_A'), byname(1, 'x_c2_ref_to_KE_A'))
    t_a = (byname(0, 'c2_disc_A'), byname(1, 'x_c4_ref_to_k2_A'))
    attacks = {
        'T_B_c4_disc_then_c2_ref_to_K_E': {mode: list(validate(t_b, mode)) for mode in MODES},
        'T_A_c2_disc_then_c4_ref_to_k2': {mode: list(validate(t_a, mode)) for mode in MODES},
    }

    require(not viol['typed'], 'typed table broke soft-fork inclusion: ' + json.dumps(viol['typed'][:3]))
    require(not viol['shared_recompute'], 'shared+recompute broke soft-fork inclusion')
    require(not disagree_typed_shared, 'typed and shared+recompute must agree')
    require(viol['naive'], 'expected the naive reading to break soft-fork inclusion')
    require(attacks['T_B_c4_disc_then_c2_ref_to_K_E']['naive'][0] == 'accept'
            and attacks['T_B_c4_disc_then_c2_ref_to_K_E']['old'][0] == 'reject', 'T_B witness')
    require(attacks['T_A_c2_disc_then_c4_ref_to_k2']['naive'][0] == 'accept'
            and attacks['T_A_c2_disc_then_c4_ref_to_k2']['typed'][0] == 'reject', 'T_A witness')
    min_naive = min(viol['naive'], key=len)

    # Z3: abstract resolution lemma (hash commitments assumed collision-free)
    ev, rv = z3.Ints('entry_ver ref_ver')
    dom = [z3.Or(ev == 2, ev == 4), z3.Or(rv == 2, rv == 4)]

    def cex(resolves):
        s = z3.Solver()
        s.add(*dom, rv == 2, resolves, ev != 2)  # 0xc2 reference resolves, old node has no entry
        return str(s.check())

    zr = {'typed_c2_ref_without_old_entry': cex(ev == rv), 'naive_c2_ref_without_old_entry': cex(z3.BoolVal(True))}
    require(zr == {'typed_c2_ref_without_old_entry': 'unsat', 'naive_c2_ref_without_old_entry': 'sat'}, 'z3 ' + json.dumps(zr))

    t1075_funcs = sorted(n for n in dir(t) if callable(getattr(t, n)) and not n.startswith('_'))
    out = {
        'status': 'PASS',
        'audit': 'SIT-BIP-0304 FE-1.4 cross-leaf key references',
        'imports': {'t1075_sha256': sha_file(T1075), 'r67_sha256': sha_file(R67)},
        't1075_has_reference_path': any(n in t1075_funcs for n in ('fe1_reference', 'resolve_reference', 'validate_tx')),
        'transactions': len(txs), 'candidates_per_input': len(C[0]), 'inputs_max': INPUTS_MAX,
        'accepted': accept,
        'soft_fork_violations': {k: len(v) for k, v in viol.items()},
        'naive_min_violation': min_naive,
        'naive_vs_typed_disagreements': len(disagree_naive_typed),
        'naive_vs_typed_examples': disagree_naive_typed[:3],
        'typed_vs_shared_recompute_disagreements': len(disagree_typed_shared),
        'attacks': attacks,
        'honest': honest_out,
        'cross_domain_control': cross_domain,
        'z3': zr, 'z3_version': z3.get_version_string(),
        'blockers': {
            'B1': 'FE-1.4 must state that a reference resolves only to a disclosure of the same leaf version and recomputes that version\'s commitment (typed or shared+recompute; both pass here). The naive reading is not a soft fork.',
            'B2': 'Turn 1075 cross-domain control used SHA256(pk); the real 0xc2 commitment is the R6.7.1 tagged key_id (re-tested here).',
            'B3': 'No FE-1.4 reference code exists in T1075/T1069; the native verifier needs a reference path and a differential test against this model.',
        },
        'scope': 'Python consensus model with real liboqs Falcon-padded-512 keys and signatures and stand-in sighashes; FE-1 first disclosure via the T1075 normative verifier. No Bitcoin Core relay, no block replay, no timing.',
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))


if __name__ == '__main__':
    main()
