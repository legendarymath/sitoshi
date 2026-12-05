#!/usr/bin/env python3
'''SIT-BIP-0103 v0.5 freeze candidate at R9: the S23 enroll meter, unchanged.

R9 took four turns (601 draft, 612 and 622 reverted, 628 passed). Directive 9 allows six, so this
file freezes R9 as the v0.5 signer rule and adds no clause. R8 stays the v0.4 rule.

Pinned here:
  1. the R9 source hash reported by Turn 628, plus the R8 and Turn 490 freeze hashes R9 builds on;
  2. R8's 17-outcome corpus digest and F1-F9 reproduced by Device9;
  3. nine named layouts with fixed Device9 outcomes, an untouched sealed state after every
     refusal, and hashed bytes <= 2 x the funding plus parent bytes the host supplied;
  4. one mutant per S23 clause, each required to flip exactly its own layout:
       no_L1   root limit removed          roots_1025                -> enrolled
       no_L2   change limit raised to 256  change_256                -> error: struct.error
       no_W2   parent-count limit removed  parents_1025              -> enrolled
       no_W13  byte limit removed          max_size_parents_one_over -> enrolled
       no_T    body table without caching  no outcome flips; hash bound broken on
                                           honest_1024_roots and duplicate_root_x1024
  5. a fresh 300-enroll R8 / Device8W / R9 differential on a seed Turn 628 did not use.

Deferred to v0.6, not changed here: Red-Team Turn 618 notes that no stripped transaction in a valid
block exceeds 1,000,000 bytes. W1/W3 already cap the sum of distinct bodies at 4,000,000 bytes, so a
per-body cap would only refuse bodies that cannot be mined; it does not change the work bound.

Scope: host liboqs ML-DSA-44 keys, synthetic stripped transactions, Python device model. No bitcoind.
'''
import contextlib
import hashlib
import importlib.util
import io
import json
import sys
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
R9_PATH = HERE / 'sit_bip_0103_r9_s23_enroll_meter.py'
R9_TURN628_SHA = 'ba1bcd0651a6ec6bbf04aa72e53be9bcd4e35d18adc4c407229aff464afaf567'
DIFF_SEED = 0x50230629
DIFF_CASES = 300
BIG = 1 << 40


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


R9 = _load('sit_bip_0103_r9_for_v05_freeze', R9_PATH)
SW, FZ, R8, R6, R5, S = R9.SW, R9.FZ, R9.R8, R9.R6, R9.R5, R9.S
Device9, BodyTable, Refused, LIMIT = R9.Device9, R9.BodyTable, R9.Refused, R9.LIMIT


class NoCacheTable(BodyTable):
    '''Mutant table: forgets every body, so each access hashes and parses again.'''

    def get(self, m, t):
        self.cache.pop((m, t), None)
        return BodyTable.get(self, m, t)


class NoTable(Device9):
    def enroll(self, roots, funding, funding_parents, change, cap=R9.CAP, rule=R5.RULE_ID):
        self.last_table = None
        roots = list(roots)
        if len(roots) > self.root_limit:
            raise Refused('root limit')
        if len(frozenset(change)) > self.change_limit:
            raise Refused('change limit')
        tb = NoCacheTable(funding, funding_parents)
        self.last_table = tb
        self._w123(tb, roots, funding, funding_parents)
        self._s22_once(tb, roots, change)
        return self._r5_once(tb, roots, change, cap, rule)


class NoL1(Device9):
    root_limit = BIG


class NoW2(Device9):
    max_parents = BIG


class NoW13(Device9):
    max_bytes = BIG


EXPECTED = {
    'honest_1024_roots': 'enrolled',
    'roots_1025': 'refused: root limit',
    'duplicate_root_x1024': 'refused: root enrolled',
    'parents_1024': 'enrolled',
    'parents_1025': 'refused: ' + LIMIT,
    'max_size_parents_fit': 'enrolled',
    'max_size_parents_one_over': 'refused: ' + LIMIT,
    'change_255': 'enrolled',
    'change_256': 'refused: change limit',
}
MUTANTS = (
    ('no_L1', NoL1, {'roots_1025': 'enrolled'}),
    ('no_L2', R9.Device9Change256, {'change_256': 'error: struct.error'}),
    ('no_W2', NoW2, {'parents_1025': 'enrolled'}),
    ('no_W13', NoW13, {'max_size_parents_one_over': 'enrolled'}),
    ('no_T', NoTable, {}),
)
NO_T_MUST_BREAK = {'honest_1024_roots', 'duplicate_root_x1024'}


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def provided(args):
    return sum(len(v) for v in args[1].values()) + sum(len(v) for v in args[2].values())


def build_layouts(pk):
    kh = S.tagged('key', pk)

    def sc(ix):
        return S.script(kh, R9.salt(R9.TREE, ix))

    lay = {}
    lay['honest_1024_roots'] = R9.honest(sc, 1024, b'a')
    lay['roots_1025'] = R9.honest(sc, 1025, b'b')
    lay['duplicate_root_x1024'] = R9.duplicate(sc, 1024)
    lay['parents_1024'] = R9.parent_count(sc, 1024)
    lay['parents_1025'] = R9.parent_count(sc, 1025)
    lay['max_size_parents_fit'] = R9.max_size(sc, 0)[1]
    lay['max_size_parents_one_over'] = R9.max_size(sc, 1)[1]
    lay['change_255'] = R9.change_count(sc, 255)
    lay['change_256'] = R9.change_count(sc, 256)
    return lay


def run(cls, signer, pk, args):
    fresh = R9.sealed_digest(cls(signer=signer, pk=pk))
    dev = cls(signer=signer, pk=pk)
    with R9.meter() as m:
        out, pin, seal = R9.attempt(dev, args)
    return {'outcome': out, 'pin': pin, 'hashed_bytes': m[0], 'sealed_unchanged': seal == fresh}


def main():
    r9_src = sha(R9_PATH)
    assert r9_src == R9_TURN628_SHA, ('R9 source changed since Turn 628', r9_src)
    fz_src = SW.sha(SW.FREEZE_PATH)
    assert fz_src == SW.FREEZE_TURN490_SHA, ('Turn 490 freeze source changed', fz_src)
    r8_src = SW.sha(FZ.R8_PATH)
    assert r8_src == FZ.R8_TURN485_SHA, ('R8 source changed since Turn 485', r8_src)

    signer, pk = R6.keypair()
    secret = signer.export_secret_key()

    corpus = R8.vectors(Device9, signer, pk, secret)
    assert set(corpus) == set(R8.EXPECTED), sorted(set(corpus) ^ set(R8.EXPECTED))
    bad = {k: (corpus.get(k), v) for k, v in R8.EXPECTED.items() if corpus.get(k) != v}
    assert not bad, bad
    corpus_digest = hashlib.sha256(FZ.canon(corpus).encode()).hexdigest()
    assert corpus_digest == FZ.R8_CORPUS_SHA, corpus_digest
    fvec = FZ.funding_vectors(Device9, signer, pk)
    assert fvec == FZ.F, {k: (fvec.get(k), v) for k, v in FZ.F.items() if fvec.get(k) != v}

    lay = build_layouts(pk)
    sizes = {k: provided(a) for k, a in lay.items()}
    base = {k: run(Device9, signer, pk, a) for k, a in lay.items()}
    got = {k: r['outcome'] for k, r in base.items()}
    assert got == EXPECTED, {k: (got[k], EXPECTED[k]) for k in EXPECTED if got[k] != EXPECTED[k]}
    refusals = 0
    for k, r in base.items():
        enrolled = r['outcome'] == 'enrolled'
        refusals += 0 if enrolled else 1
        assert r['sealed_unchanged'] != enrolled, (k, r)
        assert r['hashed_bytes'] <= 2 * sizes[k], (k, r['hashed_bytes'], sizes[k])
    assert base['roots_1025']['hashed_bytes'] == 0, base['roots_1025']
    assert base['change_256']['hashed_bytes'] == 0, base['change_256']

    isolation = {}
    for name, cls, must in MUTANTS:
        res = {k: run(cls, signer, pk, a) for k, a in lay.items()}
        flips = {k: res[k]['outcome'] for k in lay if res[k]['outcome'] != got[k]}
        assert flips == must, (name, flips, must)
        for k in lay:
            if got[k] == 'enrolled' and res[k]['outcome'] == 'enrolled':
                assert res[k]['pin'] == base[k]['pin'], (name, k)
        broken = sorted(k for k in lay if res[k]['hashed_bytes'] > 2 * sizes[k])
        if name == 'no_T':
            assert NO_T_MUST_BREAK <= set(broken), (name, broken)
        else:
            assert not broken, (name, broken)
        isolation[name] = {'flips': flips, 'hash_bound_broken': broken,
                           'hashed_bytes': {k: res[k]['hashed_bytes'] for k in broken}}

    diff = R9.differential(signer, pk, DIFF_CASES, DIFF_SEED)
    assert diff['mismatch_count'] == 0, diff
    assert diff['r9_bound_violations'] == 0, diff
    assert 'enrolled' in diff['outcomes'] and len(diff['outcomes']) >= 5, diff['outcomes']

    frozen = {'r8_corpus': corpus, 'funding_inputs': fvec, 'layout_outcomes': got}
    frozen_digest = hashlib.sha256(FZ.canon(frozen).encode()).hexdigest()

    result = {
        'schema': 'sitoshi/sit-bip-0103-v05-r9-freeze/1',
        'frozen_revision': 'R9', 'frozen_for': 'v0.5 (candidate; R8 remains v0.4)', 'cap_sat': R9.CAP,
        'r9_source_sha256': r9_src, 'r8_source_sha256': r8_src, 'turn490_freeze_sha256': fz_src,
        'r8_corpus_sha256': corpus_digest, 'r8_corpus_vectors': len(corpus),
        'funding_input_vectors': fvec,
        'layouts': {k: dict(base[k], provided_body_bytes=sizes[k]) for k in lay},
        'clause_mutants': isolation,
        'differential_fresh_seed': diff,
        'frozen_corpus_sha256': frozen_digest,
        's23_rule': {
            'L1': 'refuse root limit if an enroll names more than 1,024 roots',
            'L2': 'refuse change limit if it declares more than 255 change scripts',
            'W1_W3': '4,000,000 bytes of distinct funding plus referenced parent bodies before hashing any parent',
            'W2': 'refuse if more than 1,024 distinct parents are referenced',
            'T': 'one (map, txid) body table per enroll; each body hashed and parsed at most once by the table',
            'order': 'L1, L2, W1-W3, S22, R5 enroll; every refusal precedes any sealed-state change'},
        'deferred_v0_6': 'per-body 1,000,000-byte stripped cap (Red-Team Turn 618): refuses only unmineable bodies; aggregate work bound unchanged',
        'reopen_condition': 'an enroll on which R9 and frozen R8 disagree outside L1/L2/W1-W3, or hashes more than 2 x the supplied body bytes',
        'scope': 'Host liboqs ML-DSA-44 keys; synthetic stripped transactions; Python device model. No bitcoind, no hardware.',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(result, indent=1, sort_keys=True, default=str))
    print('PASS SIT-BIP-0103 v0.5 freeze candidate R9: source %s; corpus %s (%d) and F1-F9; 9 layouts, '
          'sealed state untouched on %d refusals; no_L1/no_L2/no_W2/no_W13 flip one layout each; '
          'no_T breaks hash bound on %s; differential %d enrolls seed %#x 0 mismatches; frozen %s'
          % (r9_src[:16], corpus_digest[:16], len(corpus), refusals,
             ','.join(isolation['no_T']['hash_bound_broken']), diff['cases'], DIFF_SEED, frozen_digest[:16]))


if __name__ == '__main__':
    main()
