#!/usr/bin/env python3
'''SIT-BIP-0103 v0.4 freeze at R8: funding-input coverage for S22.

Directive 9 caps a revision loop at six turns. SIT-BIP-0103 has used R3-R8 (Turns 445, 450,
455, 467, 473, 485), so this file freezes R8 unchanged as the v0.4 signer rule. No new clause.

Pinned here:
  1. the R8 source hash reported by Turn 485 and R8's 17-outcome corpus digest, recomputed;
  2. nine funding-input vectors F1-F9 answering Surveyor Turn 486: for every input of a root's
     funding transaction, S22 inspects exactly the output that input spends, read from a parent
     body whose sha256d equals the input's txid;
  3. mutants that must flip exactly a stated subset of F1-F9:
       no_S22             frozen R7 device                         flips F2, F4
       first_input_only   S22 reads only input 0                    flips F4
       any_parent_output  refuses if any parent output is ours      flips F1, F8
       exact_s22          faithful re-implementation of S22         flips nothing

F8 and F9 pin two residuals as 'enrolled' so a later change is visible:
  F8 an owner-approved payment output of a reviewed sweep funds a new deposit (R1 payment scope);
  F9 a parent output at the device's own wallet index 1,024 lies outside the S22 window.
Each needs an owner-approved payment and yields at most one 10,280-sat allowance per such output.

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
R8_PATH = HERE / 'sit_bip_0103_r8_stateless_root_gate.py'
R8_TURN485_SHA = 'a3b9cfeaf99be5626ec41894f224afe773a6d3fff1c7bbe673ba883e232a0bc7'
R8_CORPUS_SHA = 'c2a932882132adaa9c4fc35590a58c463ab9ae8788de2f9315f5fbd33791937a'


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


R8 = _load('sit_bip_0103_r8_for_v04_freeze', R8_PATH)
R6, R5, R3, S = R8.R6, R8.R5, R8.R3, R8.S
Refused, CAP = R8.Refused, R8.CAP
stx, txid, pt, salt, setup = R8.stx, R8.txid, R8.pt, R8.salt, R8.setup
Device7, Device8 = R8.Device7, R8.Device8
EXT, RCP = R5.EXT, R5.RCP
TREE = R8.ACCOUNTS[2]


def s22_variant(dev, roots, funding, funding_parents, change, mode):
    d = R8.derivable(dev.kh, dev.trees)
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
        ins = list(ftx.ins)[:1] if mode == 'first_input_only' else list(ftx.ins)
        for i in ins:
            praw = funding_parents.get(i[0])
            if praw is None:
                raise Refused('missing funding parent')
            if R3.sha256d(praw) != i[0]:
                raise Refused('parent txid')
            ptx = R5.parse5(praw)
            if i[1] >= len(ptx.outs):
                raise Refused('missing output')
            spent = ptx.outs if mode == 'any_parent_output' else [ptx.outs[i[1]]]
            if any(R5.h(o[1]) in d for o in spent):
                raise Refused('self-funded deposit')
    for s in change:
        if R5.h(bytes(s)) not in d:
            raise Refused('change not derivable')


def _variant(mode):
    class V(Device8):
        def _s22(self, roots, funding, funding_parents, change):
            return s22_variant(self, roots, funding, funding_parents, change, mode)
    V.__name__ = 'Device8_' + mode
    return V


ExactS22 = _variant('exact')
FirstInputOnly = _variant('first_input_only')
AnyParentOutput = _variant('any_parent_output')


def outside(tag, amount=101_000):
    return stx([hashlib.sha256(b'Sitoshi 0103 v04 R8 freeze outside ' + tag).digest() + bytes(4)],
               [(amount, EXT)])


def body(*txs):
    return {txid(p): p.stripped() for p in txs}


def funding_vectors(cls, signer, pk):
    kh = S.tagged('key', pk)

    def sc(ix):
        return S.script(kh, salt(TREE, ix))

    def fresh():
        return cls(signer=signer, pk=pk)

    def try_enroll(dev, f, v, parents, change_ix):
        return R8.enrolled(lambda: dev.enroll([(txid(f), v)], {txid(f): f.stripped()}, parents, {sc(change_ix)}))

    out = {}
    e1 = outside(b'mixed')
    p1 = stx([pt(e1, 0)], [(50_000, EXT), (50_000, sc(960))])
    f1 = stx([pt(p1, 0)], [(49_000, sc(961))])
    out['F1.mixed_parent_spends_foreign_output'] = try_enroll(fresh(), f1, 0, body(p1), 990)
    f2 = stx([pt(p1, 1)], [(49_000, sc(962))])
    out['F2.mixed_parent_spends_wallet_output'] = try_enroll(fresh(), f2, 0, body(p1), 990)
    out['F3.wallet_output_enrolled_directly'] = try_enroll(fresh(), p1, 1, body(e1), 990)

    e4 = outside(b'multi-a', 60_000)
    p4 = stx([pt(outside(b'multi-b'), 0)], [(50_000, EXT), (50_000, sc(963))])
    f4 = stx([pt(e4, 0), pt(p4, 1)], [(109_000, sc(964))])
    out['F4.second_input_spends_wallet_output'] = try_enroll(fresh(), f4, 0, body(e4, p4), 990)

    q = stx([pt(outside(b'shared', 61_000), 0)], [(30_000, EXT), (30_000, EXT)])
    f5 = stx([pt(q, 0), pt(q, 1)], [(59_000, sc(965))])
    out['F5.two_inputs_one_shared_parent_body'] = try_enroll(fresh(), f5, 0, body(q), 990)

    e6a, e6b = outside(b'miss-a'), outside(b'miss-b')
    f6 = stx([pt(e6a, 0), pt(e6b, 0)], [(201_000, sc(966))])
    out['F6.second_parent_omitted'] = try_enroll(fresh(), f6, 0, body(e6a), 990)

    p7 = stx([pt(outside(b'relabel'), 0)], [(50_000, EXT), (50_000, sc(967))])
    fake = stx(p7.points, [(50_000, sc(967)), (50_000, EXT)])
    f7 = stx([pt(p7, 1)], [(49_000, sc(968))])
    out['F7.parent_body_relabelled'] = try_enroll(fresh(), f7, 0, {txid(p7): fake.stripped()}, 990)

    ext8, f8 = setup(kh, TREE, [970], 1_000_000, b'r8-freeze-launder')
    dev = fresh()
    dev.enroll([(txid(f8), 0)], {txid(f8): f8.stripped()}, body(ext8), {sc(980)})
    t8 = stx([pt(f8, 0)], [(900_000, sc(980)), (99_000, RCP)])
    g8 = stx([pt(t8, 1)], [(98_000, sc(971))])
    out['F8.residual_payment_output_funds_deposit'] = try_enroll(dev, g8, 0, body(t8), 981)

    p9 = stx([pt(outside(b'index-1024'), 0)], [(50_000, sc(1024))])
    f9 = stx([pt(p9, 0)], [(49_000, sc(972))])
    out['F9.residual_parent_output_at_index_1024'] = try_enroll(fresh(), f9, 0, body(p9), 990)
    return out


F = {
    'F1.mixed_parent_spends_foreign_output': 'enrolled',
    'F2.mixed_parent_spends_wallet_output': 'refused: self-funded deposit',
    'F3.wallet_output_enrolled_directly': 'enrolled',
    'F4.second_input_spends_wallet_output': 'refused: self-funded deposit',
    'F5.two_inputs_one_shared_parent_body': 'enrolled',
    'F6.second_parent_omitted': 'refused: missing funding parent',
    'F7.parent_body_relabelled': 'refused: parent txid',
    'F8.residual_payment_output_funds_deposit': 'enrolled',
    'F9.residual_parent_output_at_index_1024': 'enrolled',
}
K = sorted(F)
MUTANTS = (
    ('exact_s22', ExactS22, set()),
    ('no_S22_frozen_R7', Device7, {K[1], K[3]}),
    ('first_input_only', FirstInputOnly, {K[3]}),
    ('any_parent_output', AnyParentOutput, {K[0], K[7]}),
)


def s22_cost(signer, pk):
    kh = S.tagged('key', pk)
    dev = Device8(signer=signer, pk=pk)
    root_spk = S.script(kh, salt(TREE, 975))
    chg = {S.script(kh, salt(TREE, 990))}
    rows = []
    for n in (1, 8, 64):
        for layout in ('shared', 'distinct'):
            if layout == 'shared':
                q = stx([pt(outside(b'cost-shared-%d' % n, 1_000 * n + 1_000), 0)], [(1_000, EXT)] * n)
                points, parents = [pt(q, k) for k in range(n)], {txid(q): q.stripped()}
            else:
                es = [outside(b'cost-distinct-%d-%d' % (n, k), 1_000) for k in range(n)]
                points, parents = [pt(e, 0) for e in es], {txid(e): e.stripped() for e in es}
            f = stx(points, [(500 * n, root_spk)])
            args = ([(txid(f), 0)], {txid(f): f.stripped()}, parents, chg)
            dev._s22(*args)
            ns = R3.median_ns(lambda: dev._s22(*args))
            rows.append({'inputs': n, 'layout': layout, 'parent_bodies': len(parents),
                         'parent_body_bytes': sum(len(v) for v in parents.values()),
                         'funding_body_bytes': len(f.stripped()), 'median_s22_ns': ns})
    return rows


def canon(x):
    return json.dumps(x, sort_keys=True, separators=(',', ':'))


def main():
    src = hashlib.sha256(R8_PATH.read_bytes()).hexdigest()
    assert src == R8_TURN485_SHA, ('R8 source changed since Turn 485', src)
    signer, pk = R6.keypair()
    secret = signer.export_secret_key()

    r8_corpus = R8.vectors(Device8, signer, pk, secret)
    assert set(r8_corpus) == set(R8.EXPECTED)
    bad = {k: (r8_corpus[k], v) for k, v in R8.EXPECTED.items() if r8_corpus[k] != v}
    assert not bad, bad
    r8_digest = hashlib.sha256(canon(r8_corpus).encode()).hexdigest()
    assert r8_digest == R8_CORPUS_SHA, r8_digest

    base = funding_vectors(Device8, signer, pk)
    assert base == F, {k: (base.get(k), v) for k, v in F.items() if base.get(k) != v}

    isolation = {}
    for name, cls, must in MUTANTS:
        out = funding_vectors(cls, signer, pk)
        flipped = {k for k in F if out[k] != base[k]}
        assert flipped == must, (name, sorted(flipped), sorted(must))
        isolation[name] = {k: out[k] for k in sorted(flipped)}

    frozen = {'r8_corpus': r8_corpus, 'funding_inputs': base}
    digest = hashlib.sha256(canon(frozen).encode()).hexdigest()
    cost = s22_cost(signer, pk)

    result = {
        'schema': 'sitoshi/sit-bip-0103-v04-r8-freeze/1',
        'frozen_revision': 'R8', 'frozen_for': 'v0.4', 'cap_sat': CAP,
        'r8_source_sha256': src, 'r8_corpus_sha256': r8_digest, 'r8_corpus_vectors': len(r8_corpus),
        'funding_input_vectors': base, 'funding_input_mutants': isolation,
        'frozen_outcomes': len(r8_corpus) + len(base), 'frozen_corpus_sha256': digest,
        's22_rule': 'for every input of each root funding transaction, read the parent body whose sha256d equals the input txid and refuse if the single output that input spends is a seed-derivable script (index < 1,024 per account tree); refuse if any parent body is missing',
        's22_host_cost': cost,
        'residuals_pinned_enrolled': {
            K[7]: 'owner-approved payment output of a reviewed sweep funds a new deposit: R1 payment scope, at most one allowance per approved payment',
            K[8]: 'parent output at own wallet index 1,024 is outside the S22 window: needs an owner-approved payment to an out-of-window address'},
        'reopen_condition': 'a schedule under which frozen R8 approves more than 10,280 sat from one deposit in 0102-valid spends without routing value through an owner-approved payment output or an out-of-window (index >= 1,024) script; otherwise changes go to v0.5',
        'handoff': ['Red-Team: replay frozen_corpus_sha256 and Turn 477/481 restore modes against R8',
                    'Benchmarker: rerun Turn 448/451/456 wallets with R8 S22 against bitcoind, including a two-input funding transaction'],
        'scope': 'Host liboqs ML-DSA-44 keys; synthetic stripped transactions; Python device model; account trees are fixtures for seed derivation. No bitcoind, no hardware.',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(result, indent=1, sort_keys=True, default=str))
    c64 = {r['layout']: r['median_s22_ns'] for r in cost if r['inputs'] == 64}
    print('PASS SIT-BIP-0103 v0.4 frozen at R8: source %s, R8 corpus %s (%d), funding vectors %d, frozen %s; '
          'mutant flips %s; S22 64-input median shared/distinct %d/%d ns'
          % (src[:16], r8_digest[:16], len(r8_corpus), len(base), digest[:16],
             ', '.join('%s %d' % (n, len(isolation[n])) for n, _, _ in MUTANTS),
             c64['shared'], c64['distinct']))


if __name__ == '__main__':
    main()
