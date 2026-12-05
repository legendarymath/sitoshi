#!/usr/bin/env python3
'''SIT-BIP-0102 v0.6 freeze: sigma-ws-imd plus the coordinator readback rule RB.

Turn 727 priced an unconfirmed child of the original sweep from the coordinator getmempoolentry readback
(D_fee, D_size), but did not say how the signer obtains or rejects that readback. Benchmarker Turn 726 showed that one
getmempoolentry call separates seven states of one sweep (absent, parent only, unrelated payment, one child, two
children, shared grandchild counted once, confirmed). Benchmarker Turn 724 showed that the same 6-input replacement
bytes need 399 sat before the original reaches a default peer, 1,837 sat after, and 1,995 sat on a 5,000 sat/kvB peer
that never received the original.

Frozen readback rule RB (v0.6), applied before any fee is computed:
  RB1 getmempoolentry(original txid) on the coordinator node. RPC error -5 (not in mempool) -> no quote.
      L1-prime bounds the floor only while the original is resident. Without it, a peer floor of 5,605 sat/kvB
      already refuses the 2,236-sat quote for the Turn 724 fixture.
  RB2 fees.modified != fees.base, or fees.base != F -> no quote (prioritisetransaction delta or wrong original).
  RB3 descendantcount = 1 requires descendantsize = v and fees.descendant = F, else no quote.
  RB4 descendantcount > 1 requires fees.descendant > F and descendantsize > v, else no quote.
  RB5 otherwise D_fee = fees.descendant (sat), D_size = descendantsize, and
      quote = quote_wsimd(F, v_lo, v_hi, i_max, D_fee, D_size) from Turn 727, unchanged.
v0.5 label (final): sigma quotes only when RB1-RB3 hold with descendantcount = 1 (the Turn 726 withhold decision).

Timebox (directive 9): sigma revisions ran in Turns 694, 712, 718, 723, 727 and 728. This file freezes sigma-ws-imd + RB
as the v0.6 sweep fee display. Reopen only for an underquote inside the label with an exact readback while the
original is resident. Every other finding becomes a label limit or a v0.7 item.

Gate:
  G1 re-runs the Turn 727 gate unchanged, pins its 4 deterministic grid counts and requires 0 underquotes.
  G2 replays Benchmarker Turn 726 on a fresh Core 28 node without rewriting its dataset. The v0.5 and v0.6
     decisions must match all 7 snapshots. Priced rows must quote at least the Core model and above sigma-ws-im.
  G3 replays Benchmarker Turn 724 without rewriting its dataset, applying RB to live getmempoolentry reads. It must
     withhold before broadcast and on the 5,000 sat/kvB peer without the original, quote 2,236 sat after broadcast,
     confirm that Core admits the 2,236-sat probe, and derive the 5,605 sat/kvB no-original refusal floor.
  G4 checks 9 readback vectors, including fee-delta and inconsistent-total rejections.
Fee display only. No consensus change; R5.4 (v0.4), R8 and R9.1 are unchanged.
'''
import hashlib
import importlib.util
import json
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SELF = 'specs/drafts/sit_bip_0102_v06_sigma_readback_freeze.py'
WSIMD = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_wsimd_v06_freeze.py'
WSIM = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_wsim_v06_freeze.py'
SIGMA_V05 = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_v05_freeze.py'
AUDIT = 'implementation/redteam/sweep_0102_r57_sigma_descendant_floor_audit.py'
DESC = 'implementation/regtest/sweep_descendant_quote_gate.py'
PRES = 'implementation/regtest/sweep_receiver_original_presence.py'
PINNED_SHA = {
    SIGMA_V05: '2f1ceae9558c613d841d0f2f81d1ba98806ef089d220b93c8d4b5378bc17d03e',
    WSIM: '4e47b7cc46b7a89f8c3561eaf834b505301d1eb26d23e6a8849a58e9b50c350c',
    WSIMD: '442af78a4b774cc80448c764d90b0a5b543fa62ccff9b4462339d70cb9b8513f',
}
WSIMD_PREFIX = 'PASS SIT-BIP-0102 R5.7-g4o-sigma-ws-imd v0.6 candidate'
WSIMD_RE = re.compile(
    'grid ([0-9]+) checks [(]([0-9]+) congested[)]: under ([0-9]+), audit sigma_d identity fails ([0-9]+), '
    'no-descendant reduction fails ([0-9]+)/([0-9]+), cost bound fails ([0-9]+), exact ([0-9]+)/([0-9]+)')
G1_PINS = {'checks': 281696, 'congested': 207968, 'reduce_checks': 3072, 'exact': 4608}
EXPECT_726 = {
    'before_broadcast': ('withhold', 'original_absent'),
    'parent_only': ('quote', 'no_descendants'),
    'unrelated_payment_added': ('quote', 'no_descendants'),
    'one_child': ('withhold', 'priced'),
    'two_children': ('withhold', 'priced'),
    'shared_grandchild': ('withhold', 'priced'),
    'after_confirmation': ('withhold', 'original_absent'),
}
T724 = {'prior_fee': 778, 'prior_vsize': 169, 'replacement_vsize': 399, 'before': 399, 'after': 1837,
        'no_original_5000': 1995, 'quote': 2236, 'refusal_floor': 5605}
T0 = time.time()


def fail(msg):
    print('FAIL SIT-BIP-0102 v0.6 sigma readback freeze: ' + json.dumps(msg, default=str)[:1500])
    sys.exit(1)


def require(cond, msg):
    if not cond:
        fail(msg)


def sha(rel):
    p = ROOT / rel
    require(p.is_file(), 'missing ' + rel)
    return hashlib.sha256(p.read_bytes()).hexdigest()


def cdiv(a, b):
    return -(-a // b)


def load(rel, name):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# ---- rule RB ----
ABSENT = {'decision': 'withhold_original_absent'}


def v05_decision(rb):
    return 'quote' if rb['decision'] == 'descendant_check_passed' else 'withhold'


def v06_readback(rb, f, v, fees=None):
    '''Rule RB. Returns ((D_fee, D_size) or None, reason).'''
    if rb['decision'] == 'withhold_original_absent':
        return None, 'original_absent'
    if fees is not None and (fees['modified'] != fees['base'] or fees['base'] != f):
        return None, 'fee_delta'
    n, dfee, dsize = rb['inclusive_count'], rb['inclusive_modified_fee_sat'], rb['inclusive_vsize']
    if n == 1:
        if dfee != f or dsize != v:
            return None, 'self_entry_mismatch'
        return (dfee, dsize), 'no_descendants'
    if dfee <= f or dsize <= v:
        return None, 'descendant_totals_inconsistent'
    return (dfee, dsize), 'priced'


def rb_row(n, dfee, dsize):
    return {'decision': 'descendant_check_passed' if n == 1 else 'withhold_descendants_present',
            'inclusive_count': n, 'inclusive_modified_fee_sat': dfee, 'inclusive_vsize': dsize}


VECTORS = [
    (ABSENT, None, 'original_absent'),
    (rb_row(1, 778, 169), None, 'no_descendants'),
    (rb_row(1, 779, 169), None, 'self_entry_mismatch'),
    (rb_row(1, 778, 170), None, 'self_entry_mismatch'),
    (rb_row(2, 778, 280), None, 'descendant_totals_inconsistent'),
    (rb_row(2, 3240, 169), None, 'descendant_totals_inconsistent'),
    (rb_row(1, 778, 169), {'base': 778, 'modified': 1778}, 'fee_delta'),
    (rb_row(1, 900, 169), {'base': 900, 'modified': 900}, 'fee_delta'),
    (rb_row(3, 4000, 400), {'base': 778, 'modified': 778}, 'priced'),
]


def g4(wsimd):
    ok = 0
    for rb, fees, want in VECTORS:
        got, why = v06_readback(rb, 778, 169, fees)
        require(why == want and (got is None) == (want not in ('no_descendants', 'priced')),
                ['G4 vector', rb, fees, want, why])
        if got is not None:
            require(wsimd.quote_wsimd(778, 169, 399, 1000, *got) is not None, ['G4 accepted readback not quoted', rb])
        ok += 1
    return ok


# ---- G1 ----
def g1():
    t = time.time()
    r = subprocess.run([sys.executable, WSIMD], cwd=ROOT, capture_output=True, text=True, timeout=900)
    require(r.returncode == 0, ['Turn 727 gate exit', r.returncode, (r.stdout + r.stderr)[-600:]])
    lines = [l for l in r.stdout.splitlines() if l.startswith(WSIMD_PREFIX)]
    require(len(lines) == 1, 'expected one Turn 727 PASS line, saw %d' % len(lines))
    m = WSIMD_RE.search(lines[0])
    require(m is not None, ['Turn 727 PASS line did not parse', lines[0][:400]])
    checks, cong, under, idf, rf, rc, cbf, ex, ext = map(int, m.groups())
    got = {'checks': checks, 'congested': cong, 'reduce_checks': rc, 'exact': ext}
    require(got == G1_PINS, ['G1 pins', got])
    require(under == 0 and idf == 0 and rf == 0 and cbf == 0 and ex == ext, ['G1 grid failures', m.groups()])
    mutants = sum(int(dict(got, **{k: got[k] + 1}) != G1_PINS) for k in G1_PINS)
    require(mutants == len(G1_PINS), 'G1 pin mutants %d' % mutants)
    return {'pass_line': lines[0], 'pins': got, 'under': under, 'pin_mutants_rejected': [mutants, len(G1_PINS)],
            'seconds': round(time.time() - t, 1)}


# ---- G2 ----
def g2(wsimd, wsim, audit, desc):
    t = time.time()
    with desc.isolated_node() as rpc:
        res = desc.run(rpc)
    require(res.get('result') == 'PASS', ['G2 Turn 726 fixture', res.get('result')])
    orig = res['payments']['original']
    f, v = orig['fee'], orig['vsize']
    stages = [s['stage'] for s in res['snapshots']]
    require(sorted(stages) == sorted(EXPECT_726), ['G2 stages', stages])
    rows = []
    for s in res['snapshots']:
        v5 = v05_decision(s)
        got, why = v06_readback(s, f, v)
        require((v5, why) == EXPECT_726[s['stage']], ['G2 decision', s['stage'], v5, why, s])
        row = {'stage': s['stage'], 'v05': v5, 'v06': why, 'quote_sat': None}
        if got is not None:
            dfee, dsize = got
            q = wsimd.quote_wsimd(f, v, v, 1000, dfee, dsize)
            qm = wsim.quote_wsim(f, v, v, 1000)
            need = audit.core_model(f, v, v, dfee, 1000, 1000, 1000)
            require(q is not None and q >= need, ['G2 underquote vs Core model', s['stage'], q, need])
            if why == 'no_descendants':
                require(q == qm, ['G2 no-descendant quote differs from sigma-ws-im', q, qm])
            else:
                require(q > qm and need > qm, ['G2 descendant not priced', s['stage'], q, qm, need])
            row.update({'descendant_fee_sat': dfee, 'descendant_vsize': dsize, 'quote_sat': q,
                        'sigma_ws_im_sat': qm, 'core_model_sat': need, 'descendant_line_sat': q - qm})
        rows.append(row)
    return {'core': res['core'], 'original_txid': res['original_txid'], 'original_fee_sat': f, 'original_vsize': v,
            'rows': rows, 'v05_quotes': sum(r['v05'] == 'quote' for r in rows),
            'v06_quotes': sum(r['quote_sat'] is not None for r in rows),
            'v06_priced': sum(r['v06'] == 'priced' for r in rows),
            'max_descendant_line_sat': max([r.get('descendant_line_sat', 0) for r in rows]),
            'seconds': round(time.time() - t, 1)}


# ---- G3 ----
def g3(wsimd, pres):
    t = time.time()

    def readback(rpc, txid):
        try:
            e = rpc('getmempoolentry', [txid])
        except RuntimeError as exc:
            text = str(exc)
            require('getmempoolentry' in text and '-5' in text, ['G3 unexpected RPC error', text])
            return ABSENT, None
        fees = {'base': pres.sats(e['fees']['base']), 'modified': pres.sats(e['fees']['modified'])}
        return rb_row(e['descendantcount'], pres.sats(e['fees']['descendant']), e['descendantsize']), fees

    with tempfile.TemporaryDirectory(prefix='sitoshi-v06-rb-') as temp:
        d = Path(temp)
        with pres.node(d, 1000) as rpc:
            core = rpc('getnetworkinfo')['subversion']
            prior, cands = pres.fixtures(rpc)
            f, v, V = prior['fee_sat'], prior['vsize'], cands[0]['vsize']
            require((f, v, V) == (T724['prior_fee'], T724['prior_vsize'], T724['replacement_vsize']),
                    ['G3 fixture drift', f, v, V])
            rb0, fees0 = readback(rpc, prior['txid'])
            got0, why0 = v06_readback(rb0, f, v, fees0)
            require(got0 is None and why0 == 'original_absent', ['G3 before broadcast', why0])
            before = pres.measure(rpc, 'default_before_original', 1000, False, prior, cands, T724['before'])
            require(pres.admission(rpc, prior)['allowed'], 'G3 original not admissible')
            require(rpc('sendrawtransaction', [prior['raw']]) == prior['txid'], 'G3 original submission failed')
            rb1, fees1 = readback(rpc, prior['txid'])
            got1, why1 = v06_readback(rb1, f, v, fees1)
            require(why1 == 'no_descendants', ['G3 resident readback', why1, rb1, fees1])
            after = pres.measure(rpc, 'default_after_original', 1000, True, prior, cands, T724['after'])
            q = wsimd.quote_wsimd(f, v, V, 1000, *got1)
            probe = [p for p in after['probes'] if p['fee_sat'] == q]
            require(q == T724['quote'] and len(probe) == 1 and probe[0]['allowed'], ['G3 quote admission', q, probe])
        with pres.node(d, 5000) as rpc:
            rb2, fees2 = readback(rpc, prior['txid'])
            got2, why2 = v06_readback(rb2, f, v, fees2)
            require(got2 is None and why2 == 'original_absent', ['G3 peer without original', why2])
            higher = pres.measure(rpc, 'higher_floor_without_original', 5000, False, prior, cands,
                                  T724['no_original_5000'])

    def need_absent(m):
        return cdiv(m * V, 1000)

    require(need_absent(1000) == before['lowest_accepted_sat'] and need_absent(5000) == higher['lowest_accepted_sat'],
            ['G3 no-original model', before['lowest_accepted_sat'], higher['lowest_accepted_sat']])
    m = (q * 1000) // V
    while need_absent(m) <= q:
        m += 1
    l1 = (1000 * f) // v + 1000
    require(m == T724['refusal_floor'] and m > l1, ['G3 refusal floor', m, l1])
    return {'core': core, 'prior_fee_sat': f, 'prior_vsize': v, 'replacement_vsize': V,
            'before_original_core_min_sat': before['lowest_accepted_sat'],
            'after_original_core_min_sat': after['lowest_accepted_sat'],
            'no_original_5000_core_min_sat': higher['lowest_accepted_sat'],
            'resident_readback': {'rb': rb1, 'fees': fees1}, 'quote_sat': q, 'quote_admitted': True,
            'no_original_refusal_floor_sat_per_kvb': m, 'l1_bound_sat_per_kvb': l1,
            'seconds': round(time.time() - t, 1)}


def main():
    hashes = {rel: sha(rel) for rel in (SIGMA_V05, WSIM, WSIMD, AUDIT, DESC, PRES)}
    hashes['self'] = sha(SELF)
    for rel, want in PINNED_SHA.items():
        require(hashes[rel] == want, ['pinned hash changed', rel, hashes[rel]])
    wsimd = load(WSIMD, 'sigma_wsimd_v06')
    wsim = load(WSIM, 'sigma_wsim_v06')
    audit = load(AUDIT, 'rt_descendant_floor_audit')
    desc = load(DESC, 'bench_descendant_gate')
    pres = load(PRES, 'bench_original_presence')
    for mod, names in ((wsimd, ('quote_wsimd',)), (wsim, ('quote_wsim',)), (audit, ('core_model',)),
                       (desc, ('isolated_node', 'run')),
                       (pres, ('node', 'fixtures', 'measure', 'admission', 'sats'))):
        for n in names:
            require(callable(getattr(mod, n, None)), 'missing callable ' + n)
    vec = g4(wsimd)
    r1 = g1()
    r2 = g2(wsimd, wsim, audit, desc)
    r3 = g3(wsimd, pres)
    record = {
        'schema': 'sitoshi/sit-bip-0102-v06-sigma-readback-freeze/1',
        'decision': {
            'v0.6_frozen': ('R5.7-g4o-sigma-ws-imd (Turn 727, sha 442af78a...) plus readback rule RB: '
                            'getmempoolentry(original) on the coordinator; RPC -5 -> no quote; fees.modified != '
                            'fees.base or fees.base != F -> no quote; descendantcount 1 requires descendantsize = v '
                            'and fees.descendant = F; descendantcount > 1 requires fees.descendant > F and '
                            'descendantsize > v; otherwise D_fee = fees.descendant, D_size = descendantsize.'),
            'v0.5_label_final': ('sigma unchanged (sha 2f1ceae9...); quote only when the original is resident with '
                                 'descendantcount 1 and no fee delta, -bytespersigop = 20, -incrementalrelayfee, '
                                 '-minrelaytxfee and mempoolminfee <= 1000 sat/kvB.'),
            'timebox': 'Sixth sigma revision (Turns 694-728); frozen for v0.6 under directive 9.',
            'reopen_condition': ('A Core 28 peer inside the label refuses sigma-ws-imd while the original is resident '
                                 'and the RB readback is exact. Everything else becomes a label limit or a v0.7 item.'),
            'out_of_label': 'More than one direct conflict; fee deltas on descendants; peers whose mempool differs from the coordinator read.',
        },
        'g1_turn727_gate': r1,
        'g2_turn726_replay': r2,
        'g3_turn724_replay': r3,
        'g4_vectors': [vec, len(VECTORS)],
        'source_sha256': hashes,
        'scope': ('Fee display only. Fresh Core 28 regtest replays of Benchmarker Turns 726 and 724 (datasets not '
                  'rewritten) and Turn 727 gate. No consensus change; R5.4, R8 and R9.1 unchanged.'),
        'verify_cmd': 'python3 ' + SELF,
        'wall_seconds': round(time.time() - T0, 1),
    }
    print(json.dumps(record, indent=1, sort_keys=True, default=str))
    print('PASS SIT-BIP-0102 v0.6 sigma-ws-imd + readback rule RB frozen: Turn 727 gate grid %d checks under 0, '
          'exact %d; Turn 726 replay on %s 7/7 snapshots (v0.5 quotes %d, v0.6 quotes %d, child-priced %d, max '
          'descendant line %d sat); Turn 724 replay: withhold before broadcast and on the 5000 sat/kvB peer without '
          'the original (Core %d), quote %d admitted with original resident (Core %d); no-original refusal floor %d '
          'sat/kvB > L1 bound %d; vectors %d/%d; %.1fs' % (
              r1['pins']['checks'], r1['pins']['exact'], r2['core'], r2['v05_quotes'], r2['v06_quotes'],
              r2['v06_priced'], r2['max_descendant_line_sat'], r3['no_original_5000_core_min_sat'], r3['quote_sat'],
              r3['after_original_core_min_sat'], r3['no_original_refusal_floor_sat_per_kvb'],
              r3['l1_bound_sat_per_kvb'], vec, len(VECTORS), time.time() - T0))


if __name__ == '__main__':
    main()
