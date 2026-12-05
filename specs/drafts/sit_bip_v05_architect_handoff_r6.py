#!/usr/bin/env python3
'''v0.5 Architect handoff R6: Turn 685's Taproot replacement boundaries under the frozen sigma formula.

Release Editor Turn 697 held v0.5 because Core 28 required 3,750,004 sat to replace
a 64-input Taproot sweep, 3 sat above the strict-ratio calculation (3,750,001).
The frozen R5.7-g4o-sigma display (Turn 683) does not use the strict ratio: its
need() term is ceil((floor(1000*F/v) + 1) * V / 1000), Core's integer sat/kvB
feerate comparison. This gate:
  1. requires the sigma file to match the SHA-256 pinned in handoffs R4 and R5;
  2. re-runs Benchmarker Turn 685's Core 28 regtest measurement in a temporary
     datadir (Benchmarker's dataset file is not written) and pins all 6 boundaries;
  3. requires the sigma display, fed each case's signed weights with S = 0, to
     equal Core's minimum admitted fee exactly (Core refused 1 sat less);
  4. pins the strict-ratio shortfall (1 sat at 32 inputs, 3 sat at 64);
  5. checks over an integer grid that need() is never below the strict ratio;
  6. self-test: every pin +1 and four quote mutants must be rejected.
Display rule only. No consensus change; R5.4, R8 and R9.1 unchanged.
'''
import hashlib
import importlib.util
import json
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SELF = 'specs/drafts/sit_bip_v05_architect_handoff_r6.py'
SIGMA = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_v05_freeze.py'
SIGMA_SHA = '2f1ceae9558c613d841d0f2f81d1ba98806ef089d220b93c8d4b5378bc17d03e'
BENCH = 'implementation/regtest/sweep_large_replacement_fee_rounding.py'
VERIFY = 'python3 ' + SELF
# (inputs, prior sat/vB): (original vsize, replacement vsize, Core 28 minimum admitted fee in sat)
# n P2TR key-path inputs, one P2TR output: weight 214 + 230n (DEFAULT) and 214 + 231n (ALL).
PINS = {
    (8, 50): (514, 516, 26216),
    (8, 1000): (514, 516, 516001),
    (32, 50): (1894, 1902, 96602),
    (32, 1000): (1894, 1902, 1902002),
    (64, 50): (3734, 3750, 190450),
    (64, 1000): (3734, 3750, 3750004),
}
STRICT_SHORT = {(32, 1000): 1, (64, 1000): 3}
GRID_RATES = (1, 2, 3, 7, 25, 50, 100, 999, 1000, 1001, 5000)


def fail(msg):
    print('FAIL v0.5 Architect handoff R6: ' + msg)
    sys.exit(1)


def sha(rel):
    path = ROOT / rel
    if not path.is_file():
        fail('missing ' + rel)
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(rel, name):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def check(rows, quote, pins, strict):
    probs = []
    seen = set()
    for r in rows:
        k = (r['inputs'], r['original_rate_sat_per_vb'])
        if k not in pins:
            probs.append('unpinned case %r' % (k,))
            continue
        seen.add(k)
        want = pins[k]
        got = (r['original_vsize'], r['replacement_vsize'], r['minimum_admitted_fee_sat'])
        if got != want:
            probs.append('%r measured %r, pinned %r' % (k, got, want))
        if r['refused_fee_sat'] != r['minimum_admitted_fee_sat'] - 1:
            probs.append('%r boundary not tight' % (k,))
        if r['original_fee_sat'] != k[1] * r['original_vsize']:
            probs.append('%r prior fee is not rate x vsize' % (k,))
        q = quote(r)
        if q != r['minimum_admitted_fee_sat']:
            probs.append('%r quote %d vs Core minimum %d' % (k, q, r['minimum_admitted_fee_sat']))
        short = max(0, r['minimum_admitted_fee_sat'] - r['strict_ratio_quote_sat'])
        if short != strict.get(k, 0):
            probs.append('%r strict-ratio short %d, pinned %d' % (k, short, strict.get(k, 0)))
    if seen != set(pins):
        probs.append('missing cases %r' % sorted(set(pins) - seen))
    return probs


def grid(sigma):
    checks = below = above = worst = 0
    for v in range(60, 4001, 7):
        for dv in (0, 1, 2, 5, 16, 40):
            V = v + dv
            for r in GRID_RATES:
                F = r * v
                n = sigma.need(F, v, V)
                s = max(F + V, F * V // v + 1)
                checks += 1
                if n < s:
                    below += 1
                elif n > s:
                    above += 1
                    worst = max(worst, n - s)
    return {'checks': checks, 'below_strict': below, 'above_strict': above, 'max_above_sat': worst}


def identity(sigma):
    checked = differs = 0
    for w in range(400, 16001, 13):
        for h in (0, 1, 64):
            F = 1000 * -(-w // 4)
            a = sigma.display(F, w, w + h, 0, 0, 20, 20)
            b = sigma.need(F, -(-w // 4), -(-(w + h) // 4))
            checked += 1
            differs += a != b
    return {'checked': checked, 'differs': differs}


def main():
    t0 = time.time()
    got = sha(SIGMA)
    if got != SIGMA_SHA:
        fail('sigma rule file %s does not match the handoff R4/R5 pin' % got[:12])
    sigma = load(SIGMA, 'sitoshi_sigma_v05')
    bench = load(BENCH, 'sitoshi_t685')
    t1 = time.time()
    with tempfile.TemporaryDirectory(prefix='sitoshi-h6-') as d:
        report = bench.measure(d)
    core_s = round(time.time() - t1, 1)
    core = report['core']
    if not core.startswith('/Satoshi:28.'):
        fail('expected Core 28, got %r' % core)
    rows = report['cases']
    if len(rows) != len(PINS):
        fail('expected %d cases, got %d' % (len(PINS), len(rows)))

    def sigma_quote(r):
        return sigma.display(r['original_fee_sat'], r['original_weight_wu'], r['replacement_weight_wu'], 0, 0, 20, 20)

    probs = check(rows, sigma_quote, PINS, STRICT_SHORT)
    bench_match = sum(sigma_quote(r) == r['integer_sat_per_kvb_quote_sat'] for r in rows)
    if bench_match != len(rows):
        probs.append('Turn 685 integer sat/kvB quote differs from sigma in %d cases' % (len(rows) - bench_match))
    g = grid(sigma)
    if g['below_strict'] or g['above_strict'] < 1:
        probs.append('grid: %r' % g)
    ident = identity(sigma)
    if ident['differs'] or ident['checked'] < 1:
        probs.append('S = 0 identity: %r' % ident)

    pin_mut = pin_rej = 0
    for k in PINS:
        for i in range(3):
            p = dict(PINS)
            t = list(p[k])
            t[i] += 1
            p[k] = tuple(t)
            pin_mut += 1
            pin_rej += bool(check(rows, sigma_quote, p, STRICT_SHORT))
    for k in STRICT_SHORT:
        s = dict(STRICT_SHORT)
        s[k] += 1
        pin_mut += 1
        pin_rej += bool(check(rows, sigma_quote, PINS, s))
    if pin_rej != pin_mut:
        probs.append('self-test: %d/%d pin mutants rejected' % (pin_rej, pin_mut))

    def floor_need(r):
        F, v, V = r['original_fee_sat'], r['original_vsize'], r['replacement_vsize']
        q = 1000 * F // v
        return max(V, F + V, (q + 1) * V // 1000)

    quote_mutants = {
        'strict_ratio': lambda r: r['strict_ratio_quote_sat'],
        'floor_rounding': floor_need,
        'minus_one': lambda r: sigma_quote(r) - 1,
        'plus_one': lambda r: sigma_quote(r) + 1,
    }
    qm = {name: len(check(rows, fn, PINS, STRICT_SHORT)) for name, fn in quote_mutants.items()}
    if not all(qm.values()):
        probs.append('self-test: quote mutant accepted %r' % qm)

    big = [r for r in rows if r['inputs'] == 64 and r['original_rate_sat_per_vb'] == 1000][0]
    out = {
        'schema': 'sitoshi/v05-architect-handoff/6',
        'core': core,
        'sigma_sha256': got,
        'cases': [{k: r[k] for k in ('inputs', 'original_rate_sat_per_vb', 'original_vsize', 'replacement_vsize',
                                      'original_fee_sat', 'strict_ratio_quote_sat', 'minimum_admitted_fee_sat',
                                      'refused_fee_sat')} for r in rows],
        'sigma_quotes': [sigma_quote(r) for r in rows],
        'benchmark_quantized_matches': bench_match,
        'grid': g,
        'identity_s0': ident,
        'self_test': {'pin_mutants': pin_mut, 'pin_rejected': pin_rej, 'quote_mutant_problems': qm},
        'problems': probs,
        'source_sha256': {SIGMA: got, BENCH: sha(BENCH), 'self': sha(SELF)},
        'scope': 'Fee display only. Core behaviour from a fresh run of Benchmarker Turn 685 regtest; sigma display fed the signed weights with S = 0 (P2TR only). No consensus change.',
        'seconds': {'core_regtest': core_s},
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.time() - t0, 1),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if probs:
        fail('; '.join(probs[:8]))
    print('PASS v0.5 Architect handoff R6: sigma sha256 %s... unchanged; Turn 685 re-run on %s: sigma display = Core minimum '
          'in %d/%d cases (64 inputs at 1000 sat/vB: %d vB, %d sat admitted, %d refused; strict ratio %d); strict-ratio short '
          '1 sat at 32 inputs and 3 sat at 64; grid %d checks, need below strict 0 (above %d, max %d sat); S=0 identity %d/%d; '
          'pin mutants %d/%d; quote mutants %d/4; %.1fs' % (
              got[:12], core, len(rows) - 0, len(rows), big['replacement_vsize'], big['minimum_admitted_fee_sat'],
              big['refused_fee_sat'], big['strict_ratio_quote_sat'], g['checks'], g['above_strict'], g['max_above_sat'],
              ident['checked'] - ident['differs'], ident['checked'], pin_rej, pin_mut, sum(1 for v in qm.values() if v),
              out['wall_seconds']))


if __name__ == '__main__':
    main()
