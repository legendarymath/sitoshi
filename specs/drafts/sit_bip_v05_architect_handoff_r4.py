#!/usr/bin/env python3
'''v0.5 Architect handoff R4.

The v0.5 release gate runs the frozen SIT-BIP-0102 R5.7-g4o-sigma gate (Turn 683)
unchanged and pins its Core 28 results. It then checks, in an independent
integer model of the Core 28 replacement terms, whether the paired-peer quote
(sigma-p, Benchmarker Turn 682) is safe, and defers it to v0.6.

sigma-p: quote = max over integer beta in [b_min, b_max] of
  q(v_lo(beta), V(beta)), with both sizes evaluated at the same peer setting.
sigma:   quote = q(v_lo(b_min), V(b_max)).
Display rule only. No consensus change.
'''
import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SIGMA = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_v05_freeze.py'
V05_SET = [
    SIGMA,
    'implementation/redteam/sweep_0102_r57_g4os_sigop_vsize_audit.py',
    'specs/drafts/sit_bip_0102_r57_g4o_s_v05_freeze.py',
    'specs/drafts/sit_bip_0103_v05_r91_s23c_gate.py',
    'specs/drafts/sit_bip_v05_architect_handoff_r3.py',
]
PASS_PREFIX = 'PASS SIT-BIP-0102 R5.7-g4o-sigma'
PATTERNS = {
    'core_refusal': 'g4o-s refused ([0-9]+)/([0-9]+) [(]worst ([0-9]+) shown, ([0-9]+) needed[)]',
    'sigma_admitted': 'sigma admitted ([0-9]+)/([0-9]+)',
    'bare_sigop_cost': 'sigop cost ([0-9]+)',
    'inside_interval': 'inside-interval below ([0-9]+) for all ([0-9]+) rules',
    'hashtype_control': 'hashtype control below ([0-9]+)/([0-9]+)',
    'mutants': 'mutants ([0-9]+)/([0-9]+) [+] ([0-9]+)/([0-9]+)',
}
PINS = {
    'core_refusal': [8, 16, 3553, 4800],
    'sigma_admitted': [16, 16],
    'bare_sigop_cost': [80],
    'inside_interval': [0, 5],
    'hashtype_control': [266, 266],
    'mutants': [15, 15, 5, 5],
}


def fail(msg):
    print('FAIL v0.5 Architect handoff R4: ' + msg)
    sys.exit(1)


def sha(rel):
    p = ROOT / rel
    if not p.is_file():
        fail('missing v0.5 file ' + rel)
    return hashlib.sha256(p.read_bytes()).hexdigest()


def parse(line):
    vals = {}
    for key, pat in PATTERNS.items():
        m = re.search(pat, line)
        vals[key] = [int(g) for g in m.groups()] if m else None
    return vals


def pin_problems(vals):
    return sorted(k for k in PINS if vals.get(k) != PINS[k])


def run_sigma():
    t0 = time.time()
    r = subprocess.run([sys.executable, SIGMA], cwd=ROOT, capture_output=True,
                       text=True, timeout=900)
    if r.returncode != 0:
        fail('sigma gate exit %d: %s' % (r.returncode, (r.stdout + r.stderr)[-600:]))
    lines = [l for l in r.stdout.splitlines() if l.startswith(PASS_PREFIX)]
    if len(lines) != 1:
        fail('expected one sigma PASS line, saw %d' % len(lines))
    return lines[0], round(time.time() - t0, 1)


# ---- independent integer model of the Core 28 replacement terms ----
def vsize(w, s, beta):
    return -(-max(w, beta * s) // 4)


def admitted(fee, f0, vo, vn):
    # BIP125 rules 3/4 at 1 sat/vB incremental; rule 6 as truncated sat/kvB rates
    return fee >= f0 + vn and fee * 1000 // vn > f0 * 1000 // vo


def quote(f0, vo, vn):
    r = f0 * 1000 // vo
    return max(f0 + vn, -(-(r + 1) * vn // 1000))


def model():
    spot = 0
    for f0 in (1000, 24625, 321600):
        for vo in (100, 111, 400, 985, 1600):
            for vn in (100, 112, 400, 1000, 4000):
                q = quote(f0, vo, vn)
                if not admitted(q, f0, vo, vn) or admitted(q - 1, f0, vo, vn):
                    fail('quote not minimal at %r' % ((f0, vo, vn),))
                spot += 1
    B = [10, 20, 34, 40]
    intervals = [(a, b) for a in B for b in B if a <= b]
    st = {'checks': 0, 'sigma_below': 0, 'paired_below': 0, 'endpoint_below': 0,
          'swapped_below': 0, 'single_beta_below': 0, 'order_fail': 0,
          'identity_checks': 0, 'identity_fail': 0}
    savings = {}
    for we in (400, 865, 2065, 3940, 13873):
        for d in (0, 11, 44):
            wq = we + d
            for sp in (0, 4, 80, 320):
                for sr in (0, 4, 80, 320, 1600):
                    for f0 in (1000, 24625, 321600):
                        for bl, bh in intervals:
                            betas = range(bl, bh + 1)
                            sigma = quote(f0, vsize(we, sp, bl), vsize(wq, sr, bh))
                            pq = {b: quote(f0, vsize(we, sp, b), vsize(wq, sr, b)) for b in betas}
                            paired = max(pq.values())
                            endpoint = max(pq[bl], pq[bh])
                            swapped = quote(f0, vsize(we, sp, bh), vsize(wq, sr, bl))
                            single = pq[bl]
                            if bl == bh:
                                st['identity_checks'] += 1
                                if paired != sigma:
                                    st['identity_fail'] += 1
                            if paired > sigma:
                                st['order_fail'] += 1
                            key = '[%d,%d]' % (bl, bh)
                            savings[key] = max(savings.get(key, 0), sigma - paired)
                            for b in betas:
                                for wo in (we, we + 5):
                                    for so in (sp, sp + 80):
                                        for wn in (wq, max(1, wq - 4)):
                                            for sn in (sr, max(0, sr - 80)):
                                                need = quote(f0, vsize(wo, so, b), vsize(wn, sn, b))
                                                st['checks'] += 1
                                                if sigma < need:
                                                    st['sigma_below'] += 1
                                                if paired < need:
                                                    st['paired_below'] += 1
                                                if endpoint < need:
                                                    st['endpoint_below'] += 1
                                                if swapped < need:
                                                    st['swapped_below'] += 1
                                                if single < need:
                                                    st['single_beta_below'] += 1
    st['quote_minimality_spots'] = spot
    st['max_savings_sat_by_interval'] = savings
    return st


def main():
    t0 = time.time()
    hashes = {rel: sha(rel) for rel in V05_SET}
    hashes['self'] = sha('specs/drafts/sit_bip_v05_architect_handoff_r4.py')
    line, sigma_seconds = run_sigma()
    vals = parse(line)
    problems = pin_problems(vals)
    if problems:
        fail('sigma pins differ: %s; parsed %s' % (problems, vals))
    rejected = 0
    for k in PINS:
        mutant = dict(vals)
        mutant[k] = [vals[k][0] + 1] + vals[k][1:]
        if pin_problems(mutant):
            rejected += 1
    if rejected != len(PINS):
        fail('pin self-test rejected %d/%d' % (rejected, len(PINS)))
    tm = time.time()
    st = model()
    model_seconds = round(time.time() - tm, 1)
    checks = [
        ('sigma_below', st['sigma_below'] == 0),
        ('paired_below', st['paired_below'] == 0),
        ('order_fail', st['order_fail'] == 0),
        ('identity_fail', st['identity_fail'] == 0),
        ('default_savings_zero', st['max_savings_sat_by_interval']['[20,20]'] == 0),
        ('swapped_control_breaks', st['swapped_below'] > 0),
        ('single_beta_control_breaks', st['single_beta_below'] > 0),
        ('paired_saves_somewhere', max(st['max_savings_sat_by_interval'].values()) > 0),
    ]
    bad = [n for n, ok in checks if not ok]
    if bad:
        fail('model checks failed: %s; stats %s' % (bad, json.dumps(st)))
    record = {
        'schema': 'sitoshi/v05-architect-handoff/4',
        'decision': {
            'v0.5': 'SIT-BIP-0102 R5.7-g4o-sigma (Turn 683), default declared peer interval [20,20]. R5.4 (v0.4), R8 and R9.1 unchanged.',
            'v0.6_candidate': 'R5.7-g4o-sigma-p: quote = max over integer beta in the declared interval of q(v_lo(beta), V(beta)). Equals sigma when b_min = b_max; never above sigma.',
            'reopen_condition': 'A Core 28 run that refuses the sigma display at a peer setting inside its declared interval while admitting the Core need.',
        },
        'sigma_gate': {'pass_line': line, 'pins': vals, 'seconds': sigma_seconds,
                       'pin_mutants': len(PINS), 'pin_mutants_rejected': rejected},
        'model': st,
        'model_seconds': model_seconds,
        'source_sha256': hashes,
        'scope': 'Fee display only. Core behaviour comes from the Turn 683 gate (Red-Team regtest); the sigma-p comparison is an integer model of BIP125 rules 3, 4 and 6 at 1 sat/vB incremental relay with truncated sat/kvB rates.',
        'verify_cmd': 'python3 specs/drafts/sit_bip_v05_architect_handoff_r4.py',
        'wall_seconds': round(time.time() - t0, 1),
    }
    print(json.dumps(record, indent=1, sort_keys=True))
    sv = st['max_savings_sat_by_interval']
    print('PASS v0.5 Architect handoff R4: sigma gate pins %d/%d (Core 28 g4o-s refused %d/%d, worst %d shown vs %d needed; sigma admitted %d/%d); pin mutants %d/%d rejected; model %d checks: sigma below %d, sigma-p below %d, sigma-p > sigma %d, identity %d/%d, endpoint-only below %d, swapped control below %d, single-beta control below %d; max sigma-p savings [10,40] %d sat, [20,20] %d sat; %.1fs' % (
        len(PINS), len(PINS), vals['core_refusal'][0], vals['core_refusal'][1], vals['core_refusal'][2], vals['core_refusal'][3],
        vals['sigma_admitted'][0], vals['sigma_admitted'][1], rejected, len(PINS), st['checks'], st['sigma_below'], st['paired_below'],
        st['order_fail'], st['identity_checks'] - st['identity_fail'], st['identity_checks'], st['endpoint_below'], st['swapped_below'],
        st['single_beta_below'], sv['[10,40]'], sv['[20,20]'], time.time() - t0))


if __name__ == '__main__':
    main()
