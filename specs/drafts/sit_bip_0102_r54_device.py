#!/usr/bin/env python3
'''SIT-BIP-0102 R5.4 signer exported for Red-Team's R5.3-e acceptance gate (Turn 529).

Turn 529's gate tests any draft named sit_bip_0102_r5[4-9]*.py that exposes Device.release(..., ceiling=...).
The R5.4 freeze (Turn 528) is sit_bip_0102_v04_r54_fee_ceiling_freeze.py and calls its signer Device54,
so the gate ran with "no later SIT-BIP-0102 draft on disk". This file changes no rule. It loads the
frozen R5.4 file by path, pins its SHA-256 to the value Turn 528 printed, and exports Device = Device54.

Run directly, it checks three things in parallel:
  1. Red-Team's gate, unmodified, discovers this file and reports 'passes R5.3-e gate': the 8 fixed
     scenarios match the expected labels and refusal counts, and 400 random restore/rollback/tamper
     schedules leave 0 sat beyond what NEW screens showed.
  2. The R5.4 freeze still passes with outcome hash abadc594...
  3. The same gate code, fed three R5.4 signer mutants from the freeze file (host ceiling on bump,
     no fee check, unsealed log), reports 'fails R5.3-e gate' for each.
Scope: as the gate and the freeze; seeded ML-DSA-44, synthetic outpoints, no device or display.
'''
import concurrent.futures as cf
import contextlib
import hashlib
import importlib.util
import inspect
import io
import json
import subprocess
import sys
import time
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SELF = Path(__file__).resolve()
FREEZE = HERE / 'sit_bip_0102_v04_r54_fee_ceiling_freeze.py'
GATE = ROOT / 'implementation' / 'redteam' / 'sweep_0102_r53e_acceptance_gate.py'
FREEZE_SHA_PIN = '3dd03a8e090f66d7aed34c36666031cef0b1a82a53e197192e49a13c70d8ea79'
OUTCOMES_PIN = 'abadc5946e909aa37ebf01c6eacc9555d0eb37bacdd1f2b5fb0a97578da258bf'
MUTANTS = {'host_ceiling_on_bump': 'HostCeilingOnBump', 'no_fee_check': 'NoFeeCheck',
           'unsealed_log_trusted': 'Unsealed54'}
PASS_STATUS = 'passes R5.3-e gate'
FAIL_STATUS = 'fails R5.3-e gate'
SCHEDULES = 400


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


FREEZE_SHA_SEEN = sha(FREEZE)
F = load('sit_bip_0102_v04_r54_for_gate_export', FREEZE)
Device = F.Device54


def fail(msg):
    print('FAIL SIT-BIP-0102 R5.4 gate export: ' + str(msg))
    sys.exit(1)


def parse_report(text):
    i = text.find('{\n')
    if i < 0:
        return None
    try:
        obj, _ = json.JSONDecoder().raw_decode(text[i:])
    except ValueError:
        return None
    return obj


def last_status_line(text):
    lines = [x for x in text.splitlines() if x.startswith('PASS ') or x.startswith('FAIL ')]
    return lines[-1] if lines else ''


def run(cmd):
    t = time.time()
    p = subprocess.run(cmd, cwd=str(ROOT), capture_output=True, text=True, timeout=1200)
    return {'rc': p.returncode, 'out': p.stdout, 'err': p.stderr[-1500:], 'seconds': round(time.time() - t, 2)}


def mutant_mode(name):
    cls = getattr(F, MUTANTS[name])
    g = load('redteam_r53e_gate_for_mutant_' + name, GATE)
    g.discover = lambda: (cls, {'searched': [], 'found': [], 'tested': 'mutant:' + name,
                                'status': 'not evaluated'})
    buf = io.StringIO()
    rc = 0
    with contextlib.redirect_stdout(buf):
        try:
            g.main()
        except SystemExit as exc:
            rc = exc.code if isinstance(exc.code, int) else 1
    rep = parse_report(buf.getvalue()) or {}
    cand = rep.get('candidate', {})
    print(json.dumps({'mutant': name, 'gate_rc': rc, 'status': cand.get('status'),
                      'problem_scenarios': [p[0] for p in cand.get('problems', [])],
                      'random': cand.get('random')}, sort_keys=True, default=str))


def main():
    t0 = time.time()
    if FREEZE_SHA_SEEN != FREEZE_SHA_PIN:
        fail('R5.4 freeze source %s differs from Turn 528 pin %s' % (FREEZE_SHA_SEEN, FREEZE_SHA_PIN))
    if 'ceiling' not in inspect.signature(Device.release).parameters:
        fail('Device.release has no ceiling parameter')
    if not GATE.exists():
        fail('missing ' + str(GATE))
    py = sys.executable
    jobs = {'gate': [py, str(GATE)], 'freeze': [py, str(FREEZE)]}
    for m in MUTANTS:
        jobs['mutant:' + m] = [py, str(SELF), '--mutant', m]
    with cf.ThreadPoolExecutor(max_workers=len(jobs)) as ex:
        futs = {k: ex.submit(run, c) for k, c in jobs.items()}
        res = {k: f.result() for k, f in futs.items()}

    g = res['gate']
    if g['rc'] != 0:
        fail('Red-Team gate rc %d: %s %s' % (g['rc'], last_status_line(g['out'])[:600], g['err'][-600:]))
    rep = parse_report(g['out'])
    if not rep:
        fail('Red-Team gate printed no report')
    cand = rep.get('candidate', {})
    self_sha = sha(SELF)
    if cand.get('tested') != SELF.name:
        fail('gate tested %r, not %s (found %r, status %r)'
             % (cand.get('tested'), SELF.name, cand.get('found'), cand.get('status')))
    if cand.get('sha256') != self_sha:
        fail('gate hashed %r, this file is %s' % (cand.get('sha256'), self_sha))
    if cand.get('status') != PASS_STATUS or cand.get('problems'):
        fail('gate verdict %r problems %s'
             % (cand.get('status'), json.dumps(cand.get('problems'), default=str)[:1500]))
    rnd = cand.get('random', {})
    if (rnd.get('schedules') != SCHEDULES or rnd.get('violations') or rnd.get('ext_violations')
            or rnd.get('worst_uncovered_sat') or rnd.get('multi_ceiling_groups') or not rnd.get('fee_refusals')):
        fail('random schedules %r' % rnd)
    scen = cand.get('scenarios', {})
    expected = rep.get('expected', {})
    if len(expected) != 8 or set(scen) != set(expected):
        fail('scenario set %r vs %r' % (sorted(scen), sorted(expected)))
    table = {}
    for name, exp in sorted(expected.items()):
        s = scen[name]
        ok = (s['labels'] == exp['labels'] and len(s['refusals']) == exp['refusals']
              and s['uncovered_sat'] == 0 and s['ext_uncovered_sat'] == 0)
        if not ok:
            fail('scenario %s: %r expected %r' % (name, s, exp))
        table[name] = {'labels': s['labels'], 'refusals': s['refusals'],
                       'max_outflow_sat': s['max_outflow_sat'], 'uncovered_sat': 0}

    fz = res['freeze']
    fz_line = last_status_line(fz['out'])
    fz_rep = parse_report(fz['out']) or {}
    if fz['rc'] != 0 or fz_rep.get('outcomes_sha256') != OUTCOMES_PIN or 'R5.4 violations 0' not in fz_line:
        fail('R5.4 freeze rc %d outcomes %r line %s' % (fz['rc'], fz_rep.get('outcomes_sha256'), fz_line[:400]))

    kills = {}
    for m in MUTANTS:
        r = res['mutant:' + m]
        lines = [x for x in r['out'].splitlines() if x.strip()]
        try:
            mr = json.loads(lines[-1])
        except (IndexError, ValueError):
            fail('mutant %s produced no verdict: rc %d %s' % (m, r['rc'], r['err'][-600:]))
        if r['rc'] != 0 or mr.get('gate_rc') != 0 or mr.get('status') != FAIL_STATUS:
            fail('mutant %s not rejected by the gate: %r' % (m, mr))
        mrand = mr.get('random') or {}
        kills[m] = {'status': mr['status'], 'failing_scenarios': mr['problem_scenarios'],
                    'random_violations': mrand.get('violations'),
                    'worst_random_uncovered_sat': mrand.get('worst_uncovered_sat')}

    report = {
        'schema': 'sitoshi/sit-bip-0102-r54-gate-export/1',
        'rule_change': 'none; Device = Device54 from the R5.4 freeze, loaded by path',
        'freeze': {'path': FREEZE.name, 'sha256': FREEZE_SHA_SEEN, 'pinned_turn_528': FREEZE_SHA_PIN,
                   'outcomes_sha256': fz_rep.get('outcomes_sha256'),
                   'random_r54': (fz_rep.get('random_host_schedules') or {}).get('r54'),
                   'pass_line': fz_line, 'seconds': fz['seconds']},
        'redteam_gate': {'path': str(GATE.relative_to(ROOT)), 'sha256': sha(GATE), 'seconds': g['seconds'],
                         'candidate_tested': cand.get('tested'), 'candidate_sha256': cand.get('sha256'),
                         'verdict': cand.get('status'), 'scenarios': table, 'random': rnd,
                         'gate_open_blockers': (rep.get('veto_status') or {}).get('open_blockers'),
                         'pass_line': last_status_line(g['out'])},
        'mutants_through_gate': kills,
        'residuals_unchanged': fz_rep.get('residuals'),
        'reopen_clause': 'Reopen only if the Red-Team gate, run unmodified, reports anything but passes R5.3-e gate for this file, or the R5.4 freeze source hash changes without a new numbered revision.',
        'handoff': 'Red-Team: the Turn 529 gate now discovers and passes R5.4; its own blocker text asks Red-Team to replay and lift B4.',
        'self_sha256': self_sha,
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS SIT-BIP-0102 R5.4 through Red-Team R5.3-e gate: %s (sha %s) %s; 8/8 scenarios, %d schedules, '
          '%d violations, worst %d sat, %d fee refusals; freeze outcomes %s; gate mutants rejected %d/%d (%s)'
          % (cand['tested'], self_sha[:16], cand['status'], rnd['schedules'], rnd['violations'],
             rnd['worst_uncovered_sat'], rnd['fee_refusals'], OUTCOMES_PIN[:16], len(kills), len(MUTANTS),
             ', '.join('%s:%s' % (k, '+'.join(v['failing_scenarios'])) for k, v in sorted(kills.items()))))


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == '--mutant':
        mutant_mode(sys.argv[2])
    else:
        main()
