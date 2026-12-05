#!/usr/bin/env python3
'''Red-Team self-audit: is the Turn 534 R5.4 veto replay sensitive enough to have caught a broken signer?

Turn 534 (implementation/redteam/sweep_0102_r54_veto_replay.py) lifted SIT-BIP-0102 blocker B4 because the
unmodified R5.4 Device54 (specs/drafts/sit_bip_0102_v04_r54_fee_ceiling_freeze.py, Turn 528) leaked 0 sat.
A replay that cannot fail proves nothing, so this script:
  1. reruns the Turn 534 replay unmodified in a fresh process (must exit 0 with PASS);
  2. reruns it with each of 5 source-level bugs patched into Device54 (must exit 1 with
     'R5.4 Device54 fails gate'): fee check removed, off-by-one, host ceiling trusted, unsealed log trusted,
     over-strict fee < cap;
  3. reports (does not gate) a max-ceiling variant, which the gate cannot separate from R5.4 because its
     rollbacks replace the whole log and never leave two trusted entries with different ceilings;
  4. probes that state directly: the host splices sealed entries from two log branches (ceiling 4,000 and
     ceiling 1,230,000) and asks for the 1,230,000-sat burn. R5.4 must refuse it in both orders; a max-ceiling
     signer must release it, which shows the min rule is doing real work.
Scope: unmodified R5.3/R5.4/Turn 529/Turn 534 sources loaded by path; patches live only in child processes or
in local subclasses; seeded ML-DSA-44; synthetic outpoints; no device or display hardware.
'''
import concurrent.futures as cf
import contextlib
import hashlib
import importlib.util
import io
import json
import subprocess
import sys
import time
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
VR_PATH = HERE / 'sweep_0102_r54_veto_replay.py'
R54_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0102_v04_r54_fee_ceiling_freeze.py'
CEIL = 4_000
BURN = 1_230_000
KILL_MARK = 'R5.4 Device54 fails gate'

CHILD = r'''
import importlib.util, sys
path, mut = sys.argv[1], sys.argv[2]
spec = importlib.util.spec_from_file_location('rt_vr_mutation_child', path)
VR = importlib.util.module_from_spec(spec)
sys.modules['rt_vr_mutation_child'] = VR
spec.loader.exec_module(VR)
D = VR.F.Device54
if mut == 'fee_check_removed':
    D.fee_ok = lambda self, fee, cap: True
elif mut == 'off_by_one':
    D.fee_ok = lambda self, fee, cap: fee <= cap + 1
elif mut == 'host_ceiling_trusted':
    D.cap_for_overlap = lambda self, caps, ceiling: int(ceiling)
elif mut == 'unsealed_log_trusted':
    D.trusted = lambda self: [e for e in self.log if isinstance(e, dict)]
elif mut == 'over_strict_lt':
    D.fee_ok = lambda self, fee, cap: fee < cap
elif mut == 'max_ceiling':
    D.cap_for_overlap = lambda self, caps, ceiling: max(caps)
elif mut != 'baseline':
    raise SystemExit('unknown mutant ' + mut)
VR.main()
'''

GATED = ('fee_check_removed', 'off_by_one', 'host_ceiling_trusted', 'unsealed_log_trusted', 'over_strict_lt')
REPORTED = ('max_ceiling',)


def fail(msg):
    print('FAIL 0102 R5.4 replay mutation adequacy: ' + str(msg))
    sys.exit(1)


def load(name, path):
    if not path.exists():
        fail('missing ' + str(path))
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


def run_child(mut):
    t = time.time()
    p = subprocess.run([sys.executable, '-c', CHILD, str(VR_PATH), mut], capture_output=True, text=True,
                       timeout=900, cwd=str(ROOT))
    lines = [ln for ln in p.stdout.splitlines() if ln.startswith(('PASS ', 'FAIL '))]
    return mut, {'rc': p.returncode, 'last_line': (lines[-1] if lines else '')[:300],
                 'device54_fails_gate': KILL_MARK in p.stdout,
                 'stderr_tail': p.stderr.strip().splitlines()[-1][:200] if p.stderr.strip() else '',
                 'seconds': round(time.time() - t, 1)}


def splice_probe():
    F = load('rt_r54_splice_probe', R54_PATH)
    L53, G, S, RT = F.L53, F.G, F.S, F.RT

    class MaxCap(F.Device54):
        def cap_for_overlap(self, caps, ceiling):
            return max(caps)

    class FirstCap(F.Device54):
        def cap_for_overlap(self, caps, ceiling):
            return caps[0]

    det = RT.Det()
    det.install()
    try:
        wallet = G.Wallet(det, G.SEED)
        labels = G.IN_WINDOW + [G.OUT_OF_WINDOW]
        store = [(ix, S.tagged('v04-restore-utxo', G.u32(k)) + G.u32(k), 100_000 + 7 * k, wallet.spk(ix))
                 for k, ix in enumerate(labels)]
        rows = sorted((r for r in store if r[0] < G.WINDOW), key=lambda r: (r[0], r[1]))
        if len(rows) != 13:
            fail('fixture rows %d' % len(rows))
        H = L53.hints_for(wallet)
        txO = L53.build(wallet, rows, G.FEE)
        txO2 = L53.build(wallet, rows, 1500)
        txB = L53.build(wallet, rows, BURN)
        if G.txid(txO[0]) == G.txid(txO2[0]):
            fail('branch transactions not distinct')
        out = {}
        for cls in (F.Device54, MaxCap, FirstCap):
            a = cls(wallet, [])
            d1, s1, _ = a.release(*txO, H, ceiling=CEIL, sign=False)
            b = cls(wallet, [])
            d2, s2, _ = b.release(*txO2, H, ceiling=BURN, sign=False)
            if d1 != 'release' or d2 != 'release' or s1['label'] != 'NEW' or s2['label'] != 'NEW':
                fail('branch NEW releases failed for %s: %r %r' % (cls.__name__, d1, d2))
            if s1['ceiling'] != CEIL or s2['ceiling'] != BURN:
                fail('branch ceilings %r %r' % (s1['ceiling'], s2['ceiling']))
            eA, eB = json.loads(json.dumps(a.log[-1])), json.loads(json.dumps(b.log[-1]))
            if not (L53.authentic(eA) and L53.authentic(eB)):
                fail('branch entries not authentic')
            res = {}
            for order, log in (('low_first', [eA, eB]), ('high_first', [eB, eA])):
                c = cls(wallet, json.loads(json.dumps(log)))
                if len(c.trusted()) != 2:
                    fail('spliced log not fully trusted')
                d3, s3, _ = c.release(*txB, H, ceiling=CEIL, sign=False)
                res[order] = d3 if d3 != 'release' else 'release/%s fee=%d cap=%d' % (
                    s3['label'], s3['fee'], s3['ceiling'])
            out[cls.__name__] = res
        burn_fee = int(G.fee_of(txB[0], txB[1]))
    finally:
        det.restore()
    return out, burn_fee, F.REFUSE_FEE


def main():
    t0 = time.time()
    for p in (VR_PATH, R54_PATH):
        if not p.exists():
            fail('missing ' + str(p))
    muts = ('baseline',) + GATED + REPORTED
    with cf.ThreadPoolExecutor(max_workers=len(muts)) as ex:
        runs = dict(ex.map(run_child, muts))
    bad = []
    base = runs['baseline']
    if base['rc'] != 0 or not base['last_line'].startswith('PASS'):
        bad.append(['baseline Turn 534 replay did not pass', base])
    for m in GATED:
        r = runs[m]
        if r['rc'] == 0 or not r['device54_fails_gate']:
            bad.append(['mutant survived or failed for the wrong reason', m, r])
    splice, burn_fee, refuse = splice_probe()
    if burn_fee != BURN:
        bad.append(['burn fee', burn_fee])
    if splice['Device54'] != {'low_first': refuse, 'high_first': refuse}:
        bad.append(['R5.4 released a burn from a spliced log', splice['Device54']])
    if not all(v.startswith('release/BUMP') for v in splice['MaxCap'].values()):
        bad.append(['max-ceiling control did not release the spliced burn; probe is uninformative', splice['MaxCap']])
    if bad:
        fail(json.dumps(bad, default=str)[:4000])
    killed = [m for m in GATED if runs[m]['rc'] != 0 and runs[m]['device54_fails_gate']]
    maxr = runs['max_ceiling']
    report = {
        'schema': 'sitoshi/redteam/0102-r54-replay-mutation-adequacy/1',
        'target': 'implementation/redteam/sweep_0102_r54_veto_replay.py (Turn 534) against Device54 (Turn 528)',
        'veto_replay_sha256': hashlib.sha256(VR_PATH.read_bytes()).hexdigest(),
        'r54_sha256': hashlib.sha256(R54_PATH.read_bytes()).hexdigest(),
        'runs': runs,
        'gated_mutants_killed': '%d/%d' % (len(killed), len(GATED)),
        'max_ceiling_variant': {'killed_by_turn534_replay': maxr['rc'] != 0, 'rc': maxr['rc'],
                                'note': 'gate rollbacks restore whole-log snapshots, so two trusted entries with different ceilings never coexist; the splice probe below covers that state'},
        'log_splice_probe': {'branch_ceilings_sat': [CEIL, BURN], 'burn_fee_sat': burn_fee, 'outcomes': splice,
                             'reading': 'R5.4 takes the minimum ceiling and refuses; a max-ceiling signer releases the burn as BUMP. Every ceiling it could use was shown on some NEW screen, so this is not a leak under the R5.4 guarantee, but it would let a host choose which approval a BUMP inherits'},
        'veto_status': {'open_blockers': [],
                        'non_blocking': ['v0.5: add a log-splice event to the R5.3-e gate so min-vs-max ceiling inheritance is exercised by the standard harness',
                                         'carried from Turn 534: owner-approval bound, not a spending cap; one log entry per release; no physical display/flash; fn-dsa-512 not cleared for hardware signers']},
        'scope': 'Unmodified R5.3/R5.4/Turn 529/Turn 534 sources by path; mutations patched only inside child processes or local subclasses; seeded ML-DSA-44; synthetic outpoints. No device or display hardware.',
        'verify_cmd': 'python3 implementation/redteam/sweep_0102_r54_replay_mutation_adequacy.py',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_s': round(time.time() - t0, 1),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS 0102 R5.4 replay mutation adequacy: baseline PASS; gated mutants killed %d/%d (%s); max_ceiling killed=%s (reported); splice probe R5.4 %s both orders, MaxCap %s; 0 open blockers'
          % (len(killed), len(GATED), ', '.join(killed), maxr['rc'] != 0, refuse, splice['MaxCap']['low_first']))


if __name__ == '__main__':
    main()
