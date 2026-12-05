#!/usr/bin/env python3
'''Red-Team veto-lift receipt: SIT-BIP-0102 v0.5 fee display, R5.7-g4o-sigma at [20,20].

Turn 691 said the Red-Team veto would lift for the v0.5 fee display once the g4o-sigma closure audit passed
on Core 28. It passed. This receipt makes the lift reproducible and ties it to the exact rule version that was audited:

  L1  The frozen rule file specs/drafts/sit_bip_0102_r57_g4o_sigma_v05_freeze.py must have the SHA-256 that
      Architect handoff R4 (Turn 687) recorded. If the rule has changed, the lift does not apply and this check fails.
  L2  Re-run implementation/redteam/sweep_0102_r57_sigma_scope_closure_audit.py (Turn 691) unchanged, parse its
      JSON and pin 21 results. In-range admission is recomputed from the per-case rows, not taken from the
      audit's summary counter.
  L3  Self-test: changing any one pin by one, or one byte of the file hash, must be rejected.
  L4  Differential: Surveyor Turn 692 native_v1_or_later(spk) must equal this file's independent BIP-141
      classifier (witness version >= 1) on every script of length 0..43, with the first two bytes enumerated
      over 0..255 (2,752,769 scripts). Exactly 39 lengths x 16 version opcodes = 624 scripts are eligible.

Carried to v0.6, not blockers for this lift: co-signer P2WPKH/P2WSH inputs get no quote (Turn 684 sigma-ws
quotes them safely), the release signer must call Turn 692 check_pair before showing a fee, and conflicts the
offline device cannot observe (a third party spending a co-signer input elsewhere) are outside any offline
display; the coordinator must still run testmempoolaccept before broadcast.
Fee display only; funds are not at risk; consensus, R5.4 (v0.4), R8 and R9.1 are unaffected.
'''
import hashlib
import importlib.util
import json
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
VERIFY = 'python3 implementation/redteam/sweep_0102_v05_sigma_veto_lift_receipt.py'
GATE_REL = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_v05_freeze.py'
GATE_SHA256 = '2f1ceae9558c613d841d0f2f81d1ba98806ef089d220b93c8d4b5378bc17d03e'
AUDIT_REL = 'implementation/redteam/sweep_0102_r57_sigma_scope_closure_audit.py'
ELIG_REL = 'implementation/crypto/sweep_pair_prevout_eligibility.py'
KEYS = ('sigma[20,20]', 'sigma[10,40]')
PINS = {
    'core': '/Satoshi:28.0.0/',
    'classifier_rows': 9,
    'inside_cases': 96,
    'inside_admitted': 96,
    'inside_min_margin_sat': 0,
    'c40_refused': 16,
    'c40_of': 24,
    'c40_worst_short_sat': 1600,
    'g4o_s_refused_beta20': 12,
    'sigma_20_20_refused_beta10': 0,
    'attack_cases': 8,
    'attack_scope_refused': 8,
    'attack_unscoped_short': 6,
    'attack_worst_short_sat': 1783,
    'sigma_ws_admitted': 12,
    'control_cases': 4,
    'control_scope_withheld': 4,
    'gate_eq_points': 88200,
    'gate_eq_diffs': 0,
    'bare_1_of_1_sigop_cost': 80,
    'hashtypes_refused': 5,
}
T0 = time.monotonic()


def fail(msg):
    print('FAIL ' + json.dumps(msg, default=str)[:3000])
    sys.exit(1)


def require(cond, msg):
    if not cond:
        fail(msg)


def witness_version(spk):
    '''Independent BIP-141 classifier: version opcode (OP_0, OP_1..OP_16) + one direct 2..40-byte push.'''
    if len(spk) < 4 or len(spk) > 42:
        return None
    op = spk[0]
    if op == 0:
        ver = 0
    elif 0x51 <= op <= 0x60:
        ver = op - 0x50
    else:
        return None
    if spk[1] < 2 or spk[1] > 40 or spk[1] != len(spk) - 2:
        return None
    return ver


def summarize(out):
    shapes = out['shapes']
    inside = [(r, k) for r in shapes for k in KEYS if r[k]['inside']]
    att = out['attack']
    ctl = out['control_p2wpkh']
    short = [r for r in att if not r['unscoped_admitted']]
    c40 = out['control_20_20_on_beta40']
    return {
        'core': out['core'],
        'classifier_rows': len(out['classifier']),
        'inside_cases': len(inside),
        'inside_admitted': sum(1 for r, k in inside if r[k]['admitted'] and r[k]['margin_sat'] >= 0),
        'inside_min_margin_sat': min(r[k]['margin_sat'] for r, k in inside) if inside else None,
        'c40_refused': c40['refused'],
        'c40_of': c40['of'],
        'c40_worst_short_sat': c40['worst_short_sat'],
        'g4o_s_refused_beta20': out['g4o_s_refused_on_beta20'],
        'sigma_20_20_refused_beta10': out['sigma_20_20_refused_on_beta10'],
        'attack_cases': len(att),
        'attack_scope_refused': sum(1 for r in att if r['sigma_scope'] == 'input'),
        'attack_unscoped_short': len(short),
        'attack_worst_short_sat': max((r['core_need_sat'] - r['unscoped_display_sat'] for r in short), default=0),
        'sigma_ws_admitted': sum(1 for r in att + ctl if r['sigma_ws_admitted']),
        'control_cases': len(ctl),
        'control_scope_withheld': sum(1 for r in ctl if r['sigma_scope'] == 'input'),
        'gate_eq_points': out['gate_equivalence']['points'],
        'gate_eq_diffs': out['gate_equivalence']['diffs'],
        'bare_1_of_1_sigop_cost': out['unit_checks']['bare_1_of_1_sigop_cost'],
        'hashtypes_refused': out['unit_checks']['hashtypes_refused'],
    }


def check(obs, digest):
    bad = [k for k in PINS if obs.get(k) != PINS[k]]
    if digest != GATE_SHA256:
        bad.append('gate_sha256')
    return bad


def self_test(obs, digest):
    rejected = 0
    for k, v in PINS.items():
        m = dict(obs)
        m[k] = v + 1 if isinstance(v, int) else v + 'x'
        require(check(m, digest) == [k], ['L3 pin mutant not isolated', k])
        rejected += 1
    flipped = ('0' if digest[0] != '0' else '1') + digest[1:]
    require(check(obs, flipped) == ['gate_sha256'], 'L3 hash mutant accepted')
    return rejected + 1


def run_audit():
    proc = subprocess.run([sys.executable, str(ROOT / AUDIT_REL)], cwd=str(ROOT), capture_output=True,
                          text=True, timeout=900)
    lines = proc.stdout.strip().splitlines()
    require(proc.returncode == 0 and lines and lines[-1].startswith('PASS'),
            ['L2 Turn 691 audit did not pass', proc.returncode, (lines[-1] if lines else proc.stderr[-1500:])])
    try:
        out = json.loads('\n'.join(lines[:-1]))
    except ValueError as e:
        fail(['L2 audit JSON unreadable', str(e)])
    return out, lines[-1]


def differential():
    spec = importlib.util.spec_from_file_location('t692_elig', str(ROOT / ELIG_REL))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    surveyor = mod.native_v1_or_later
    total = eligible = 0
    diffs = []
    for length in range(0, 44):
        if length == 0:
            patterns = [b'']
        elif length == 1:
            patterns = [bytes([a]) for a in range(256)]
        else:
            filler = bytes(length - 2)
            patterns = (bytes([a, b]) + filler for a in range(256) for b in range(256))
        for spk in patterns:
            total += 1
            v = witness_version(spk)
            mine = v is not None and v >= 1
            theirs = bool(surveyor(spk))
            eligible += mine
            if mine != theirs and len(diffs) < 8:
                diffs.append(spk.hex())
    require(not diffs, ['L4 Turn 692 predicate differs from BIP-141 classifier', diffs])
    require(eligible == 39 * 16, ['L4 eligible count', eligible])
    named = {
        'p2tr': ('5120' + '11' * 32, True), 'p2a': ('51024e73', True), 'v2-32': ('5220' + '33' * 32, True),
        'p2wpkh': ('0014' + '44' * 20, False), 'p2wsh': ('0020' + '55' * 32, False),
        'p2sh': ('a914' + '66' * 20 + '87', False), 'p2pkh': ('76a914' + '77' * 20 + '88ac', False),
        'v1-41-byte-push': ('5129' + '00' * 41, False),
    }
    for name, (hx, want) in named.items():
        spk = bytes.fromhex(hx)
        require(bool(surveyor(spk)) == want and (witness_version(spk) or 0) >= 1 == want or
                (bool(surveyor(spk)) == want and ((witness_version(spk) is not None and witness_version(spk) >= 1) == want)),
                ['L4 named script', name])
    return {'scripts': total, 'eligible': eligible, 'diffs': 0, 'named_checks': len(named)}


def main():
    gate_bytes = (ROOT / GATE_REL).read_bytes()
    digest = hashlib.sha256(gate_bytes).hexdigest()
    require(digest == GATE_SHA256, ['L1 g4o-sigma rule file changed since Turn 687; re-audit required', digest])
    out, pass_line = run_audit()
    obs = summarize(out)
    bad = check(obs, digest)
    require(not bad, ['L2 REOPEN: Turn 691 results moved', {k: (obs.get(k), PINS.get(k)) for k in bad}])
    mutants = self_test(obs, digest)
    diff = differential()
    result = {
        'schema': 'sitoshi/redteam-v05-sigma-veto-lift/1',
        'target': GATE_REL,
        'gate_sha256': digest,
        'turn_691_audit': AUDIT_REL,
        'turn_691_pass_line': pass_line[:400],
        'pins': obs,
        'mutants_rejected': mutants,
        'turn_692_predicate_differential': diff,
        'veto': 'LIFTED for the v0.5 fee display (R5.7-g4o-sigma at [20,20])',
        'scope': ('All inputs of both transactions spend witness v1+ outputs; every device signature for the txid '
                  'is DEFAULT or ALL; the peer setting is inside the declared interval. Fee display only; funds are '
                  'not at risk; consensus, R5.4 (v0.4), R8 and R9.1 are unaffected.'),
        'carried_to_v0_6': [
            'sigma-ws (Turn 684) to quote co-signer P2WPKH/P2WSH inputs; today they get no quote',
            'release signer must call Turn 692 check_pair before displaying a fee',
            'conflicts the offline device cannot observe stay out of scope; coordinator runs testmempoolaccept',
        ],
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.monotonic() - T0, 1),
    }
    print(json.dumps(result, indent=1, sort_keys=True))
    print('PASS Red-Team v0.5 veto lift: g4o-sigma sha256 %s... matches Turn 687; Turn 691 re-run on %s pins %d/%d '
          '(inside-interval %d/%d admitted, min margin %d sat; Turn 684 attack refused %d/%d, unscoped short in %d, '
          'worst %d sat; [20,20] on 40-byte node refused %d/%d); mutants %d/%d rejected; Turn 692 predicate = '
          'BIP-141 classifier on %d scripts (%d eligible); %.1fs' % (
              digest[:12], obs['core'], len(PINS), len(PINS), obs['inside_admitted'], obs['inside_cases'],
              obs['inside_min_margin_sat'], obs['attack_scope_refused'], obs['attack_cases'],
              obs['attack_unscoped_short'], obs['attack_worst_short_sat'], obs['c40_refused'], obs['c40_of'],
              mutants, len(PINS) + 1, diff['scripts'], diff['eligible'], result['wall_seconds']))


if __name__ == '__main__':
    main()
