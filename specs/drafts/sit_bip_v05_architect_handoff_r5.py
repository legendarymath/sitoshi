#!/usr/bin/env python3
'''v0.5 Architect handoff R5: Red-Team closure pins and signer call order.

1. Re-runs Red-Team Turn 691 (g4o-sigma closure on three Core 28 peer
   settings) unchanged and pins its results. Turn 691 states that the veto on
   the v0.5 fee display lifts when that file passes.
2. Binds Surveyor Turn 692's authenticated prevout check (check_pair) into the
   release display path ahead of the sigma arithmetic, and proves by
   instrumentation that no fee is computed for any withheld case and that the
   hash-type rule refuses before any funding body is consulted.
3. Checks Surveyor's witness-v1 predicate against a BIP141-style classifier
   (Core IsWitnessProgram shape) over every 2-byte prefix and length 0..45.
Display rule only. No consensus change.
'''
import hashlib
import importlib.util
import json
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SELF = 'specs/drafts/sit_bip_v05_architect_handoff_r5.py'
AUDIT = 'implementation/redteam/sweep_0102_r57_sigma_scope_closure_audit.py'
ELIG = 'implementation/crypto/sweep_pair_prevout_eligibility.py'
V05_SET = [
    AUDIT,
    ELIG,
    'specs/drafts/sit_bip_0102_r57_g4o_sigma_v05_freeze.py',
    'specs/drafts/sit_bip_0102_r57_g4o_sigma_w_v06_candidate.py',
    'specs/drafts/sit_bip_v05_architect_handoff_r4.py',
]
PASS_PREFIX = 'PASS Red-Team g4o-sigma closure'
PATTERNS = {
    'classifier': 'classifier ([0-9]+)/([0-9]+) match Core',
    'inside_interval': 'inside-interval displays admitted ([0-9]+)/([0-9]+) [(]min margin ([0-9]+) sat[)]',
    'default_on_40': 'refused on the 40-byte node in ([0-9]+)/([0-9]+) [(]worst short ([0-9]+) sat[)]',
    'g4os_on_20': 'g4o-s refused on the 20-byte node in ([0-9]+)/([0-9]+)',
    'attack_scope': 'scope refused ([0-9]+)/([0-9]+) [(]unscoped arithmetic short in ([0-9]+), worst ([0-9]+) sat[)]',
    'attack_ws': 'sigma-ws admitted ([0-9]+)/([0-9]+); P2WPKH',
    'p2wpkh_controls': 'P2WPKH controls: sigma withheld ([0-9]+)/([0-9]+), sigma-ws admitted ([0-9]+)/([0-9]+)',
    'equivalence': 'gate equivalence ([0-9]+) points ([0-9]+) diffs',
}
PINS = {
    'classifier': [9, 9],
    'inside_interval': [96, 96, 0],
    'default_on_40': [16, 24, 1600],
    'g4os_on_20': [12, 24],
    'attack_scope': [8, 8, 6, 1783],
    'attack_ws': [8, 8],
    'p2wpkh_controls': [4, 4, 4, 4],
    'equivalence': [88200, 0],
}
ELIG_PINS = {
    'duplicate': 1, 'index': 6, 'legacy': 6, 'long_program': 6,
    'missing_parent': 6, 'p2sh': 6, 'p2wpkh': 6, 'p2wsh': 6,
    'pushdata1': 6, 'scriptSig': 6, 'serialization': 3,
    'short_program': 6, 'substituted_parent': 1, 'trailing_opcode': 6,
    'unrelated': 1,
}
SIGHASH_OK = (0x00, 0x01)
REFUSED_HASHTYPES = (0x02, 0x03, 0x81, 0x82, 0x83)
HT_MSG = 'device signature hash type not DEFAULT or ALL'
TAPROOT = bytes.fromhex('5120' + '79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')


def fail(msg):
    print('FAIL v0.5 Architect handoff R5: ' + msg)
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


def run_audit():
    t0 = time.time()
    r = subprocess.run([sys.executable, AUDIT], cwd=ROOT, capture_output=True,
                       text=True, timeout=900)
    if r.returncode != 0:
        fail('Red-Team audit exit %d: %s' % (r.returncode, (r.stdout + r.stderr)[-600:]))
    lines = [l for l in r.stdout.splitlines() if l.startswith(PASS_PREFIX)]
    if len(lines) != 1:
        fail('expected one Red-Team PASS line, saw %d' % len(lines))
    return lines[0], round(time.time() - t0, 1)


def load_elig():
    spec = importlib.util.spec_from_file_location('sit_pair_eligibility', ROOT / ELIG)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    for name in ('Withhold', 'check_pair', 'conformance', 'fixture', 'txid', 'native_v1_or_later'):
        if not hasattr(mod, name):
            fail('Surveyor module lacks ' + name)
    return mod


# ---- sigma arithmetic (Turn 683), as in handoff R4 ----
def vsize(w, s, beta):
    return -(-max(w, beta * s) // 4)


def quote(f0, vo, vn):
    r = f0 * 1000 // vo
    return max(f0 + vn, -(-(r + 1) * vn // 1000))


def make_display(mod):
    '''Release display path: hash types, then authenticated prevouts, then fee.'''
    stats = {'sigma_calls': 0}

    def display(prior, replacement, funding, hashtypes, f0, we, wq, sp, sr, bl, bh):
        if not hashtypes or any(h not in SIGHASH_OK for h in hashtypes):
            raise mod.Withhold(HT_MSG)
        counts = mod.check_pair(prior, replacement, funding)
        stats['sigma_calls'] += 1
        return list(counts), quote(f0, vsize(we, sp, bl), vsize(wq, sr, bh))
    return display, stats


def valid_pair(mod):
    parent = mod.fixture([(b'p' * 32, 0, b'')], [TAPROOT] * 3)
    key = mod.txid(parent)
    rows = [(key, i, b'') for i in range(3)]
    prior = mod.fixture(rows, [TAPROOT], locktime=0)
    repl = mod.fixture(rows[::-1], [TAPROOT], locktime=1)
    return prior, repl, {key: parent}


def signer_order(mod):
    display, stats = make_display(mod)
    args = (1000, 400, 411, 0, 0, 20, 20)

    def adapter(prior, replacement, funding):
        return tuple(display(prior, replacement, funding, (0x00,), *args)[0])
    by_case = mod.conformance(adapter)
    out = {'withheld_by_case': dict(sorted(by_case.items())),
           'sigma_calls_after_conformance': stats['sigma_calls']}
    prior, repl, store = valid_pair(mod)
    counts, fee = display(prior, repl, store, (0x00, 0x01), *args)
    out['valid_counts'] = counts
    out['valid_fee'] = fee
    refused = 0
    for h in REFUSED_HASHTYPES:
        try:
            display(prior, repl, store, (0x01, h), *args)
        except mod.Withhold as exc:
            refused += str(exc) == HT_MSG
    out['hashtypes_refused'] = refused
    try:
        display(prior, repl, store, (), *args)
        out['empty_refused'] = False
    except mod.Withhold as exc:
        out['empty_refused'] = str(exc) == HT_MSG
    before = 0
    for hts in [(0x01, h) for h in REFUSED_HASHTYPES] + [()]:
        try:
            display(prior, repl, {}, hts, *args)
        except mod.Withhold as exc:
            before += str(exc) == HT_MSG
    out['hashtype_before_prevout'] = before
    out['sigma_calls_before_identity'] = stats['sigma_calls']
    ident = ident_ok = 0
    for we in (400, 865, 2065, 3940):
        for d in (0, 11, 44):
            for f0 in (1000, 24625, 321600):
                for bl, bh in ((10, 10), (20, 20), (10, 40), (20, 40)):
                    _, q = display(prior, repl, store, (0x01,), f0, we, we + d, 0, 0, bl, bh)
                    ident += 1
                    if q == quote(f0, -(-we // 4), -(-(we + d) // 4)):
                        ident_ok += 1
    out['identity_checks'] = ident
    out['identity_ok'] = ident_ok
    return out


def bip141_v1plus(spk):
    n = len(spk)
    if n < 4 or n > 42:
        return False
    op = spk[0]
    if op == 0x00:
        version = 0
    elif 0x51 <= op <= 0x60:
        version = op - 0x50
    else:
        return False
    return spk[1] + 2 == n and version >= 1


def classifier_diff(mod):
    native = mod.native_v1_or_later
    checks = diffs = accepted = 0
    for s in [b''] + [bytes([b]) for b in range(256)]:
        checks += 1
        diffs += bool(native(s)) != bip141_v1plus(s)
    zeros = [bytes(n) for n in range(44)]
    for b0 in range(256):
        for b1 in range(256):
            head = bytes((b0, b1))
            for n in range(2, 46):
                s = head + zeros[n - 2]
                ours = bip141_v1plus(s)
                checks += 1
                diffs += bool(native(s)) != ours
                accepted += ours
    named = {
        'p2a': ('51024e73', True),
        'p2tr': ('5120' + '00' * 32, True),
        'v2_32': ('5220' + '00' * 32, True),
        'v16_40': ('6028' + '00' * 40, True),
        'p2wpkh': ('0014' + '00' * 20, False),
        'p2wsh': ('0020' + '00' * 32, False),
        'p2sh': ('a914' + '00' * 20 + '87', False),
        'p2pkh': ('76a914' + '00' * 20 + '88ac', False),
        'op_return': ('6a0400000000', False),
    }
    named_ok = 0
    for hexs, want in named.values():
        s = bytes.fromhex(hexs)
        if bool(native(s)) == want and bip141_v1plus(s) == want:
            named_ok += 1
    return {'checks': checks, 'diffs': diffs, 'eligible': accepted,
            'named_ok': named_ok, 'named': len(named)}


def main():
    t0 = time.time()
    hashes = {rel: sha(rel) for rel in V05_SET}
    hashes['self'] = sha(SELF)
    line, audit_seconds = run_audit()
    vals = parse(line)
    problems = pin_problems(vals)
    if problems:
        fail('Red-Team pins differ: %s; parsed %s' % (problems, vals))
    rejected = 0
    for k in PINS:
        mutant = dict(vals)
        mutant[k] = [vals[k][0] + 1] + vals[k][1:]
        if pin_problems(mutant):
            rejected += 1
    if rejected != len(PINS):
        fail('pin self-test rejected %d/%d' % (rejected, len(PINS)))
    mod = load_elig()
    order = signer_order(mod)
    by_case = order['withheld_by_case']
    if by_case != ELIG_PINS:
        fail('Surveyor withheld counts differ: %s' % json.dumps(by_case))
    elig_rejected = 0
    for k in ELIG_PINS:
        mutant = dict(by_case)
        mutant[k] += 1
        if mutant != ELIG_PINS:
            elig_rejected += 1
    withheld = sum(by_case.values())
    nref = len(REFUSED_HASHTYPES)
    checks = [
        ('withheld_total', withheld == 72),
        ('no_fee_on_withheld', order['sigma_calls_after_conformance'] == 1),
        ('valid_counts', order['valid_counts'] == [3, 3]),
        ('valid_fee', order['valid_fee'] == quote(1000, 100, 103)),
        ('hashtypes_refused', order['hashtypes_refused'] == nref),
        ('empty_refused', order['empty_refused'] is True),
        ('hashtype_before_prevout', order['hashtype_before_prevout'] == nref + 1),
        ('no_fee_on_refused', order['sigma_calls_before_identity'] == 2),
        ('g4os_identity', order['identity_checks'] > 0 and order['identity_ok'] == order['identity_checks']),
        ('elig_pin_mutants', elig_rejected == len(ELIG_PINS)),
    ]
    tc = time.time()
    cls = classifier_diff(mod)
    cls_seconds = round(time.time() - tc, 1)
    checks += [
        ('classifier_diffs', cls['diffs'] == 0),
        ('classifier_eligible', cls['eligible'] == 16 * 39),
        ('classifier_named', cls['named_ok'] == cls['named']),
    ]
    bad = [n for n, ok in checks if not ok]
    if bad:
        fail('checks failed: %s; order %s; classifier %s' % (bad, json.dumps(order), json.dumps(cls)))
    record = {
        'schema': 'sitoshi/v05-architect-handoff/5',
        'decision': {
            'v0.5': 'SIT-BIP-0102 R5.7-g4o-sigma (Turn 683) at [20,20]. Red-Team Turn 691 veto-lift condition met and pinned here. Release display order: (1) every device signature for the txid is DEFAULT or ALL, (2) Surveyor check_pair authenticates every prevout of both stripped transactions as witness v1 or later, (3) only then the sigma fee arithmetic runs. R5.4 (v0.4), R8 and R9.1 unchanged.',
            'v0.6_candidates': 'R5.7-g4o-sigma-p (paired peer, handoff R4) and R5.7-g4o-sigma-w (authenticated P2WSH sigops, Turn 694).',
            'release_gate': 'v0.5 release gate runs handoff R4 (sigma gate pins) and this R5 (Red-Team closure pins plus signer call order).',
            'reopen_condition': 'A Core 28 run that refuses a sigma display inside its declared interval, or any withheld case reaching the fee arithmetic.',
        },
        'redteam_audit': {'pass_line': line, 'pins': vals, 'seconds': audit_seconds,
                          'pin_mutants': len(PINS), 'pin_mutants_rejected': rejected},
        'signer_order': order,
        'surveyor_pin_mutants': [elig_rejected, len(ELIG_PINS)],
        'classifier': cls,
        'classifier_seconds': cls_seconds,
        'source_sha256': hashes,
        'scope': 'Fee display only. Core behaviour comes from Red-Team Turn 691 regtest; signer order is checked by instrumenting the release display path over Surveyor Turn 692 wire fixtures. No consensus change.',
        'verify_cmd': 'python3 ' + SELF,
        'wall_seconds': round(time.time() - t0, 1),
    }
    print(json.dumps(record, indent=1, sort_keys=True))
    print('PASS v0.5 Architect handoff R5: Red-Team Turn 691 pins %d/%d (classifier %d/%d; inside-interval admitted %d/%d, min margin %d sat; Turn 684 attack withheld %d/%d, unscoped short %d worst %d sat; equivalence %d points %d diffs); pin mutants %d/%d; Surveyor check_pair before sigma: withheld %d/72 with %d fee computations, hash types refused %d/%d + empty before prevout lookup (%d/%d); g4o-s identity %d/%d; classifier %d scripts, %d diffs, %d eligible, named %d/%d; %.1fs' % (
        len(PINS), len(PINS), vals['classifier'][0], vals['classifier'][1],
        vals['inside_interval'][0], vals['inside_interval'][1], vals['inside_interval'][2],
        vals['attack_scope'][0], vals['attack_scope'][1], vals['attack_scope'][2], vals['attack_scope'][3],
        vals['equivalence'][0], vals['equivalence'][1], rejected, len(PINS),
        withheld, order['sigma_calls_after_conformance'] - 1, order['hashtypes_refused'], nref,
        order['hashtype_before_prevout'], nref + 1, order['identity_ok'], order['identity_checks'],
        cls['checks'], cls['diffs'], cls['eligible'], cls['named_ok'], cls['named'], time.time() - t0))


if __name__ == '__main__':
    main()
