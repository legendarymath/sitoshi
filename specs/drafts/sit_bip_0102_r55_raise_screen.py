#!/usr/bin/env python3
'''SIT-BIP-0102 R5.5 draft for v0.5: owner-approved RAISE (f) and a replacements-bought line (g).

R5.4 (ADOPTED for v0.4) caps every fee bump at the lowest sealed ceiling. Turn 543 showed that the
owner cannot raise that ceiling while the log is intact: the 13-input, 1,597-vB sweep with a 2,400-sat
fee and a 4,000-sat ceiling gets 0 replacements at a 1.5 sat/vB incremental relay fee. Turn 550
(Red-Team) wrote a RAISE counter-design and its acceptance test. This draft adopts that text unchanged
as R5.5-f and adds the second v0.5 item Red-Team filed, R5.5-g (display only).

Checks (exit 0 only if all hold):
  1. Red-Team's Turn 550 harness passes unmodified. The same harness, with its RaiseDevice replaced by
     Device55 (R5.5-f + R5.5-g), passes with a report identical except for elapsed time, and Device55
     handled the releases.
  2. The k formula equals a step-by-step Core replacement chain (each fee >= previous fee +
     ceil(r * vsize / 1000)) on a grid, and a longest-chain DP over all fee schedules; three wrong
     formulas each overstate k on the grid.
  3. On the real fixture, every k shown on the NEW and RAISE screens equals the number of bumps the
     signer then accepts before refusing, at 1,000 / 1,500 / 2,000 sat/kvB, with the host asking for a
     1,230,000-sat ceiling on every bump.
  4. The rendered RAISE screen lists every external output, the fee, the old and the new ceiling.
Scope: unmodified R5.4 freeze and Red-Team harness by path; seeded ML-DSA-44; synthetic outpoints;
vsize 1,597 is Bitcoin Core's measurement of this fixture (Turn 537); no device or display.
'''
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
SELF = Path(__file__).resolve()
RT_PATH = ROOT / 'implementation' / 'redteam' / 'sweep_0102_r55_raise_path_counterdesign.py'
R54_PATH = HERE / 'sit_bip_0102_v04_r54_fee_ceiling_freeze.py'
R54_PIN = '3dd03a8e090f66d7aed34c36666031cef0b1a82a53e197192e49a13c70d8ea79'
DISPLAY_RATES = (1000, 1500)
CHAIN_RATES = (1000, 1500, 2000)
GRID_RATES = (100, 250, 1000, 1500, 2000)
HOST_CEILING = 1_230_000
EXPECT_K = {'NEW': {1000: 1, 1500: 0, 2000: 0}, 'RAISE': {1000: 3, 1500: 2, 2000: 1}}
EXPECT_MAXRATE = {'NEW': 2504, 'RAISE': 6003}
EXPECT_ONE_BUMP = {1000: 3997, 1500: 4796}

RULE_TEXT = {
    'R5.5-f': ('RAISE. When the owner asks to raise the ceiling on a request whose outpoints match logged '
               'entries, and the requested ceiling C2 = max(host ceiling, fee) exceeds the inherited ceiling C, '
               'the device shows a RAISE screen listing every external output, the fee, C and C2. On approval it '
               'seals an entry with kind RAISE, ceiling C2 and supersedes = the MACs of every trusted entry the '
               'request overlaps. A later bump inherits the minimum ceiling over trusted overlapping entries that '
               'no trusted RAISE entry names (all overlapping entries if none remain). Without a RAISE request '
               'the signer behaves exactly as R5.4. (Turn 550 text, unchanged.)'),
    'R5.5-g': ('Replacements bought (display only). Every NEW, RAISE and BUMP screen also shows, for incremental '
               'relay feerates r = 1,000 and 1,500 sat/kvB: k = floor((C - fee) / ceil(r * vsize / 1000)) further '
               'replacements; the ceiling fee + (k + 1) * ceil(r * vsize / 1000) that would buy one more; and the '
               'highest feerate C pays, floor(1000 * C / vsize) sat/kvB. vsize is the device count for the '
               'transaction it signs. These lines never change a decision.'),
    'unchanged': 'Consensus, the R5 witness layout, the wire format, and R5.1 through R5.4 clauses a-e.',
}


def fail(msg):
    print('FAIL SIT-BIP-0102 R5.5 draft: ' + str(msg)[:4000])
    sys.exit(1)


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


def increment(rate, vsize):
    return -(-rate * vsize // 1000)


def bumps_bought(ceiling, fee, vsize, rate):
    if ceiling < fee:
        raise ValueError('ceiling below fee')
    return (ceiling - fee) // increment(rate, vsize)


def next_ceiling(ceiling, fee, vsize, rate):
    return fee + (bumps_bought(ceiling, fee, vsize, rate) + 1) * increment(rate, vsize)


def max_feerate(ceiling, vsize):
    return ceiling * 1000 // vsize


def core_chain(ceiling, fee, vsize, rate):
    step = increment(rate, vsize)
    n = 0
    while fee + step <= ceiling:
        fee += step
        n += 1
    return n


def longest_table(ceiling, step):
    best = {}
    for f in range(ceiling, -1, -1):
        b = 0
        for g in range(f + step, ceiling + 1):
            if 1 + best[g] > b:
                b = 1 + best[g]
        best[f] = b
    return best


MUTANT_K = {
    'floor_increment': lambda C, f, v, r: (C - f) // max(1, r * v // 1000),
    'ceil_division': lambda C, f, v, r: -(-(C - f) // increment(r, v)),
    'ignores_current_fee': lambda C, f, v, r: C // increment(r, v),
}


def grid_check():
    st = {'cases': 0, 'dp_cases': 0, 'mismatch_count': 0, 'mismatches': []}
    over = {m: None for m in MUTANT_K}

    def one(C, f, v, r):
        st['cases'] += 1
        k = bumps_bought(C, f, v, r)
        if k != core_chain(C, f, v, r):
            st['mismatch_count'] += 1
            if len(st['mismatches']) < 5:
                st['mismatches'].append(['chain', C, f, v, r, k])
        for m, fn in MUTANT_K.items():
            if over[m] is None:
                mk = fn(C, f, v, r)
                if mk > k:
                    over[m] = {'ceiling': C, 'fee': f, 'vsize': v, 'rate': r, 'k': k, 'mutant_k': mk}

    for v in range(1, 26):
        for r in GRID_RATES:
            for f in range(21):
                for C in range(f, f + 81):
                    one(C, f, v, r)
    for r in GRID_RATES:
        s = increment(r, 1597)
        for f in (0, 2400, 4796):
            for j in range(6):
                for d in range(-3, 4):
                    C = f + j * s + d
                    if C >= f:
                        one(C, f, 1597, r)
    for v in range(1, 7):
        for r in GRID_RATES:
            s = increment(r, v)
            for C in range(31):
                best = longest_table(C, s)
                for f in range(min(C, 10) + 1):
                    st['dp_cases'] += 1
                    if best[f] != bumps_bought(C, f, v, r):
                        st['mismatch_count'] += 1
                        if len(st['mismatches']) < 5:
                            st['mismatches'].append(['dp', C, f, v, r, best[f]])
    st['mutant_overstatements'] = over
    return st


def make_device55(C):
    class Device55(C.RaiseDevice):
        '''R5.5 = R5.4 + f (RAISE, Turn 550) + g (replacements-bought lines, display only).'''
        releases = 0

        def release(self, *a, **kw):
            Device55.releases += 1
            return super().release(*a, **kw)

        def render(self, screen, vsize):
            fee, cap = int(screen['fee']), int(screen['ceiling'])
            lines = ['%s: fee %d sat, ceiling %d sat' % (screen['label'], fee, cap)]
            if screen['label'] == 'RAISE':
                lines.append('previous ceiling %d sat' % int(screen['prior_ceiling']))
            for a, s in screen.get('external', []):
                lines.append('pay %d sat to %s' % (int(a), s))
            for r in DISPLAY_RATES:
                k = bumps_bought(cap, fee, vsize, r)
                lines.append('at %d sat/kvB relay increment: %d more replacements; a %d sat ceiling buys %d'
                             % (r, k, next_ceiling(cap, fee, vsize, r), k + 1))
            lines.append('highest feerate this ceiling pays: %d sat/kvB' % max_feerate(cap, vsize))
            return lines
    return Device55


def parse_report(text):
    i = text.find('{' + chr(10))
    if i < 0:
        return None
    try:
        obj, _ = json.JSONDecoder().raw_decode(text[i:])
    except ValueError:
        return None
    return obj


def status_line(text):
    ls = [x for x in text.splitlines() if x.startswith('PASS ') or x.startswith('FAIL ')]
    return ls[-1] if ls else ''


def harness():
    C = load('arch_r55_counterdesign_harness', RT_PATH)
    D55 = make_device55(C)
    C.RaiseDevice = D55
    rc = 0
    try:
        C.main()
    except SystemExit as exc:
        rc = exc.code if isinstance(exc.code, int) else 1
    sys.stdout.flush()
    print('DEVICE55 ' + json.dumps({'rc': rc, 'releases': D55.releases}))
    sys.exit(rc)


def main():
    t0 = time.time()
    r54 = sha(R54_PATH)
    if r54 != R54_PIN:
        fail('R5.4 freeze changed: ' + r54)
    if not RT_PATH.exists():
        fail('missing ' + str(RT_PATH))
    py = sys.executable
    procs = {
        'unmodified': subprocess.Popen([py, str(RT_PATH)], cwd=str(ROOT), stdout=subprocess.PIPE,
                                       stderr=subprocess.PIPE, text=True),
        'device55': subprocess.Popen([py, str(SELF), '--harness'], cwd=str(ROOT), stdout=subprocess.PIPE,
                                     stderr=subprocess.PIPE, text=True),
    }
    bad = []

    grid = grid_check()
    if grid['mismatch_count']:
        bad.append(['k formula disagrees with Core chain or DP', grid['mismatches']])
    missed = [m for m, v in grid['mutant_overstatements'].items() if v is None]
    if missed:
        bad.append(['wrong k formula never overstated', missed])

    C = load('arch_r55_counterdesign', RT_PATH)
    D55 = make_device55(C)
    F, L53, G, S = C.F, C.L53, C.G, C.S
    VS = C.VSIZE
    if (VS, C.F0, C.CEIL, C.RAISED) != (1597, 2400, 4000, 9588):
        bad.append(['harness constants', VS, C.F0, C.CEIL, C.RAISED])
    one_bump = {r: C.F0 + increment(r, VS) for r in (1000, 1500)}
    if one_bump != EXPECT_ONE_BUMP:
        bad.append(['Turn 537 one-bump ceilings', one_bump])

    det = C.RT.Det()
    det.install()
    try:
        wallet = G.Wallet(det, G.SEED)
        labels = G.IN_WINDOW + [G.OUT_OF_WINDOW]
        store = [(ix, S.tagged('v04-restore-utxo', G.u32(k)) + G.u32(k), 100_000 + 7 * k, wallet.spk(ix))
                 for k, ix in enumerate(labels)]
        rows = sorted((r for r in store if r[0] < G.WINDOW), key=lambda r: (r[0], r[1]))
        if len(rows) != 13 or sum(r[2] for r in rows) != F.TOTAL:
            fail('fixture rows')
        H = L53.hints_for(wallet)
        memo = {}

        def build(fee):
            if fee not in memo:
                memo[fee] = L53.build(wallet, rows, fee)
            return memo[fee]

        dev = D55(wallet, [])
        d0, s_new, _ = dev.release(*build(C.F0), H, C.CEIL, sign=False)
        log_new = C.cp(dev.log)
        raise_fee = C.F0 + increment(1500, VS)
        d1, s_raise, _ = dev.release(*build(raise_fee), H, C.RAISED, sign=False, raise_=True)
        log_raise = C.cp(dev.log)
        if d0 != 'release' or s_new['label'] != 'NEW' or int(s_new['ceiling']) != C.CEIL:
            fail(['NEW setup', d0, s_new])
        if (d1 != 'release' or s_raise['label'] != 'RAISE' or int(s_raise['ceiling']) != C.RAISED
                or int(s_raise['prior_ceiling']) != C.CEIL):
            fail(['RAISE setup', d1, s_raise])

        def chain(log, start, rate):
            d = D55(wallet, C.cp(log))
            n, f, seen = 0, start, []
            while n <= 20:
                f += increment(rate, VS)
                dec, scr, _ = d.release(*build(f), H, HOST_CEILING, sign=False)
                if dec != 'release':
                    return n, dec, f, seen
                seen.append('%s/%d' % (scr['label'], int(scr['ceiling'])))
                n += 1
            return n, 'no refusal', f, seen

        chains = {}
        for name, scr, log in (('NEW', s_new, log_new), ('RAISE', s_raise, log_raise)):
            cap, fee = int(scr['ceiling']), int(scr['fee'])
            for r in CHAIN_RATES:
                k = bumps_bought(cap, fee, VS, r)
                n, dec, last, seen = chain(log, fee, r)
                row = {'shown_k': k, 'accepted_bumps': n, 'stop': dec, 'refused_fee': last, 'labels': seen,
                       'next_ceiling': next_ceiling(cap, fee, VS, r)}
                chains['%s@%d' % (name, r)] = row
                if n != k or dec != C.RF or any(not x.startswith('BUMP/') for x in seen):
                    bad.append(['shown k differs from signer behavior', name, r, row])
                if k != EXPECT_K[name][r]:
                    bad.append(['pinned k', name, r, k])
            if max_feerate(cap, VS) != EXPECT_MAXRATE[name]:
                bad.append(['pinned max feerate', name, max_feerate(cap, VS)])

        lines_new = dev.render(s_new, VS)
        lines_raise = dev.render(s_raise, VS)
        text = chr(10).join(lines_raise)
        need = ['fee %d sat' % raise_fee, 'ceiling %d sat' % C.RAISED, 'previous ceiling %d sat' % C.CEIL]
        need += ['pay %d sat' % int(a) for a, _ in s_raise.get('external', [])]
        missing = [x for x in need if x not in text]
        if not s_raise.get('external') or missing:
            bad.append(['RAISE render', missing, lines_raise])
        if 'a 4796 sat ceiling buys 1' not in chr(10).join(lines_new):
            bad.append(['NEW render does not name the Turn 537 4,796-sat boundary', lines_new])
    finally:
        det.restore()

    res = {}
    for k, p in procs.items():
        try:
            out, err = p.communicate(timeout=1800)
        except subprocess.TimeoutExpired:
            p.kill()
            fail('harness timeout: ' + k)
        res[k] = {'rc': p.returncode, 'out': out, 'err': err[-1500:]}
    base = parse_report(res['unmodified']['out'])
    mine = parse_report(res['device55']['out'])
    d55_lines = [x for x in res['device55']['out'].splitlines() if x.startswith('DEVICE55 ')]
    d55 = json.loads(d55_lines[-1][9:]) if d55_lines else {}
    lines = {k: status_line(v['out']) for k, v in res.items()}
    for k, v in res.items():
        if v['rc'] != 0 or not lines[k].startswith('PASS 0102 R5.5 RAISE counter-design'):
            bad.append(['Red-Team harness ' + k, v['rc'], lines[k][:600], v['err'][-600:]])
    diffs = []
    if base is None or mine is None:
        bad.append(['harness report missing', base is None, mine is None])
    else:
        keys = sorted((set(base) | set(mine)) - {'elapsed_s'})
        diffs = [k for k in keys if base.get(k) != mine.get(k)]
        if diffs:
            bad.append(['Device55 changed the harness report', diffs])
    if d55.get('rc') != 0 or not d55.get('releases'):
        bad.append(['Device55 not exercised by harness', d55])

    if bad:
        fail(json.dumps(bad, default=str))

    rr = mine['random_schedules']['by_device']['r55_raise']
    report = {
        'schema': 'sitoshi/sit-bip-0102-r55-draft/1',
        'status': 'v0.5 candidate; R5.4 stays ADOPTED for v0.4',
        'rule_text': RULE_TEXT,
        'r54_sha256': r54,
        'redteam_harness': {'path': str(RT_PATH.relative_to(ROOT)), 'sha256': sha(RT_PATH),
                            'unmodified_pass_line': lines['unmodified'],
                            'device55_pass_line': lines['device55'],
                            'device55_releases': d55['releases'], 'report_diffs_except_elapsed': diffs,
                            'random_r55': rr},
        'formula_grid': grid,
        'fixture': {'vsize': VS, 'one_bump_ceilings_turn537': one_bump, 'chains': chains,
                    'render_new': lines_new, 'render_raise': lines_raise},
        'carried': ['CPFP child spending the seed change output (labels NEW) still untested',
                    'log-splice event for the standard gate (Turn 538)',
                    'vsize must be computed on-device; reference uses the Core-measured 1,597 vB'],
        'reopen_clause': 'Reopen if the Turn 550 harness fails unmodified or with Device55, if any shown k differs from accepted bumps, or if the R5.4 freeze hash changes.',
        'verify_cmd': 'python3 specs/drafts/sit_bip_0102_r55_raise_screen.py',
        'self_sha256': sha(SELF),
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS SIT-BIP-0102 R5.5 draft: Turn 550 harness passes unmodified and with Device55 (identical report, '
          '%d Device55 releases, %d random schedules 0 violations); k formula matches Core chain on %d cases and '
          'DP on %d, wrong formulas overstated 3/3; fixture k shown = bumps accepted: NEW %s, RAISE %s; '
          'NEW names 4796-sat boundary; RAISE screen lists %d external outputs'
          % (d55['releases'], mine['random_schedules']['schedules'], grid['cases'], grid['dp_cases'],
             '/'.join(str(chains['NEW@%d' % r]['accepted_bumps']) for r in CHAIN_RATES),
             '/'.join(str(chains['RAISE@%d' % r]['accepted_bumps']) for r in CHAIN_RATES),
             len(s_raise['external'])))


if __name__ == '__main__':
    if len(sys.argv) == 2 and sys.argv[1] == '--harness':
        harness()
    else:
        main()
