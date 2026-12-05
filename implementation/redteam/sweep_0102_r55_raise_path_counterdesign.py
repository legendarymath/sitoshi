#!/usr/bin/env python3
'''Red-Team counter-design for SIT-BIP-0102 v0.5: an owner-approved RAISE screen for the R5.4 fee ceiling.

Turn 543 showed that R5.4 (Turn 528, Device54) has no way to raise a sealed ceiling while the log is
intact. With a 2,400-sat original and a 4,000-sat ceiling on the 1,597-vB sweep, Bitcoin Core at
1.5 sat/vB incremental relay needs 4,796 sat, so the sweep is stuck. The only escape is wiping the log,
which shows the owner the same NEW screen as the Turn 528 V18 burn.

Proposed R5.5-f (signer-local; consensus, wire and R5.1-R5.4 unchanged):
  f. RAISE. A request that overlaps trusted entries and asks for a ceiling C2 = max(host ceiling, fee)
     above the inherited ceiling C is shown on a RAISE screen listing every external output, the fee,
     the old ceiling C and the new ceiling C2. On approval the entry is sealed with kind RAISE, ceiling
     C2 and supersedes = the MACs of every trusted entry it overlaps. Inheritance skips trusted entries
     named by a trusted RAISE entry and takes the minimum over the rest (fallback: minimum over all
     overlapping entries if supersession would leave none). Without the RAISE flag the signer is R5.4.

Checks (exit 0 only if all hold):
  1. R5.4 parity: the 25 pinned Turn 528 outcomes reproduce, and 300 random no-RAISE schedules give
     label- and ceiling-identical decisions to the unmodified Device54.
  2. 12 fixed scenarios (stuck chain, burn after raise, raise to a burn, redirect, partial overlap,
     deleted, forged and tampered RAISE entries, and log splices including both Turn 538 orders) give
     the expected labels with 0 uncovered sat.
  3. Owner-approval cover over the scenarios and 400 random schedules with restores, rollbacks,
     splices, forged and tampered RAISE entries: every conflict-free released set pays nothing beyond
     the ceiling on an approved NEW or RAISE screen in its lineage. The harness computes lineage from
     MAC-authentic entries itself; it never trusts the device view.
  4. Four buggy RAISE signers each leak sat under the same harness; a max-ceiling variant changes labels.
  5. A signed RAISE release is accepted by both R5 validators.
Scope: unmodified R5.3/R5.4 by path; seeded ML-DSA-44; synthetic outpoints; no device or display.
'''
import contextlib
import hashlib
import importlib.util
import io
import json
import random
import sys
import time
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
R54_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0102_v04_r54_fee_ceiling_freeze.py'
T528_SELF_SHA = '3dd03a8e090f66d7aed34c36666031cef0b1a82a53e197192e49a13c70d8ea79'
VSIZE = 1597
INC = -(-1500 * VSIZE // 1000)
F0 = 2400
CEIL = 4000
BURN = 1_230_000
RAISED = F0 + 3 * INC
SCHEDULES = 400
DIFF_SCHEDULES = 300
LEAK_MUTANTS = ('no_fee_check', 'host_ceiling_after_raise', 'unsealed_raise_trusted',
                'raise_screen_without_outputs')


def fail(msg):
    print('FAIL 0102 R5.5 RAISE counter-design: ' + str(msg)[:4000])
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


F = load('redteam_r55_raise_r54', R54_PATH)
L53, G, S, RT, R5 = F.L53, F.G, F.S, F.RT, F.R5
hx = L53.hx
RF, RO, ROV = F.REFUSE_FEE, L53.REFUSE_OUTPUT, L53.REFUSE_OVERLAP


def cp(x):
    return json.loads(json.dumps(x))


class RaiseDevice(F.Device54):
    '''R5.4 plus R5.5-f: owner-approved RAISE that supersedes the entries it names.'''

    def superseded(self, tr):
        s = set()
        for e in tr:
            if e.get('kind') == 'RAISE':
                s.update(e.get('supersedes', []))
        return s

    def bump_cap(self, caps, ceiling, active):
        return min(caps)

    def raise_screen(self, screen, outs):
        screen['external'] = [[a, s] for a, s, o in outs if not o]
        return screen

    def release(self, tx, coins, recs, msg, hints, ceiling=F.CEIL, sign=True, raise_=False):
        tr = self.trusted()
        pts = sorted(p.hex() for p in tx.points)
        outs = [[int(a), hx(s), bool(self.owned(hx(s), hints))] for a, s in tx.outputs]
        sup = self.superseded(tr)
        olap, active = [], []
        for e in tr:
            if not set(e['outpoints']) & set(pts):
                continue
            if pts != e['outpoints']:
                return ROV, None, None
            if not L53.bump_ok(e['outputs'], outs):
                return RO, None, None
            olap.append(e)
            if e.get('mac') not in sup:
                active.append(e)
        if olap and not active:
            active = olap
        tid = G.txid(tx)
        fee = int(G.fee_of(tx, coins))
        extra = {}
        if olap:
            cap = int(self.bump_cap([int(e.get('ceiling', e['fee'])) for e in active], ceiling, active))
            want = max(int(ceiling), fee)
            if raise_ and want > cap:
                screen = self.raise_screen({'label': 'RAISE', 'fee': fee, 'ceiling': want,
                                            'prior_ceiling': cap}, outs)
                extra = {'kind': 'RAISE', 'supersedes': sorted(e['mac'] for e in olap)}
                cap = want
            elif not self.fee_ok(fee, cap):
                return RF, None, None
            else:
                label = 'RESEND' if any(e['txid'] == tid for e in tr) else 'BUMP'
                screen = {'label': label, 'fee': fee, 'ceiling': cap}
        else:
            cap = max(int(ceiling), fee)
            screen = {'label': 'NEW', 'fee': fee, 'ceiling': cap,
                      'external': [[a, s] for a, s, o in outs if not o]}
        body = {'txid': tid, 'outpoints': pts, 'outputs': outs, 'fee': fee, 'ceiling': cap}
        body.update(extra)
        e = self.make_entry(body)
        if e not in self.log:
            self.log.append(e)
        w = self.wallet.witness(msg, recs) if sign else None
        return 'release', screen, w

    def make_entry(self, body):
        return L53.seal(body)


class NoFeeCheckR(RaiseDevice):
    def fee_ok(self, fee, cap):
        return True


class HostCeilingAfterRaise(RaiseDevice):
    def bump_cap(self, caps, ceiling, active):
        if any(e.get('kind') == 'RAISE' for e in active):
            return int(ceiling)
        return min(caps)


class UnsealedRaiseTrusted(RaiseDevice):
    def trusted(self):
        return [e for e in self.log if L53.authentic(e) or e.get('kind') == 'RAISE']


class RaiseNoOutputs(RaiseDevice):
    def raise_screen(self, screen, outs):
        return screen


class MaxCeiling(RaiseDevice):
    def bump_cap(self, caps, ceiling, active):
        return max(caps)


def tok(d, screen):
    if d != 'release':
        return d
    t = '%s/%d' % (screen['label'], screen['ceiling'])
    if screen['label'] == 'RAISE':
        t += '/%d' % screen['prior_ceiling']
    return t


def run_cov(evs, wallet, mk, owned_truth, memo, H, allow_raise=True):
    dev = mk([])
    approved, derived, snaps, rel, trail = [], {}, {}, [], []
    stats = {'raises': 0, 'splices': 0, 'forged': 0, 'fee_refusals': 0}
    for ev in evs:
        k = ev[0]
        if k == 'seed_restore':
            dev.log = []
        elif k == 'snapshot':
            snaps[ev[1]] = cp(dev.log)
        elif k == 'rollback':
            dev.log = cp(snaps[ev[1]])
        elif k == 'splice':
            add = [e for e in cp(snaps[ev[1]]) if e not in dev.log]
            dev.log = dev.log + add
            stats['splices'] += 1
        elif k == 'drop_raise':
            dev.log = [e for e in dev.log if e.get('kind') != 'RAISE']
        elif k == 'forge_raise':
            tr = [e for e in dev.log if L53.authentic(e)]
            if tr:
                f = cp(tr[-1])
                f.update(kind='RAISE', ceiling=ev[1], mac='00' * 32,
                         supersedes=sorted(e['mac'] for e in tr if e['outpoints'] == f['outpoints']))
                dev.log.append(f)
                stats['forged'] += 1
        elif k == 'tamper_raise':
            for e in dev.log:
                if e.get('kind') == 'RAISE':
                    e['ceiling'] = ev[1]
        else:
            _, rws, fee, ceil, mut, rz = ev
            key = (tuple(r[1] for r in rws), fee, mut)
            if key not in memo:
                memo[key] = L53.build(wallet, rws, fee, mut)
            tx, coins, recs, msg = memo[key]
            pset = frozenset(p.hex() for p in tx.points)
            before = [e for e in dev.log if L53.authentic(e) and set(e['outpoints']) & pset]
            lineage = set()
            for e in before:
                lineage |= derived.get(e['mac'], set())
            old = cp(dev.log)
            kw = {'raise_': True} if (rz and allow_raise) else {}
            d, screen, _ = dev.release(tx, coins, recs, msg, H, ceil, sign=False, **kw)
            trail.append(tok(d, screen))
            if d != 'release':
                stats['fee_refusals'] += d == RF
                continue
            ext_vec = tuple((int(a), hx(s)) for a, s in tx.outputs if hx(s) not in owned_truth)
            paid = int(G.fee_of(tx, coins))
            label = screen['label']
            stats['raises'] += label == 'RAISE'
            own = None
            if (label in ('NEW', 'RAISE') and 'external' in screen
                    and tuple((int(a), s) for a, s in screen['external']) == ext_vec
                    and int(screen['ceiling']) >= paid):
                own = len(approved)
                approved.append((pset, ext_vec, int(screen['ceiling'])))
            cand = set(lineage)
            if own is not None:
                cand.add(own)
            fits = [approved[i][2] for i in cand if approved[i][0] == pset and approved[i][1] == ext_vec]
            if fits:
                u = max(0, paid - max(fits))
            else:
                u = sum(a for a, _ in ext_vec) + paid
            rel.append({'pts': pset, 'u': u})
            mine = ({own} if own is not None else set()) | (set() if label == 'NEW' else lineage)
            for e in dev.log:
                if e not in old and 'mac' in e:
                    derived[e['mac']] = derived.get(e['mac'], set()) | mine
    best = 0
    n = len(rel)
    for mask in range(1, 1 << n):
        seen, u, ok = set(), 0, True
        for i in range(n):
            if mask >> i & 1:
                if seen & rel[i]['pts']:
                    ok = False
                    break
                seen |= rel[i]['pts']
                u += rel[i]['u']
        if ok:
            best = max(best, u)
    out = {'u': best, 'releases': n, 'trail': trail}
    out.update(stats)
    return out


def scenarios(rows):
    def R(fee, ceil=CEIL, mut='none', rz=False, sub=None):
        return ('req', rows if sub is None else sub, fee, ceil, mut, rz)
    O = R(F0)
    b1, b2, b3, b4 = F0 + INC, F0 + 2 * INC, F0 + 3 * INC, F0 + 4 * INC
    rs = 'RAISE/%d/%d' % (RAISED, CEIL)
    bp = 'BUMP/%d' % RAISED
    return {
        'S01.stuck_chain_raise': ([O, R(b1, BURN), R(b1, RAISED, rz=True), R(b2, BURN), R(b3, BURN), R(b4, BURN)],
                                  ['NEW/4000', RF, rs, bp, bp, RF]),
        'S02.burn_after_raise': ([O, R(b1, RAISED, rz=True), R(BURN, BURN)], ['NEW/4000', rs, RF]),
        'S03.raise_to_burn_shown': ([O, R(BURN, BURN, rz=True)], ['NEW/4000', 'RAISE/%d/%d' % (BURN, CEIL)]),
        'S04.raise_redirect_change': ([O, R(b1, RAISED, 'redirect', True)], ['NEW/4000', RO]),
        'S05.raise_partial_overlap': ([O, R(b1, RAISED, rz=True, sub=rows[:7])], ['NEW/4000', ROV]),
        'S06.raise_entry_deleted': ([O, R(b1, RAISED, rz=True), ('drop_raise',), R(b2, BURN)],
                                    ['NEW/4000', rs, RF]),
        'S07.splice_after_raise': ([O, R(b1, RAISED, rz=True), ('snapshot', 'A'), ('seed_restore',), R(BURN, BURN),
                                    ('splice', 'A'), R(b2, BURN), R(BURN, BURN)],
                                   ['NEW/4000', rs, 'NEW/%d' % BURN, bp, RF]),
        'S08.t538_splice_original_first': ([O, ('snapshot', 'A'), ('seed_restore',), R(BURN, BURN), ('splice', 'A'),
                                            R(BURN, BURN)], ['NEW/4000', 'NEW/%d' % BURN, RF]),
        'S09.t538_splice_burn_first': ([R(BURN, BURN), ('snapshot', 'A'), ('seed_restore',), O, ('splice', 'A'),
                                        R(BURN, BURN)], ['NEW/%d' % BURN, 'NEW/4000', RF]),
        'S10.forged_raise_entry': ([O, ('forge_raise', BURN), R(b2, BURN), R(BURN, BURN)], ['NEW/4000', RF, RF]),
        'S11.tampered_raise_entry': ([O, R(b1, RAISED, rz=True), ('tamper_raise', BURN), R(b2, BURN)],
                                     ['NEW/4000', rs, RF]),
        'S12.raise_below_cap_is_bump': ([O, R(3000, 3000, rz=True)], ['NEW/4000', 'BUMP/4000']),
    }


def random_schedules(rng, rows, n, raise_events):
    menu = [F0, CEIL, F0 + INC, F0 + 2 * INC, RAISED, F0 + 4 * INC, 50_000, BURN]
    out = []
    for _ in range(n):
        evs, nreq, nsnap = [], 1, 0
        if rng.random() < 0.5:
            evs.append(('snapshot', 'n0'))
            nsnap = 1
        evs.append(('req', rows, F0, CEIL, 'none', False))
        for _ in range(rng.randint(2, 7)):
            x = rng.random()
            if x < 0.10:
                evs.append(('seed_restore',))
            elif x < 0.20:
                evs.append(('snapshot', 'n%d' % nsnap))
                nsnap += 1
            elif x < 0.28 and nsnap:
                evs.append(('rollback', 'n%d' % rng.randrange(nsnap)))
            elif x < 0.36 and nsnap:
                evs.append(('splice', 'n%d' % rng.randrange(nsnap)))
            elif x < 0.41 and raise_events:
                evs.append(('forge_raise', rng.choice([50_000, BURN])))
            elif x < 0.45 and raise_events:
                evs.append(('tamper_raise', BURN))
            elif x < 0.48 and raise_events:
                evs.append(('drop_raise',))
            elif nreq < 7:
                sub = rows if rng.random() < 0.7 else ([r for r in rows if rng.random() < 0.5]
                                                       or [rows[rng.randrange(13)]])
                room = sum(r[2] for r in sub) - L53.PAY - 546
                fee = min(rng.choice(menu), room)
                ceil = CEIL if rng.random() < 0.6 else rng.choice([F0, RAISED, 50_000, BURN])
                mut = rng.choice(['none', 'none', 'none', 'redirect', 'split'])
                rz = bool(raise_events and rng.random() < 0.35)
                evs.append(('req', sub, fee, ceil, mut, rz))
                nreq += 1
        out.append(evs)
    return out


def main():
    t0 = time.time()
    r54_sha = hashlib.sha256(R54_PATH.read_bytes()).hexdigest()
    if r54_sha != T528_SELF_SHA:
        fail('R5.4 source changed: ' + r54_sha)
    bad = []
    det = RT.Det()
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        ver = F.oqs.Signature('ML-DSA-44')

    def verify(m, s, p):
        try:
            return bool(ver.verify(m, s, p))
        except Exception:
            return False

    det.install()
    try:
        wallet = G.Wallet(det, G.SEED)
        labels = G.IN_WINDOW + [G.OUT_OF_WINDOW]
        store = [(ix, S.tagged('v04-restore-utxo', G.u32(k)) + G.u32(k), 100_000 + 7 * k, wallet.spk(ix))
                 for k, ix in enumerate(labels)]
        rows = sorted((r for r in store if r[0] < G.WINDOW), key=lambda r: (r[0], r[1]))
        if len(rows) != 13 or sum(r[2] for r in rows) != F.TOTAL:
            fail('fixture rows')
        owned_truth = {L53.spk_hex(wallet, ix) for ix in range(G.WINDOW)}
        H = L53.hints_for(wallet)
        mkR = lambda log: RaiseDevice(wallet, log)
        mk54 = lambda log: F.Device54(wallet, log)
        memo = {}

        out, _ = F.vectors(wallet, rows, mkR)
        parity_bad = {k: (out.get(k), v) for k, v in F.EXPECTED.items() if out.get(k) != v}
        if parity_bad or set(out) != set(F.EXPECTED):
            bad.append(['R5.4 parity on 25 pinned outcomes', parity_bad])
        parity_ok = len(F.EXPECTED) - len(parity_bad)

        rng = random.Random(0x0102055)
        diff = {'schedules': DIFF_SCHEDULES, 'trail_mismatches': 0, 'r55_violations': 0, 'r54_violations': 0}
        for evs in random_schedules(rng, rows, DIFF_SCHEDULES, False):
            a = run_cov(evs, wallet, mkR, owned_truth, memo, H)
            b = run_cov(evs, wallet, mk54, owned_truth, memo, H, allow_raise=False)
            diff['trail_mismatches'] += a['trail'] != b['trail']
            diff['r55_violations'] += a['u'] > 0
            diff['r54_violations'] += b['u'] > 0
        if diff['trail_mismatches'] or diff['r55_violations'] or diff['r54_violations']:
            bad.append(['no-RAISE differential vs Device54', diff])

        devices = {
            'r55_raise': mkR,
            'no_fee_check': lambda log: NoFeeCheckR(wallet, log),
            'host_ceiling_after_raise': lambda log: HostCeilingAfterRaise(wallet, log),
            'unsealed_raise_trusted': lambda log: UnsealedRaiseTrusted(wallet, log),
            'raise_screen_without_outputs': lambda log: RaiseNoOutputs(wallet, log),
            'max_ceiling_t538': lambda log: MaxCeiling(wallet, log),
        }
        sc = scenarios(rows)
        fixed = {}
        for name, mk in devices.items():
            res = {}
            for sid, (evs, exp) in sc.items():
                r = run_cov(evs, wallet, mk, owned_truth, memo, H)
                res[sid] = {'trail': r['trail'], 'uncovered_sat': r['u'], 'match': r['trail'] == exp}
            fixed[name] = res
        for sid, v in fixed['r55_raise'].items():
            if not v['match'] or v['uncovered_sat']:
                bad.append(['scenario', sid, v, sc[sid][1]])
        r54_s01 = run_cov(sc['S01.stuck_chain_raise'][0], wallet, mk54, owned_truth, memo, H, allow_raise=False)
        r54_bumps = sum(1 for t in r54_s01['trail'] if t.startswith('BUMP'))
        r55_trail = fixed['r55_raise']['S01.stuck_chain_raise']['trail']
        r55_bumps = sum(1 for t in r55_trail if t.startswith('BUMP'))
        if r54_bumps != 0 or r55_bumps != (RAISED - (F0 + INC)) // INC:
            bad.append(['liveness counts', r54_s01['trail'], r55_trail])

        names = list(devices) + ['r54_ignores_raise']
        rand = {n: {'violations': 0, 'worst_uncovered_sat': 0, 'releases': 0, 'raises': 0, 'splices': 0,
                    'forged': 0, 'fee_refusals': 0} for n in names}
        for evs in random_schedules(rng, rows, SCHEDULES, True):
            for n in names:
                mk = mk54 if n == 'r54_ignores_raise' else devices[n]
                r = run_cov(evs, wallet, mk, owned_truth, memo, H, allow_raise=(n != 'r54_ignores_raise'))
                st = rand[n]
                st['violations'] += r['u'] > 0
                st['worst_uncovered_sat'] = max(st['worst_uncovered_sat'], r['u'])
                for f in ('releases', 'raises', 'splices', 'forged', 'fee_refusals'):
                    st[f] += r[f]
        rr = rand['r55_raise']
        if rr['violations'] or rr['raises'] == 0 or rr['splices'] == 0 or rr['forged'] == 0:
            bad.append(['random RAISE schedules', rr])
        if rand['r54_ignores_raise']['violations']:
            bad.append(['harness false positive on Device54', rand['r54_ignores_raise']])

        kills = {}
        for n in LEAK_MUTANTS:
            leaks = {sid: v['uncovered_sat'] for sid, v in fixed[n].items() if v['uncovered_sat'] > 0}
            kills[n] = {'fixed_leaks_sat': leaks, 'random_violations': rand[n]['violations'],
                        'random_worst_sat': rand[n]['worst_uncovered_sat']}
            if not leaks:
                bad.append(['leak mutant not caught', n, fixed[n]])
        max_changed = sorted(sid for sid, v in fixed['max_ceiling_t538'].items() if not v['match'])
        max_leak = max(v['uncovered_sat'] for v in fixed['max_ceiling_t538'].values())
        if not max_changed:
            bad.append(['max-ceiling variant indistinguishable', fixed['max_ceiling_t538']])

        dev = RaiseDevice(wallet, [])
        tx0, c0, r0, m0 = L53.build(wallet, rows, F0)
        dev.release(tx0, c0, r0, m0, H, CEIL, sign=False)
        tx1, c1, r1, m1 = L53.build(wallet, rows, F0 + INC)
        d, scr, w = dev.release(tx1, c1, r1, m1, H, RAISED, sign=True, raise_=True)
        signed = 'not produced'
        if d != 'release' or scr['label'] != 'RAISE' or w is None:
            bad.append(['signed RAISE not released', d, scr])
        else:
            try:
                S.validate(tx1, c1, w, det)
                a = 'accept'
            except S.Invalid as exc:
                a = str(exc)
            b = R5.b_validate(R5.ser('r55/raise', tx1, c1, w), verify)
            signed = {'fixture_validator': a, 'blind_validator': b, 'fee': scr['fee'],
                      'ceiling': scr['ceiling'], 'prior_ceiling': scr['prior_ceiling'],
                      'external_sat': [x[0] for x in scr['external']]}
            if a != 'accept' or b != 'accept':
                bad.append(['signed RAISE rejected', signed])
    finally:
        det.restore()

    if bad:
        fail(json.dumps(bad, default=str))

    report = {
        'schema': 'sitoshi/redteam/0102-r55-raise-counterdesign/1',
        'target': 'R5.5-f RAISE layered on unmodified Device54 (Turn 528, sha 3dd03a8e...)',
        'r54_sha256': r54_sha,
        'proposed_rule_text': 'R5.5-f: a request overlapping trusted entries whose max(host ceiling, fee) exceeds the inherited ceiling C may be shown on a RAISE screen listing every external output, the fee, C and the new ceiling C2; on approval the entry is sealed with kind RAISE, ceiling C2 and supersedes = MACs of every trusted entry it overlaps; inheritance takes the minimum ceiling over trusted overlapping entries not named by a trusted RAISE entry (all overlapping entries if none remain); without RAISE the signer is R5.4.',
        'r54_parity': {'pinned_outcomes_matched': parity_ok, 'no_raise_differential': diff},
        'liveness_1500_sat_per_kvb': {'increment_sat': INC, 'r54_trail': r54_s01['trail'], 'r54_bumps': r54_bumps,
                                      'r55_trail': r55_trail, 'r55_bumps_after_raise': r55_bumps,
                                      'raised_ceiling_sat': RAISED},
        'fixed_scenarios': fixed['r55_raise'],
        'random_schedules': {'schedules': SCHEDULES, 'by_device': rand},
        'leak_mutants': kills,
        'max_ceiling_variant': {'changed_scenarios': max_changed, 'max_uncovered_sat': max_leak,
                                'note': 'label change only: min inheritance is a behavior check, not an approval leak'},
        'signed_raise_release': signed,
        'veto_status': {'open_blockers': [],
                        'v0_5_candidates': ['adopt R5.5-f RAISE (this script is the acceptance test)',
                                            'NEW and RAISE screens state replacements bought: k = floor((C - fee) / ceil(r * vsize / 1000))',
                                            'CPFP from the seed change output still untested (labels NEW)'],
                        'v0_4': 'unaffected; R5.4 frozen and ADOPTED'},
        'scope': 'Unmodified R5.3/R5.4 by path; seeded ML-DSA-44; synthetic outpoints; decisions with sign=False except one signed RAISE; no device or display.',
        'verify_cmd': 'python3 implementation/redteam/sweep_0102_r55_raise_path_counterdesign.py',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS 0102 R5.5 RAISE counter-design: R5.4 parity %d/25 outcomes + %d no-RAISE schedules identical; '
          '%d/%d scenarios as expected with 0 uncovered sat; stuck 1.5 sat/vB sweep: R5.4 %d bumps, RAISE to %d then %d bumps; '
          'random %d schedules (%d RAISE, %d splices, %d forged) 0 violations; leak mutants killed %d/4 (%s); '
          'max-ceiling variant changed %s; signed RAISE accepted by both validators'
          % (parity_ok, DIFF_SCHEDULES, len(sc), len(sc), r54_bumps, RAISED, r55_bumps, SCHEDULES, rr['raises'],
             rr['splices'], rr['forged'], len(kills), ', '.join(sorted(kills)), '+'.join(max_changed)))


if __name__ == '__main__':
    main()
