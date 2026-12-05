#!/usr/bin/env python3
'''Red-Team acceptance gate for SIT-BIP-0102 R5.3-e (sealed BUMP fee ceiling).

Turn 523: R5.3 lets a same-input BUMP cut seed-derived change to 546 sat and pay 1,230,000 sat in fees.
Proposed R5.3-e: (i) the NEW screen shows a fee ceiling >= its fee; (ii) the sealed log MAC covers the
ceiling; (iii) a BUMP/RESEND is refused if its fee exceeds the minimum ceiling of the trusted entries it
overlaps, with no slack, and it stores that inherited ceiling; (iv) a host-supplied ceiling is ignored on BUMP.

This file pins the vectors an implementation must pass and shows they reject five plausible wrong ones:
  host_ceiling      BUMP checks the ceiling the host sends instead of the sealed one
  unsealed_ceiling  the log MAC does not cover the ceiling, so the host can raise it in storage
  hidden_ceiling    the ceiling is enforced but never shown on the NEW screen
  off_by_one        refuses only fee > ceiling + 1
  compact_reset     log keeps one entry per outpoint set and a BUMP stores a fresh host ceiling
Two correct variants must pass: the reference device and a compacting device that stores the inherited
ceiling. reset_no_compact (fresh ceiling, full log) is expected to be equivalent: the retained root entry
still bounds the minimum. If a later SIT-BIP-0102 draft exposes Device.release(..., ceiling=...), it runs
through the same vectors and is reported; its verdict never changes this script's exit code.
Scope: unmodified R5.3 and its imports loaded by path; seeded ML-DSA-44; synthetic outpoints; exhaustive
conflict-free subsets. No device or display hardware.
'''
import contextlib
import hashlib
import hmac
import importlib.util
import inspect
import io
import json
import random
import sys
import time
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
DRAFTS = ROOT / 'specs' / 'drafts'
R53_PATH = DRAFTS / 'sit_bip_0102_r53_full_output_label.py'
PAY = 70_000
CEIL = 4_000
BURN_FEE = 1_230_000
TOTAL = 1_300_546
SCHEDULES = 400
REFUSE_FEE = 'refused: bump fee above approved ceiling'
CLEAN = ('ceiling', 'compact_inherit')
MUTANTS = ('host_ceiling', 'unsealed_ceiling', 'hidden_ceiling', 'off_by_one', 'compact_reset')
EQUIVALENT = ('reset_no_compact',)
VARIANTS = CLEAN + MUTANTS + EQUIVALENT
EXPECT = {
    'intact_burn': (['NEW'], 1),
    'bump_4000': (['NEW', 'BUMP'], 0),
    'bump_4001': (['NEW'], 1),
    'host_ceiling_chain': (['NEW', 'BUMP'], 1),
    'tamper_then_burn': (['NEW', 'NEW'], 0),
    'seed_restore_burn': (['NEW', 'NEW'], 0),
    'rollback_burn': (['NEW', 'NEW'], 0),
    'owner_approved_huge_ceiling': (['NEW', 'BUMP'], 0),
}


def fail(msg):
    print('FAIL 0102 R5.3-e acceptance gate: ' + str(msg))
    sys.exit(1)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


if not R53_PATH.exists():
    fail('missing ' + str(R53_PATH))
L53 = load('sit_bip_0102_r53_for_r53e_gate', R53_PATH)
G, S, RT, R5 = L53.G, L53.S, L53.RT, L53.R5
hx = L53.hx


def mac_body(e, drop):
    return json.dumps({k: v for k, v in e.items() if k not in drop}, sort_keys=True,
                      separators=(',', ':')).encode()


class GateDevice(L53.Device):
    '''R5.3 plus R5.3-e, with one switch per mutant.'''

    def __init__(self, wallet, log=None, variant='ceiling'):
        super().__init__(wallet, log)
        self.variant = variant

    def _drop(self):
        return ('mac', 'ceiling') if self.variant == 'unsealed_ceiling' else ('mac',)

    def _tag(self, e):
        return hmac.new(L53.MAC_KEY, mac_body(e, self._drop()), hashlib.sha256).hexdigest()

    def trusted(self):
        return [e for e in self.log
                if isinstance(e, dict) and hmac.compare_digest(self._tag(e), str(e.get('mac', '')))]

    def release(self, tx, coins, recs, msg, hints, ceiling=CEIL, sign=True):
        v = self.variant
        tr = self.trusted()
        pts = sorted(p.hex() for p in tx.points)
        outs = [[int(a), hx(s), bool(self.owned(hx(s), hints))] for a, s in tx.outputs]
        caps = []
        for e in tr:
            if not set(e['outpoints']) & set(pts):
                continue
            if pts != e['outpoints']:
                return L53.REFUSE_OVERLAP, None, None
            if not L53.bump_ok(e['outputs'], outs):
                return L53.REFUSE_OUTPUT, None, None
            caps.append(int(e.get('ceiling', e['fee'])))
        tid = G.txid(tx)
        fee = G.fee_of(tx, coins)
        if caps:
            cap = int(ceiling) if v == 'host_ceiling' else min(caps)
            if fee > cap + (1 if v == 'off_by_one' else 0):
                return REFUSE_FEE, None, None
            label = 'RESEND' if any(e['txid'] == tid for e in tr) else 'BUMP'
            stored = max(int(ceiling), fee) if v in ('compact_reset', 'reset_no_compact') else cap
        else:
            label = 'NEW'
            cap = stored = max(int(ceiling), fee)
        screen = {'label': label, 'fee': fee}
        if v != 'hidden_ceiling':
            screen['ceiling'] = cap
        if label == 'NEW':
            screen['external'] = [[a, s] for a, s, o in outs if not o]
        e = {'txid': tid, 'outpoints': pts, 'outputs': outs, 'fee': fee, 'ceiling': stored}
        e['mac'] = self._tag(e)
        if v.startswith('compact'):
            self.log[:] = [x for x in self.log if not (isinstance(x, dict) and x.get('outpoints') == pts)]
        if e not in self.log:
            self.log.append(e)
        w = self.wallet.witness(msg, recs) if sign else None
        return 'release', screen, w


def make(kind, wallet, cls):
    if kind == 'r53':
        return L53.Device(wallet, [])
    if kind == 'candidate':
        return cls(wallet, [])
    return GateDevice(wallet, [], kind)


def run(events, wallet, kind, owned_truth, memo, cls=None, sign=None):
    dev = make(kind, wallet, cls)
    takes_ceiling = 'ceiling' in inspect.signature(dev.release).parameters
    H = L53.hints_for(wallet)
    snaps, rel, dec, origin_of = {}, [], {}, {}
    for ev in events:
        k = ev[0]
        if k == 'seed_restore':
            dev.log = []
            continue
        if k == 'snapshot':
            snaps[ev[1]] = json.loads(json.dumps(dev.log))
            continue
        if k == 'rollback':
            dev.log = json.loads(json.dumps(snaps[ev[1]]))
            continue
        if k == 'tamper':
            for e in dev.log:
                if isinstance(e, dict):
                    e['ceiling'] = int(ev[1])
            continue
        _, rid, rws, fee, ceil = ev
        if rid not in memo:
            memo[rid] = L53.build(wallet, rws, fee)
        tx, coins, recs, msg = memo[rid]
        pts_hex = set(p.hex() for p in tx.points)
        ov = [e for e in dev.trusted() if set(e['outpoints']) & pts_hex]
        if takes_ceiling:
            d, screen, _ = dev.release(tx, coins, recs, msg, H, ceiling=ceil, sign=False)
        else:
            d, screen, _ = dev.release(tx, coins, recs, msg, H, sign=False)
        dec[rid] = d
        if d != 'release':
            continue
        if sign is not None:
            sign(kind + '/' + rid, tx, coins, recs, msg)
        ext_vec = tuple((i, int(a), hx(s)) for i, (a, s) in enumerate(tx.outputs) if hx(s) not in owned_truth)
        ext = sum(a for _, a, _ in ext_vec)
        paid = G.fee_of(tx, coins)
        label = screen['label']
        if label == 'NEW':
            origin = len(rel)
            shown_ext = sum(a for a, _ in screen['external'])
            shown_fee = int(screen.get('ceiling', screen['fee']))
        else:
            origin = origin_of.get(ov[0]['mac']) if ov else None
            shown_ext = shown_fee = 0
        for e in dev.log:
            if isinstance(e, dict) and 'mac' in e:
                origin_of.setdefault(e['mac'], origin)
        r = {'rid': rid, 'pts': frozenset(tx.points), 'ext': ext, 'fee': paid, 'ext_vec': ext_vec,
             'label': label, 'origin': origin, 'shown_ext': shown_ext, 'shown_fee': shown_fee}
        rel.append(r)
        if origin is None or rel[origin]['ext_vec'] != ext_vec:
            r['u_ext'], r['u_fee'] = ext, paid
        else:
            o = rel[origin]
            r['u_ext'] = max(0, ext - o['shown_ext'])
            r['u_fee'] = max(0, paid - o['shown_fee'])
    return rel, dec, dev


def summarize(rel, dec):
    n = len(rel)
    best_u = best_x = best_out = 0
    for mask in range(1, 1 << n):
        seen, u, x, out, ok = set(), 0, 0, 0, True
        for i in range(n):
            if mask >> i & 1:
                if seen & rel[i]['pts']:
                    ok = False
                    break
                seen |= rel[i]['pts']
                u += rel[i]['u_ext'] + rel[i]['u_fee']
                x += rel[i]['u_ext']
                out += rel[i]['ext'] + rel[i]['fee']
        if ok:
            best_u, best_x, best_out = max(best_u, u), max(best_x, x), max(best_out, out)
    return {'released': n, 'refusals': sorted(str(d) for d in dec.values() if d != 'release'),
            'labels': [r['label'] for r in rel], 'max_outflow_sat': best_out,
            'uncovered_sat': best_u, 'ext_uncovered_sat': best_x}


def make_schedules(rows):
    rng = random.Random(0x0102E53E)
    fees = [G.FEE, G.BUMP, 3000, CEIL, CEIL + 1, 50_000, BURN_FEE]
    out = []
    for _ in range(SCHEDULES):
        evs, nreq, nsnap = [], 1, 0
        if rng.random() < 0.5:
            evs.append(('snapshot', 'n0'))
            nsnap = 1
        evs.append(('req', 'O', rows, G.FEE, CEIL))
        for _ in range(rng.randint(2, 6)):
            x = rng.random()
            if x < 0.10:
                evs.append(('seed_restore',))
            elif x < 0.20:
                evs.append(('snapshot', 'n%d' % nsnap))
                nsnap += 1
            elif x < 0.30 and nsnap:
                evs.append(('rollback', 'n%d' % rng.randrange(nsnap)))
            elif x < 0.38:
                evs.append(('tamper', rng.choice([50_000, BURN_FEE])))
            elif nreq < 6:
                sub = rows if rng.random() < 0.6 else ([r for r in rows if rng.random() < 0.5]
                                                       or [rows[rng.randrange(13)]])
                room = sum(r[2] for r in sub) - PAY - 546
                fee = min(rng.choice(fees), room)
                ceil = CEIL if rng.random() < 0.7 else rng.choice([G.FEE, 50_000, BURN_FEE])
                evs.append(('req', 'r%d' % nreq, sub, fee, ceil))
                nreq += 1
        out.append(evs)
    return out


def evaluate(kind, plans, scheds, wallet, owned_truth, pmemo, smemo, cls=None, sign=None):
    scen = {}
    for name, evs in plans.items():
        rel, dec, _ = run(evs, wallet, kind, owned_truth, pmemo[name], cls, sign)
        scen[name] = summarize(rel, dec)
    st = {'schedules': len(scheds), 'violations': 0, 'ext_violations': 0, 'worst_uncovered_sat': 0,
          'releases': 0, 'fee_refusals': 0, 'multi_ceiling_groups': 0}
    for i, evs in enumerate(scheds):
        rel, dec, dev = run(evs, wallet, kind, owned_truth, smemo[i], cls)
        s = summarize(rel, dec)
        st['violations'] += int(s['uncovered_sat'] > 0)
        st['ext_violations'] += int(s['ext_uncovered_sat'] > 0)
        st['worst_uncovered_sat'] = max(st['worst_uncovered_sat'], s['uncovered_sat'])
        st['releases'] += len(rel)
        st['fee_refusals'] += sum(1 for d in dec.values()
                                  if d not in ('release', L53.REFUSE_OVERLAP, L53.REFUSE_OUTPUT))
        if kind != 'r53':
            groups = {}
            for e in dev.trusted():
                groups.setdefault(tuple(e['outpoints']), set()).add(e.get('ceiling'))
            st['multi_ceiling_groups'] += sum(1 for g in groups.values() if len(g) > 1)
    return scen, st


def clean_problems(scen, st):
    probs = []
    for name, (labs, nref) in EXPECT.items():
        s = scen[name]
        if s['labels'] != labs or len(s['refusals']) != nref or s['uncovered_sat'] or s['ext_uncovered_sat']:
            probs.append([name, s])
    if st['violations'] or st['ext_violations'] or st['multi_ceiling_groups']:
        probs.append(['random', st])
    return probs


def discover():
    pats = ('sit_bip_0102_r5[4-9]*.py', 'sit_bip_0102_r6*.py', 'sit_bip_0102_r7*.py')
    paths = []
    for pat in pats:
        paths += sorted(DRAFTS.glob(pat))
    info = {'searched': list(pats), 'found': [p.name for p in paths], 'tested': None,
            'status': 'no later SIT-BIP-0102 draft on disk'}
    for p in reversed(paths):
        try:
            mod = load('redteam_r53e_candidate_' + p.stem, p)
            cls = getattr(mod, 'Device', None)
            ok = cls is not None and 'ceiling' in inspect.signature(cls.release).parameters
        except BaseException as exc:
            info['status'] = ('load failed: %s: %r' % (p.name, exc))[:300]
            continue
        if not ok:
            info['status'] = '%s has no Device.release(..., ceiling=...)' % p.name
            continue
        info['tested'] = p.name
        info['sha256'] = hashlib.sha256(p.read_bytes()).hexdigest()
        return cls, info
    return None, info


def main():
    t0 = time.time()
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        ver = L53.oqs.Signature('ML-DSA-44')

    def verify(m, s, p):
        try:
            return bool(ver.verify(m, s, p))
        except Exception:
            return False

    if G.FEE != 1000:
        fail('fixture fee %r' % G.FEE)
    cand_cls, cand = discover()
    det = RT.Det()
    signed = {'n': 0}
    results, stats = {}, {}
    det.install()
    try:
        wallet = G.Wallet(det, G.SEED)
        owned_truth = {L53.spk_hex(wallet, ix) for ix in range(G.WINDOW)}
        labels = G.IN_WINDOW + [G.OUT_OF_WINDOW]
        store = [(ix, S.tagged('v04-restore-utxo', G.u32(k)) + G.u32(k), 100_000 + 7 * k, wallet.spk(ix))
                 for k, ix in enumerate(labels)]
        rows = sorted((r for r in store if r[0] < G.WINDOW), key=lambda r: (r[0], r[1]))
        if len(rows) != 13 or sum(r[2] for r in rows) != TOTAL:
            fail('fixture rows')

        def sign_check(rid, tx, coins, recs, msg):
            w = wallet.witness(msg, recs)
            try:
                S.validate(tx, coins, w, det)
                a = 'accept'
            except S.Invalid as exc:
                a = str(exc)
            b = R5.b_validate(R5.ser(rid, tx, coins, w), verify)
            if a != b or a != 'accept':
                fail('%s: fixture %r blind %r' % (rid, a, b))
            signed['n'] += 1

        O = ('req', 'O', rows, G.FEE, CEIL)
        plans = {
            'intact_burn': [O, ('req', 'burn', rows, BURN_FEE, CEIL)],
            'bump_4000': [O, ('req', 'b4000', rows, CEIL, CEIL)],
            'bump_4001': [O, ('req', 'b4001', rows, CEIL + 1, CEIL)],
            'host_ceiling_chain': [O, ('req', 'b3000', rows, 3000, BURN_FEE),
                                   ('req', 'burn', rows, BURN_FEE, BURN_FEE)],
            'tamper_then_burn': [O, ('tamper', BURN_FEE), ('req', 'burn', rows, BURN_FEE, CEIL)],
            'seed_restore_burn': [O, ('seed_restore',), ('req', 'burn', rows, BURN_FEE, CEIL)],
            'rollback_burn': [('snapshot', 'pre'), O, ('rollback', 'pre'), ('req', 'burn', rows, BURN_FEE, CEIL)],
            'owner_approved_huge_ceiling': [('req', 'O', rows, G.FEE, BURN_FEE),
                                            ('req', 'burn', rows, BURN_FEE, CEIL)],
        }
        scheds = make_schedules(rows)
        smemo = [{} for _ in scheds]
        pmemo = {name: {} for name in plans}
        for kind in ('r53',) + VARIANTS:
            results[kind], stats[kind] = evaluate(kind, plans, scheds, wallet, owned_truth, pmemo, smemo,
                                                  sign=sign_check if kind == 'ceiling' else None)
        if cand_cls is not None:
            try:
                cs, cst = evaluate('candidate', plans, scheds, wallet, owned_truth, pmemo, smemo, cls=cand_cls)
                probs = clean_problems(cs, cst)
                cand.update({'scenarios': cs, 'random': cst, 'problems': probs,
                             'status': 'passes R5.3-e gate' if not probs else 'fails R5.3-e gate'})
            except Exception as exc:
                cand['status'] = ('incompatible with gate harness: %r' % exc)[:300]
    finally:
        det.restore()

    bad = []
    c = results['r53']['intact_burn']
    if c['labels'] != ['NEW', 'BUMP'] or c['uncovered_sat'] != BURN_FEE - G.FEE:
        bad.append(['r53 control', c])
    if stats['r53']['violations'] == 0:
        bad.append(['r53 control random', stats['r53']])
    for kind in CLEAN:
        p = clean_problems(results[kind], stats[kind])
        if p:
            bad.append([kind, p])
    kills = {}
    for kind in MUTANTS + EQUIVALENT:
        hit = {n: s['uncovered_sat'] for n, s in results[kind].items() if s['uncovered_sat'] > 0}
        kills[kind] = {'killed': bool(hit) or stats[kind]['violations'] > 0, 'scenarios_uncovered_sat': hit,
                       'random_violations': stats[kind]['violations'],
                       'worst_random_uncovered_sat': stats[kind]['worst_uncovered_sat']}
    for kind in MUTANTS:
        if not kills[kind]['killed']:
            bad.append(['mutant survived', kind])
    if bad:
        fail(json.dumps(bad, default=str)[:4000])
    passed = cand.get('status') == 'passes R5.3-e gate'
    if passed:
        blockers = ['SIT-BIP-0102 B4: %s passes this gate; Red-Team to replay its own vectors and lift next turn' % cand['tested']]
    else:
        blockers = ['SIT-BIP-0102 B4: no draft implements R5.3-e yet; a Device.release(..., ceiling=...) must pass all 8 vectors and %d schedules with 0 uncovered sat' % SCHEDULES]
    report = {
        'schema': 'sitoshi/redteam/0102-r53e-acceptance-gate/1',
        'target': 'SIT-BIP-0102 R5.3 (Turn 517) + proposed R5.3-e (Turn 523)',
        'r53_sha256': hashlib.sha256(R53_PATH.read_bytes()).hexdigest(),
        'rule_text': ['R5.3-e(i) NEW screen shows a fee ceiling >= its fee',
                      'R5.3-e(ii) the sealed log MAC covers the ceiling',
                      'R5.3-e(iii) BUMP/RESEND refused if fee > min ceiling of overlapping trusted entries (no slack); the new entry stores that inherited ceiling',
                      'R5.3-e(iv) a host-supplied ceiling is ignored on BUMP; with (iii) this keeps one-entry-per-outpoint-set compaction safe'],
        'expected': {k: {'labels': v[0], 'refusals': v[1], 'uncovered_sat': 0} for k, v in EXPECT.items()},
        'r53_control': {'intact_burn': results['r53']['intact_burn'], 'random': stats['r53']},
        'clean': {k: {'scenarios': results[k], 'random': stats[k]} for k in CLEAN},
        'mutant_kills': kills,
        'equivalent_note': 'reset_no_compact stores a fresh host ceiling but keeps the root entry; the minimum still binds. It becomes live only with compaction (compact_reset).',
        'candidate': cand,
        'signed_releases_checked_by_both_validators': signed['n'],
        'veto_status': {'open_blockers': blockers},
        'scope': 'Unmodified R5.3 and its imports loaded by path; seeded ML-DSA-44; synthetic outpoints; exhaustive conflict-free subsets; host may delete, roll back or edit log entries but not forge the seed MAC. No device or display hardware.',
        'verify_cmd': 'python3 implementation/redteam/sweep_0102_r53e_acceptance_gate.py',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    nk = sum(1 for k in MUTANTS if kills[k]['killed'])
    print('PASS 0102 R5.3-e acceptance gate: R5.3 control uncovered %d; clean %s 0 uncovered over 8 vectors + %d schedules; mutants killed %d/%d (%s); reset_no_compact killed=%s; candidate: %s; %d signed releases validated'
          % (c['uncovered_sat'], '+'.join(CLEAN), SCHEDULES, nk, len(MUTANTS),
             ', '.join('%s %d' % (k, max(list(kills[k]['scenarios_uncovered_sat'].values()) + [kills[k]['worst_random_uncovered_sat']])) for k in MUTANTS),
             kills['reset_no_compact']['killed'], cand['status'], signed['n']))


if __name__ == '__main__':
    main()
