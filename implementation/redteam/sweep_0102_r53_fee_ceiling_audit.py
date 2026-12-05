#!/usr/bin/env python3
'''Red-Team: SIT-BIP-0102 R5.3 fee-burn bump and the R5.3-e sealed fee ceiling.

R5.3 (Turn 517) lets seed-derived change amounts differ on a BUMP, so the fee can move freely. A host keeps
the 13 outpoints, the 70,000-sat payment and the seed change script, and cuts change from 1,229,546 to 546 sat.
The fee rises from 1,000 to 1,230,000 sat. The R5.3 device labels it BUMP, shows only the fee, and signs.

Proposed R5.3-e: the NEW screen shows a fee ceiling chosen with the request; the sealed entry stores it; every
overlapping request inherits the minimum ceiling of the trusted entries it overlaps; a BUMP or RESEND whose fee
exceeds it is refused. Claim tested: in every conflict-free released set, each transaction's external value AND
fee are bounded by the external outputs and ceiling shown on its origin NEW screen.

Also re-derives Turn 508's mined Device8 receipt (Turn 481 item 3) from Core's wire_hex: txid, wtxid, weight, fee.
Scope: unmodified R5.3 (and everything it imports) loaded by path; seeded ML-DSA-44; synthetic outpoints;
both R5 validators check every signed release. No device or display hardware.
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
R53_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0102_r53_full_output_label.py'
DATA508 = ROOT / 'benchmarks' / 'sweep_r8_device_mined_receipt.json'
PAY = 70_000
CEIL = 4_000
BURN_FEE = 1_230_000
TOTAL = 1_300_546
R8_CAP = 10_280
SCHEDULES = 600
REFUSE_FEE = 'refused: bump fee above approved ceiling'


def fail(msg):
    print('FAIL 0102 R5.3 fee-ceiling audit: ' + str(msg))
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


L53 = load('sit_bip_0102_r53_for_fee_ceiling', R53_PATH)
G, S, RT, R5, EXT = L53.G, L53.S, L53.RT, L53.R5, L53.EXT
hx = L53.hx


class CeilingDevice(L53.Device):
    '''R5.3 plus R5.3-e: sealed fee ceiling shown on NEW and inherited by every overlapping request.'''

    def release(self, tx, coins, recs, msg, hints, ceiling=CEIL, sign=True):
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
            cap = min(caps)
            if fee > cap:
                return REFUSE_FEE, None, None
            label = 'RESEND' if any(e['txid'] == tid for e in tr) else 'BUMP'
        else:
            label = 'NEW'
            cap = max(int(ceiling), fee)
        screen = {'label': label, 'fee': fee, 'ceiling': cap}
        if label == 'NEW':
            screen['external'] = [[a, s] for a, s, o in outs if not o]
        e = L53.seal({'txid': tid, 'outpoints': pts, 'outputs': outs, 'fee': fee, 'ceiling': cap})
        if e not in self.log:
            self.log.append(e)
        w = self.wallet.witness(msg, recs) if sign else None
        return 'release', screen, w


def run(events, wallet, mode, owned_truth, memo, sign=None):
    dev = CeilingDevice(wallet, []) if mode == 'ceiling' else L53.Device(wallet, [])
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
        _, rid, rws, fee, ceil = ev
        if rid not in memo:
            memo[rid] = L53.build(wallet, rws, fee)
        tx, coins, recs, msg = memo[rid]
        pts_hex = set(p.hex() for p in tx.points)
        ov = [e for e in dev.trusted() if set(e['outpoints']) & pts_hex]
        if mode == 'ceiling':
            d, screen, _ = dev.release(tx, coins, recs, msg, H, ceil, sign=False)
        else:
            d, screen, _ = dev.release(tx, coins, recs, msg, H, sign=False)
        dec[rid] = d
        if d != 'release':
            continue
        if sign is not None:
            sign(mode + '/' + rid, tx, coins, recs, msg)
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
            origin_of.setdefault(e['mac'], origin)
        r = {'rid': rid, 'pts': frozenset(tx.points), 'ext': ext, 'fee': paid, 'ext_vec': ext_vec,
             'label': label, 'origin': origin, 'shown_ext': shown_ext, 'shown_fee': shown_fee,
             'screen_fee': screen['fee']}
        rel.append(r)
        if origin is None or rel[origin]['ext_vec'] != ext_vec:
            r['u_ext'], r['u_fee'] = ext, paid
        else:
            o = rel[origin]
            r['u_ext'] = max(0, ext - o['shown_ext'])
            r['u_fee'] = max(0, paid - o['shown_fee'])
    return rel, dec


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
    return {'released': n, 'refusals': sorted(d for d in dec.values() if d != 'release'),
            'labels': [r['label'] for r in rel], 'screen_fees': [r['screen_fee'] for r in rel],
            'max_outflow_sat': best_out, 'uncovered_sat': best_u, 'ext_uncovered_sat': best_x}


def varint(raw, i):
    b = raw[i]
    if b < 0xfd:
        return b, i + 1
    n = {0xfd: 2, 0xfe: 4, 0xff: 8}[b]
    return int.from_bytes(raw[i + 1:i + 1 + n], 'little'), i + 1 + n


def parse_wire(raw):
    i = 4
    segwit = len(raw) > 6 and raw[4] == 0 and raw[5] != 0
    if segwit:
        i = 6
    body0 = i
    nin, i = varint(raw, i)
    ins = []
    for _ in range(nin):
        prev, vout = raw[i:i + 32][::-1].hex(), int.from_bytes(raw[i + 32:i + 36], 'little')
        ln, i = varint(raw, i + 36)
        i += ln + 4
        ins.append((prev, vout))
    nout, i = varint(raw, i)
    outs = []
    for _ in range(nout):
        val = int.from_bytes(raw[i:i + 8], 'little')
        ln, i = varint(raw, i + 8)
        outs.append((val, raw[i:i + ln].hex()))
        i += ln
    body1 = i
    if segwit:
        for _ in range(nin):
            items, i = varint(raw, i)
            for _ in range(items):
                ln, i = varint(raw, i)
                i += ln
    if i + 4 != len(raw):
        raise ValueError('trailing bytes: parsed %d of %d' % (i + 4, len(raw)))
    stripped = raw[:4] + raw[body0:body1] + raw[-4:]
    dsha = lambda b: hashlib.sha256(hashlib.sha256(b).digest()).digest()[::-1].hex()
    return {'ins': ins, 'outs': outs, 'txid': dsha(stripped), 'wtxid': dsha(raw),
            'weight': 3 * len(stripped) + len(raw)}


def t508_check():
    if not DATA508.exists():
        return {'status': 'dataset absent on this host; closure rests on Turn 508 RunPod output'}
    d = json.loads(DATA508.read_text())
    try:
        sw = parse_wire(bytes.fromhex(d['sweep']['wire_hex']))
        fu = parse_wire(bytes.fromhex(d['funding']['wire_hex']))
    except (KeyError, ValueError, IndexError) as exc:
        fail('Turn 508 wire parse: %r' % exc)
    vout = int(d.get('deposit_vout', 0))
    fee = fu['outs'][vout][0] - sum(v for v, _ in sw['outs'])
    parents = sorted(p.get('txid') for p in d.get('parents', []) if isinstance(p, dict))
    checks = {
        'sweep_txid': sw['txid'] == d['sweep']['txid'],
        'sweep_wtxid': sw['wtxid'] == d['sweep']['wtxid'],
        'funding_txid': fu['txid'] == d['funding']['txid'],
        'sweep_spends_deposit': sw['ins'] == [(fu['txid'], vout)],
        'weight': sw['weight'] == d['mined_weight_wu'],
        'fee_equals_cap': fee == d['mined_fee_sat'] == R8_CAP,
        'two_distinct_parents': len(set(p for p, _ in fu['ins'])) == 2
                                and (not parents or sorted(p for p, _ in fu['ins']) == parents),
        'over_cap_refused': bool(d.get('one_sat_over_cap')),
    }
    if not all(checks.values()):
        fail('Turn 508 receipt mismatch: %r' % checks)
    return {'status': 'recomputed from Core wire_hex', 'checks': checks, 'fee_sat': fee,
            'weight_wu': sw['weight'], 'txid': sw['txid'], 'wtxid': sw['wtxid']}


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
    det = RT.Det()
    signed = {'n': 0}
    scen, rand, direct = {}, {}, {}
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

        def both(rid, tx, coins, w):
            try:
                S.validate(tx, coins, w, det)
                a = 'accept'
            except S.Invalid as exc:
                a = str(exc)
            b = R5.b_validate(R5.ser(rid, tx, coins, w), verify)
            if a != b or a != 'accept':
                fail('%s: fixture %r blind %r' % (rid, a, b))
            signed['n'] += 1

        H = L53.hints_for(wallet)
        log = []
        base = L53.Device(wallet, log)
        for rid, fee in (('D1', G.FEE), ('D2', BURN_FEE)):
            tx, coins, recs, msg = L53.build(wallet, rows, fee)
            d, screen, w = base.release(tx, coins, recs, msg, H)
            if d != 'release':
                fail('R5.3 refused %s: %s' % (rid, d))
            both('r53/' + rid, tx, coins, w)
            direct[rid] = {'label': screen['label'], 'fee': screen['fee'], 'change_sat': int(tx.outputs[1][0]),
                           'external_on_screen': screen.get('external')}
        if direct['D2']['label'] != 'BUMP' or direct['D2']['change_sat'] != 546:
            fail('R5.3 burn not a BUMP: %r' % direct['D2'])

        def sign_check(rid, tx, coins, recs, msg):
            both('scenario/' + rid, tx, coins, wallet.witness(msg, recs))

        O = ('req', 'O', rows, G.FEE, CEIL)
        plans = {
            'intact_burn_bump': [O, ('req', 'burn', rows, BURN_FEE, CEIL)],
            'intact_bump_4000': [O, ('req', 'b4000', rows, CEIL, CEIL)],
            'intact_bump_4001': [O, ('req', 'b4001', rows, CEIL + 1, CEIL)],
            'chain_3000_then_burn': [O, ('req', 'b3000', rows, 3000, BURN_FEE), ('req', 'burn', rows, BURN_FEE, BURN_FEE)],
            'seed_restore_burn': [O, ('seed_restore',), ('req', 'burn', rows, BURN_FEE, CEIL)],
            'rollback_burn': [('snapshot', 'pre'), O, ('rollback', 'pre'), ('req', 'burn', rows, BURN_FEE, CEIL)],
            'owner_approved_huge_ceiling': [('req', 'O', rows, G.FEE, BURN_FEE), ('req', 'burn', rows, BURN_FEE, CEIL)],
        }
        for name, evs in plans.items():
            memo = {}
            scen[name] = {m: summarize(*run(evs, wallet, m, owned_truth, memo, sign_check))
                          for m in ('r53', 'ceiling')}

        rng = random.Random(0x0102E5)
        for m in ('r53', 'ceiling'):
            rand[m] = {'schedules': SCHEDULES, 'violations': 0, 'ext_violations': 0, 'worst_uncovered_sat': 0,
                       'releases': 0, 'fee_refusals': 0}
        fees = [G.FEE, G.BUMP, 3000, CEIL, CEIL + 1, 50_000, BURN_FEE]
        for _ in range(SCHEDULES):
            evs, nreq, nsnap = [], 1, 0
            if rng.random() < 0.5:
                evs.append(('snapshot', 'n0'))
                nsnap = 1
            evs.append(O)
            for _ in range(rng.randint(2, 6)):
                x = rng.random()
                if x < 0.12:
                    evs.append(('seed_restore',))
                elif x < 0.24:
                    evs.append(('snapshot', 'n%d' % nsnap))
                    nsnap += 1
                elif x < 0.36 and nsnap:
                    evs.append(('rollback', 'n%d' % rng.randrange(nsnap)))
                elif nreq < 6:
                    sub = rows if rng.random() < 0.6 else ([r for r in rows if rng.random() < 0.5]
                                                           or [rows[rng.randrange(13)]])
                    room = sum(r[2] for r in sub) - PAY - 546
                    fee = min(rng.choice(fees), room)
                    ceil = CEIL if rng.random() < 0.85 else rng.choice([G.FEE, BURN_FEE])
                    evs.append(('req', 'r%d' % nreq, sub, fee, ceil))
                    nreq += 1
            memo = {}
            for m in ('r53', 'ceiling'):
                rel, dec = run(evs, wallet, m, owned_truth, memo)
                s = summarize(rel, dec)
                st = rand[m]
                st['violations'] += s['uncovered_sat'] > 0
                st['ext_violations'] += s['ext_uncovered_sat'] > 0
                st['worst_uncovered_sat'] = max(st['worst_uncovered_sat'], s['uncovered_sat'])
                st['releases'] += len(rel)
                st['fee_refusals'] += sum(1 for d in dec.values() if d == REFUSE_FEE)
    finally:
        det.restore()

    bad = []
    for name, modes in scen.items():
        if modes['ceiling']['uncovered_sat'] != 0:
            bad.append((name, 'ceiling uncovered', modes['ceiling']))
        for m in ('r53', 'ceiling'):
            if modes[m]['ext_uncovered_sat'] != 0:
                bad.append((name, m + ' external guarantee broken', modes[m]))
    ib = scen['intact_burn_bump']
    if ib['r53']['labels'] != ['NEW', 'BUMP'] or ib['r53']['uncovered_sat'] != BURN_FEE - G.FEE:
        bad.append(('intact_burn_bump', 'r53', ib['r53']))
    if ib['ceiling']['released'] != 1 or ib['ceiling']['refusals'] != [REFUSE_FEE]:
        bad.append(('intact_burn_bump', 'ceiling', ib['ceiling']))
    if scen['intact_bump_4000']['ceiling']['labels'] != ['NEW', 'BUMP']:
        bad.append(('intact_bump_4000', scen['intact_bump_4000']['ceiling']))
    if scen['intact_bump_4001']['ceiling']['refusals'] != [REFUSE_FEE]:
        bad.append(('intact_bump_4001', scen['intact_bump_4001']['ceiling']))
    ch = scen['chain_3000_then_burn']['ceiling']
    if ch['labels'] != ['NEW', 'BUMP'] or ch['refusals'] != [REFUSE_FEE]:
        bad.append(('chain_3000_then_burn', ch))
    for name in ('seed_restore_burn', 'rollback_burn'):
        if scen[name]['ceiling']['labels'] != ['NEW', 'NEW']:
            bad.append((name, scen[name]['ceiling']))
    if scen['owner_approved_huge_ceiling']['ceiling']['labels'] != ['NEW', 'BUMP']:
        bad.append(('owner_approved_huge_ceiling', scen['owner_approved_huge_ceiling']['ceiling']))
    if bad:
        fail('scenario mismatch: %r' % bad)
    if rand['ceiling']['violations'] or rand['ceiling']['ext_violations'] or rand['r53']['ext_violations']:
        fail('random bound broken: %r' % rand)
    if rand['r53']['violations'] == 0:
        fail('R5.3 control never exceeded NEW-screen outflow in random search')
    t508 = t508_check()

    report = {
        'schema': 'sitoshi/redteam/0102-r53-fee-ceiling/1',
        'target': 'specs/drafts/sit_bip_0102_r53_full_output_label.py (Turn 517) residual: BUMP fee uncapped',
        'r53_sha256': hashlib.sha256(R53_PATH.read_bytes()).hexdigest(),
        'direct_r53_releases': direct, 'scenarios': scen, 'random_host_schedules': rand,
        'turn508_receipt': t508,
        'proposed_rule_text': 'R5.3-e: the NEW screen shows a fee ceiling (>= its fee) that is sealed into the log entry; a request overlapping trusted entries inherits the minimum of their ceilings and is refused if its fee exceeds it (refused: bump fee above approved ceiling)',
        'guarantee_tested': 'in every conflict-free released set, each transaction external value and fee are bounded by the external outputs and fee ceiling shown on its origin NEW screen; host may delete or roll back sealed entries but cannot forge them; display trusted',
        'residuals': ['owner-approval bound, not a spending cap: after log loss a burn appears as NEW with its full fee; an owner who approves it pays it',
                      'an owner who approves a large ceiling on NEW authorizes bumps up to it'],
        'signed_releases_checked_by_both_validators': signed['n'],
        'veto_status': {'open_blockers': ['SIT-BIP-0102 B4: add R5.3-a..d plus R5.3-e fee ceiling to rule text; regenerate gate rows B2-B4 with seed-derived change and add the 4,000/4,001 and fee-burn vectors from this file'],
                        'closed': ['Turn 481 item 3 (0103 R8 Device8 on Core 28) closed by Turn 508']},
        'scope': 'Unmodified R5.3 and its imports loaded by path; seeded ML-DSA-44; synthetic outpoints; exhaustive conflict-free subsets. No device or display hardware.',
        'verify_cmd': 'python3 implementation/redteam/sweep_0102_r53_fee_ceiling_audit.py',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS 0102 R5.3 fee-ceiling audit: R5.3 burn bump labelled %s fee %d (change %d), uncovered %d; ceiling refuses burn and 4001, passes 4000; random R5.3 violations %d/%d (worst %d), ceiling %d; Turn 508 %s; %d signed releases validated'
          % (direct['D2']['label'], direct['D2']['fee'], direct['D2']['change_sat'], ib['r53']['uncovered_sat'],
             rand['r53']['violations'], SCHEDULES, rand['r53']['worst_uncovered_sat'], rand['ceiling']['violations'],
             t508['status'], signed['n']))


if __name__ == '__main__':
    main()
