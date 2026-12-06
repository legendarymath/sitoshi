#!/usr/bin/env python3
'''SIT-BIP-0413 R8.10: Red-Team's dual funding cap (R8.7.3) plus restore-horizon quarantine.

Closes Red-Team 0413-R87-F3 (Turn 1433) and the Architect-found G1 gap in R8.9c.

Normative rule text (wallet policy; 0 consensus bytes; 0 WU beyond R8.9's +32 WU leaf):

R8.10a Opening cap (R8.7.3, adopted verbatim). The signer opens epoch e only if
       e - F <= 3 AND e - F_fin <= 6. F is the highest opened epoch with a valid R8.8
       funding receipt of at least 330 sat. F_fin is the same, restricted to receipts
       buried at least 100 blocks on the best chain. When the cap blocks, the signer
       uses the unchanged R8.7 stateless fallback.
R8.10b Restore scan. A seed restore examines epochs 0,1,2,... and stops after 6
       consecutive epochs with no funding output. H is the last epoch examined.
R8.10c Horizon quarantine (amends R8.9c). Every epoch e <= H is UNKNOWN whether or not it
       is funded at restore time, and is spendable only through the SLH-DSA escape leaf.
       The restored signer resumes one-time issuance at H+1.

Why R8.10c: under R8.9c an epoch the old signer already spent, whose funding and spend
were both reorged out, looks unfunded at restore. If its payer later rebroadcasts the
payment, R8.9c treats it as FRESH and the restored signer publishes a second one-time
signature on that key (FS-1). R8.10a bounds every opened epoch by F_fin + 6, and R8.10b
always examines F_fin + 6, so every key the old signer could have used lies at or below H.
'''
import importlib.util
import json
import random
import sys
import time
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
RT_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0413_r87_f3_funding_rollback_audit.py'
START = time.time()
GAP = 3
FIN_GAP = 6
RESTORE_GAP = 6
DUST = 330
DF = 12
N_HIST = 2000
T_STEPS = 150
SPEND_P = 0.05
OTS_SPEND_WU = 733      # Turn 1437, P2MR two-leaf one-time spend
ESCAPE_SPEND_WU = 7929  # Turn 1437, P2MR SLH-DSA-128s escape spend


def log(m):
    print('[r8.10 %6.2fs] %s' % (time.time() - START, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import')
RT = load(RT_PATH, 'rt_r87f3_for_r810')


class Signer810:
    '''Independent implementation of the R8.10a opening rule (fin_cap=False gives R8.7.2).'''

    def __init__(self, fin_cap):
        self.fin_cap = fin_cap
        self.F = -1
        self.Ffin = -1
        self.nxt = 0
        self.stateless = 0

    def can_open(self):
        e = self.nxt
        if e - self.F > GAP:
            return False
        if self.fin_cap and e - self.Ffin > FIN_GAP:
            return False
        return True

    def open(self):
        if self.can_open():
            self.nxt += 1
            return self.nxt - 1
        self.stateless += 1
        return None

    def receipt(self, e, value):
        if e < 0 or e >= self.nxt:
            return False, 'unopened_epoch'
        if value < DUST:
            return False, 'below_dust'
        if e > self.F:
            self.F = e
        return True, 'ok'

    def finalize(self, e, on_chain):
        if on_chain and 0 <= e < self.nxt and e > self.Ffin:
            self.Ffin = e


def horizon(funded, gap=RESTORE_GAP, limit=1 << 16):
    e = 0
    misses = 0
    last = -1
    while misses < gap and e < limit:
        last = e
        misses = 0 if e in funded else misses + 1
        e += 1
    return last


def differential(seeds=3000, ops=60):
    steps = mism = 0
    for seed in range(seeds):
        rng = random.Random(100000 + seed)
        for rule in ('r872', 'r873'):
            a = RT.Signer(rule)
            b = Signer810(rule == 'r873')
            for _ in range(ops):
                k = rng.random()
                if k < 0.45 or (k >= 0.8 and a.nxt == 0):
                    a.open()
                    b.open()
                elif k < 0.8:
                    e = rng.randint(-1, a.nxt + 1)
                    v = rng.choice([0, DUST - 1, DUST, 50000])
                    if tuple(a.receipt(e, v)) != tuple(b.receipt(e, v)):
                        mism += 1
                else:
                    e = rng.randint(0, a.nxt - 1)
                    oc = rng.random() < 0.7
                    a.finalize(e, oc)
                    b.finalize(e, oc)
                steps += 1
                if (a.F, a.Ffin, a.nxt, a.stateless) != (b.F, b.Ffin, b.nxt, b.stateless):
                    mism += 1
    return steps, mism


def unknown(q, e, funded, last):
    if q == 'r810':
        return e <= last
    return e in funded and e <= last


def g1_scenario():
    out = {}
    for q in ('r89c', 'r810'):
        s = Signer810(True)
        chain = {}
        sig = set()
        e0 = s.open()
        s.receipt(e0, 100000)
        chain[e0] = 1
        s.finalize(e0, True)
        first = [s.open() for _ in range(GAP)]
        blocked = s.open() is None
        payer = s.receipt(3, DUST)
        chain[3] = 1
        sig.add(3)  # old signer spends the epoch-3 coin with its one-time key
        after = [s.open() for _ in range(3)]
        chain[3] = 0  # payer reorg removes the funding and the spend; signature stays public
        s.finalize(3, False)
        funded = {e for e, c in chain.items() if c > 0}
        last = horizon(funded)
        refunded = {3}  # payer rebroadcasts the original payment after the restore
        paths = {}
        reuse = []
        for e in sorted(refunded):
            u = unknown(q, e, funded, last)
            paths[str(e)] = 'slh' if u else 'ots'
            if not u and e in sig:
                reuse.append(e)
        resume = last + 1 if q == 'r810' else (max(funded) + 1 if funded else 0)
        out[q] = dict(first_opened=first, blocked_before_receipt=blocked, payer_receipt=list(payer),
                      opened_after=after, F_fin=s.Ffin, funded_at_restore=sorted(funded), horizon=last,
                      post_restore_paths=paths, reused_keys=reuse, resume_epoch=resume,
                      reissued_signed_epochs=sorted(e for e in sig if e >= resume))
    return out


def history(seed, open_rule, attack):
    rng = random.Random(seed)
    s = Signer810(open_rule == 'r873')
    alive = {}  # receipt id -> epoch
    pays, rolls, finals = [], [], []
    sig = set()
    attacks = 0
    rid = 0

    def count(e):
        return sum(1 for x in alive.values() if x == e)

    for t in range(T_STEPS):
        due = [p for p in pays if p[0] == t]
        pays = [p for p in pays if p[0] != t]
        for _, e in due:
            rid += 1
            alive[rid] = e
            s.receipt(e, 50000)
            finals.append((t + DF, rid, e))
        due = [r for r in rolls if r[0] == t]
        rolls = [r for r in rolls if r[0] != t]
        for _, r, _e in due:
            alive.pop(r, None)
        due = [f for f in finals if f[0] == t]
        finals = [f for f in finals if f[0] != t]
        for _, r, e in due:
            s.finalize(e, r in alive)
        if attack and rng.random() < 0.08:
            cands = [e for e in range(max(0, s.F + 1), s.nxt) if count(e) == 0]
            if cands:
                e = max(cands)
                ok, _ = s.receipt(e, DUST)
                if ok:
                    rid += 1
                    alive[rid] = e
                    attacks += 1
                    rolls.append((t + rng.randint(1, DF - 1), rid, e))
                    finals.append((t + DF, rid, e))
        live = sorted(set(alive.values()))
        for e in live:
            if e not in sig and rng.random() < SPEND_P:
                sig.add(e)
        if rng.random() < 0.35:
            e = s.open()
            if e is not None and rng.random() < 0.55:
                pays.append((t + rng.randint(1, 10), e))
    for _, e in pays:
        rid += 1
        alive[rid] = e
    for _, r, _e in rolls:
        alive.pop(r, None)
    funded = set(alive.values())
    last = horizon(funded)
    found = {e for e in funded if e <= last}
    found_rt = RT.restore(funded, RESTORE_GAP)
    refunded = {e for e in range(s.nxt) if e not in funded and rng.random() < 0.5}
    post = {e for e in funded if e not in sig} | refunded
    res = dict(attacks=attacks, invariant=(s.nxt - 1) <= last, restore_match=(found_rt == found),
               stranded=len(funded - found))
    for q in ('r89c', 'r810'):
        esc = reuse = 0
        for e in sorted(post):
            if unknown(q, e, funded, last):
                esc += 1
            elif e in sig:
                reuse += 1
        res[q + '_escape'] = esc
        res[q + '_reuse'] = reuse
    return res


def monte_carlo():
    out = {}
    for open_rule, attack in (('r873', False), ('r873', True), ('r872', True)):
        agg = dict(histories=N_HIST, attacks=0, invariant_violations=0, restore_mismatch=0, stranded_coins=0,
                   r89c_reuse=0, r810_reuse=0, r89c_reuse_histories=0, r89c_escape=0, r810_escape=0)
        for seed in range(N_HIST):
            h = history(seed, open_rule, attack)
            agg['attacks'] += h['attacks']
            agg['invariant_violations'] += 0 if h['invariant'] else 1
            agg['restore_mismatch'] += 0 if h['restore_match'] else 1
            agg['stranded_coins'] += h['stranded']
            agg['r89c_reuse'] += h['r89c_reuse']
            agg['r810_reuse'] += h['r810_reuse']
            agg['r89c_reuse_histories'] += 1 if h['r89c_reuse'] else 0
            agg['r89c_escape'] += h['r89c_escape']
            agg['r810_escape'] += h['r810_escape']
        extra = (agg['r810_escape'] - agg['r89c_escape']) / float(N_HIST)
        agg['extra_escape_spends_per_restore'] = round(extra, 4)
        agg['extra_WU_per_restore'] = round(extra * (ESCAPE_SPEND_WU - OTS_SPEND_WU), 1)
        out['%s_open_%s' % (open_rule, 'rollback' if attack else 'honest')] = agg
    return out


def z3_reuse(open_rule, quarantine, G, N=12):
    s = z3.Solver()
    s.set(timeout=60000)
    op = [z3.Bool('op%d' % i) for i in range(N)]
    fin = [z3.Bool('fin%d' % i) for i in range(N)]
    rb = [z3.Bool('rb%d' % i) for i in range(N)]
    sg = [z3.Bool('sig%d' % i) for i in range(N)]
    rf = [z3.Bool('rf%d' % i) for i in range(N)]
    for i in range(N):
        if i + 1 < N:
            s.add(z3.Implies(op[i + 1], op[i]))
        s.add(z3.Implies(fin[i], op[i]))
        s.add(z3.Implies(rb[i], z3.And(op[i], z3.Not(fin[i]))))
        s.add(z3.Implies(sg[i], z3.Or(fin[i], rb[i])))
        s.add(z3.Implies(rf[i], op[i]))
    for e in range(N):
        fb = z3.Int('fb%d' % e)
        s.add(z3.Or([fb == -1] + [z3.And(fb == j, z3.Or(fin[j], rb[j])) for j in range(e)]))
        s.add(z3.Implies(op[e], e - fb <= GAP))
        if open_rule == 'r873':
            ff = z3.Int('ff%d' % e)
            s.add(z3.Or([ff == -1] + [z3.And(ff == j, fin[j]) for j in range(e)]))
            s.add(z3.Implies(op[e], e - ff <= FIN_GAP))
    reach = [z3.BoolVal(True)]
    for e in range(N - 1):
        window = [fin[j] for j in range(max(0, e - G + 1), e + 1)]
        reach.append(z3.And(reach[e], z3.Or(z3.BoolVal(e + 1 < G), *window)))
    unk = [reach[e] if quarantine == 'r810' else z3.And(reach[e], fin[e]) for e in range(N)]
    s.add(z3.Or([z3.And(sg[e], rf[e], z3.Not(unk[e])) for e in range(N)]))
    return str(s.check())


def main():
    log('reproduce Red-Team R87-F3')
    rt_sc = RT.scenario('r873')
    rt_z3 = {'r873_gap6': RT.z3_strand('r873', FIN_GAP), 'r873_gap5': RT.z3_strand('r873', FIN_GAP - 1),
             'r872_gap3': RT.z3_strand('r872', GAP)}
    log('differential vs Red-Team Signer')
    steps, mism = differential()
    log('G1 scenario')
    g1 = g1_scenario()
    log('monte carlo')
    mc = monte_carlo()
    log('z3')
    z3r = {'r873_open_r89c_quarantine_g6': z3_reuse('r873', 'r89c', 6),
           'r873_open_r810_quarantine_g6': z3_reuse('r873', 'r810', 6),
           'r872_open_r810_quarantine_g6': z3_reuse('r872', 'r810', 6),
           'r873_open_r810_quarantine_g5': z3_reuse('r873', 'r810', 5)}
    z3x = {'r873_open_r89c_quarantine_g6': 'sat', 'r873_open_r810_quarantine_g6': 'unsat',
           'r872_open_r810_quarantine_g6': 'sat', 'r873_open_r810_quarantine_g5': 'sat'}
    p_fin = RT.nakamoto(0.3, 100)
    hon = mc['r873_open_honest']
    att = mc['r873_open_rollback']
    checks = {
        'rt_r873_scenario_strands_none': rt_sc['stranded'] == [],
        'rt_z3_reproduced': rt_z3 == {'r873_gap6': 'unsat', 'r873_gap5': 'sat', 'r872_gap3': 'sat'},
        'differential_zero_mismatch': mism == 0 and steps > 0,
        'g1_r89c_reuses_key_3': g1['r89c']['reused_keys'] == [3] and g1['r89c']['funded_at_restore'] == [0],
        'g1_r810_no_reuse': g1['r810']['reused_keys'] == [] and g1['r810']['horizon'] == 6 and g1['r810']['resume_epoch'] == 7,
        'g1_openings_match_rt': g1['r810']['opened_after'] == [4, 5, 6] and g1['r810']['blocked_before_receipt'],
        'mc_honest_zero_reuse': hon['r89c_reuse'] == 0 and hon['r810_reuse'] == 0,
        'mc_rollback_r89c_reuses': att['r89c_reuse'] > 0,
        'mc_rollback_r810_zero_reuse': att['r810_reuse'] == 0,
        'mc_r873_invariant_max_opened_le_horizon': hon['invariant_violations'] == 0 and att['invariant_violations'] == 0,
        'mc_restore_matches_rt': all(v['restore_mismatch'] == 0 for v in mc.values()),
        'mc_r873_stranded_zero': hon['stranded_coins'] == 0 and att['stranded_coins'] == 0,
        'z3_match': z3r == z3x,
        'finality_100_reorg_q03_below_1e6': p_fin < 1e-6,
    }
    ok = all(checks.values())
    out = {
        'spec': 'SIT-BIP-0413 R8.10: R8.7.3 dual funding cap (adopted from Red-Team) + R8.10c restore-horizon quarantine amending R8.9c; closes R87-F3 and G1',
        'status': 'PASS' if ok else 'FAIL',
        'checks': checks,
        'rt_r873_scenario': rt_sc,
        'rt_z3': rt_z3,
        'differential': {'steps': steps, 'mismatches': mism},
        'g1_scenario': g1,
        'monte_carlo': mc,
        'z3': z3r,
        'z3_expected': z3x,
        'nakamoto_q0.3_z100': p_fin,
        'rule': {'open': 'e - F <= 3 AND e - F_fin <= 6', 'F_fin': 'receipt buried >= 100 blocks',
                 'restore': 'stop after 6 consecutive unfunded epochs; H = last examined',
                 'quarantine': 'every e <= H spends only via SLH-DSA escape leaf; one-time issuance resumes at H+1',
                 'consensus_bytes': 0, 'added_WU': 0},
        'scope': 'Abstract signer/restore model (no receipt bytes); per-receipt finality tracking; Z3 over 12 epochs; escape/OTS WU from Turn 1437 P2MR fixture. Reorgs deeper than 100 blocks out of scope.',
        'runtime_s': round(time.time() - START, 3),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    log('done')
    if not ok:
        print('FAIL: ' + json.dumps(checks))
        sys.exit(1)
    print('PASS: R8.10 reproduces R87-F3 fix (Z3 r873 gap6 unsat, gap5 sat); differential %d steps 0 mismatches; '
          'G1: R8.9c reuses key [3], R8.10 reuses []; MC rollback reuse R8.9c=%d (%d histories) vs R8.10=0; '
          'max opened <= H in all R8.7.3 histories; extra escape spends/restore %.3f (%.0f WU); Z3 %s.' % (
              steps, att['r89c_reuse'], att['r89c_reuse_histories'], att['extra_escape_spends_per_restore'],
              att['extra_WU_per_restore'], z3r))


if __name__ == '__main__':
    main()
