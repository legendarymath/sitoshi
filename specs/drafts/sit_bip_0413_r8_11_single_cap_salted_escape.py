#!/usr/bin/env python3
'''SIT-BIP-0413 R8.11: one finality cap, a 1,024-epoch restore gap, horizon quarantine,
and one salted SLH-DSA escape key per wallet.

Closes Red-Team 0413-R873-F4 (Turn 1438) by adopting its R8.7.4 opening rule verbatim,
keeps the R8.10c restore-horizon quarantine, and removes the per-epoch SLH-DSA keygen that
a 1,024-epoch restore gap would otherwise put on every seed restore.

Normative rule text (wallet policy; 0 consensus bytes):

R8.11a Opening cap (R8.7.4, adopted verbatim; replaces R8.10a). The signer opens epoch e
       only if e - F_fin <= 1024. F_fin is the highest opened epoch whose R8.8 funding
       receipt holds at least 330 sat and is buried at least 100 blocks (a 100..160 header
       receipt under the R8.8 work-sum rule). The unfinalized counter F no longer gates
       opening. When the cap blocks, the signer uses the R8.7 stateless fallback.
R8.11b Restore scan. A seed restore examines epochs 0,1,2,... against confirmed funding
       history (spent or unspent outputs) and stops after 1024 consecutive unfunded
       epochs. H is the last epoch examined.
R8.11c Horizon quarantine (R8.10c, unchanged). Every epoch e <= H spends only through the
       escape leaf. One-time issuance resumes at H+1.
R8.11d Salted shared escape leaf (amends R8.9 rule 1). The wallet derives ONE SLH-DSA-128s
       key from the seed. The escape leaf of epoch e is
         PUSH32 salt_e  OP_DROP  PUSH32 pk_slh  OP_CHECKSIG_SLH   (68 bytes)
       with salt_e = HMAC-SHA256(K_esc, 'SIT0413/S' + be32(e)). A one-time spend reveals
       only the 32-byte escape leaf hash, which differs per epoch, so one-time spends stay
       unlinkable and keep their R8.9 weight. An escape spend reveals the 68-byte script
       (+34 WU). A restore runs one SLH keygen instead of one per examined epoch.

Safety argument: every opened e satisfies e <= F_fin + 1024. F_fin is finalized and stays
visible, so the restore examines at least through F_fin + 1024 >= e. Every key the old
signer could have used therefore lies at or below H and is quarantined.
'''
import hashlib
import hmac
import importlib.util
import json
import random
import statistics
import sys
import time
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
RT_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0413_r873_f4_finality_throughput_audit.py'
START = time.time()
CAP = 1024
RESTORE_GAP = 1024
DUST = 330
DF = 12
T_STEPS = 150
N_HIST = 2000
SPEND_P = 0.05
OTS_SPEND_WU = 733          # Turn 1437, P2MR two-leaf one-time spend
ESCAPE_SPEND_WU_R89 = 7929  # Turn 1437, P2MR unsalted escape spend
SALT_PUSH_B = 34            # PUSH32 salt + OP_DROP
ESCAPE_SPEND_WU = ESCAPE_SPEND_WU_R89 + SALT_PUSH_B
OP_DROP = 0x75
OP_CHECKSIG_SLH = 0xc6      # research placeholder, as in R8.9
RT_MEDIAN_RESTORE = 4723    # Turn 1438 Red-Team median epochs derived under R8.7.4


def log(m):
    print('[r8.11 %6.2fs] %s' % (time.time() - START, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import')
RT = load(RT_PATH, 'rt_r873f4_for_r811')


def tagged(tag, data):
    t = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(t + t + data).digest()


class Signer811:
    '''Independent implementation of the R8.11a opening rule.'''

    def __init__(self, cap):
        self.cap = cap
        self.Ffin = -1
        self.nxt = 0
        self.stateless = 0

    def open(self):
        e = self.nxt
        if e - self.Ffin > self.cap:
            self.stateless += 1
            return None
        self.nxt += 1
        return e

    def finalize(self, e, value):
        if value >= DUST and 0 <= e < self.nxt and e > self.Ffin:
            self.Ffin = e


def horizon(funded, gap):
    e = 0
    misses = 0
    last = -1
    while misses < gap:
        last = e
        misses = 0 if e in funded else misses + 1
        e += 1
    return last


def unknown(q, e, funded, H):
    if q == 'r811':
        return e <= H
    return e in funded and e <= H


def g1_scenario():
    out = {}
    for q in ('r89c', 'r811'):
        s = Signer811(CAP)
        e0 = s.open()
        s.finalize(e0, 100000)
        opened = [s.open() for _ in range(6)]
        sig = {3}          # old signer spent epoch 3; funding and spend later reorged out
        funded = {0}
        H = horizon(funded, RESTORE_GAP)
        refunded = [3]     # payer rebroadcasts after the restore
        reuse = [e for e in refunded if e in sig and not unknown(q, e, funded, H)]
        resume = H + 1 if q == 'r811' else max(funded) + 1
        out[q] = dict(opened=opened, funded_at_restore=sorted(funded), horizon=H, resume_epoch=resume,
                      reused_keys=reuse, reissued_opened_keys=[e for e in opened if e >= resume])
    return out


def history(seed, attack):
    rng = random.Random(seed)
    s = Signer811(CAP)
    alive = {}
    pays = []
    rolls = []
    finals = []
    sig = set()
    attacks = 0
    rid = 0
    for t in range(T_STEPS):
        due = [p for p in pays if p[0] == t]
        pays = [p for p in pays if p[0] != t]
        for _, e in due:
            rid += 1
            alive[rid] = (e, 50000)
            finals.append((t + DF, rid))
        due = [r for r in rolls if r[0] == t]
        rolls = [r for r in rolls if r[0] != t]
        for _, r in due:
            alive.pop(r, None)
        due = [f for f in finals if f[0] == t]
        finals = [f for f in finals if f[0] != t]
        for _, r in due:
            if r in alive:
                e, v = alive[r]
                s.finalize(e, v)
        if attack and s.nxt > 0 and rng.random() < 0.08:
            live = {e for e, _ in alive.values()}
            cands = [e for e in range(s.nxt) if e not in live]
            if cands:
                e = max(cands)
                rid += 1
                alive[rid] = (e, DUST)
                attacks += 1
                rolls.append((t + rng.randint(1, DF - 1), rid))
                finals.append((t + DF, rid))
        for e in sorted({e for e, _ in alive.values()}):
            if e not in sig and rng.random() < SPEND_P:
                sig.add(e)
        if rng.random() < 0.35:
            e = s.open()
            if e is not None and rng.random() < 0.55:
                pays.append((t + rng.randint(1, 10), e))
    for _, e in pays:
        rid += 1
        alive[rid] = (e, 50000)
    for _, r in rolls:
        alive.pop(r, None)
    funded = {e for e, _ in alive.values()}
    H = horizon(funded, RESTORE_GAP)
    found = sum(1 for e in funded if e <= H)
    found_rt = RT.restore(funded, RESTORE_GAP)[0] if funded else 0
    refunded = {e for e in range(s.nxt) if e not in funded and rng.random() < 0.5}
    post = {e for e in funded if e not in sig} | refunded
    res = dict(attacks=attacks, invariant=(s.nxt - 1) <= H, restore_match=(found == found_rt),
               stranded=len(funded) - found, epochs=H + 1, stateless=s.stateless)
    for q in ('r89c', 'r811'):
        esc = 0
        reuse = 0
        for e in post:
            if unknown(q, e, funded, H):
                esc += 1
            elif e in sig:
                reuse += 1
        res[q + '_escape'] = esc
        res[q + '_reuse'] = reuse
    return res


def monte_carlo():
    out = {}
    for attack in (False, True):
        agg = dict(histories=N_HIST, attacks=0, invariant_violations=0, restore_mismatch=0, stranded_coins=0,
                   r89c_reuse=0, r811_reuse=0, r89c_reuse_histories=0, r89c_escape=0, r811_escape=0, stateless=0)
        eps = []
        for i in range(N_HIST):
            h = history(4130811 + i, attack)
            agg['attacks'] += h['attacks']
            agg['invariant_violations'] += 0 if h['invariant'] else 1
            agg['restore_mismatch'] += 0 if h['restore_match'] else 1
            agg['stranded_coins'] += h['stranded']
            agg['r89c_reuse'] += h['r89c_reuse']
            agg['r811_reuse'] += h['r811_reuse']
            agg['r89c_reuse_histories'] += 1 if h['r89c_reuse'] else 0
            agg['r89c_escape'] += h['r89c_escape']
            agg['r811_escape'] += h['r811_escape']
            agg['stateless'] += h['stateless']
            eps.append(h['epochs'])
        extra = (agg['r811_escape'] - agg['r89c_escape']) / float(N_HIST)
        agg['median_restore_epochs'] = statistics.median(eps)
        agg['extra_escape_spends_per_restore'] = round(extra, 4)
        agg['extra_WU_per_restore'] = round(extra * (ESCAPE_SPEND_WU - OTS_SPEND_WU), 1)
        out['rollback' if attack else 'honest'] = agg
    return out


def z3_model(N, C, G, quarantine, anchor, query):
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
        a = z3.Int('a%d' % e)
        if anchor == 'fin':
            ok = [z3.And(a == j, fin[j]) for j in range(e)]
        else:
            ok = [z3.And(a == j, z3.Or(fin[j], rb[j])) for j in range(e)]
        s.add(z3.Or([a == -1] + ok))
        s.add(z3.Implies(op[e], e - a <= C))
    reach = [z3.BoolVal(True)]
    for e in range(N - 1):
        window = [fin[j] for j in range(max(0, e - G + 1), e + 1)]
        reach.append(z3.And(reach[e], z3.Or(z3.BoolVal(e + 1 < G), *window)))
    if query == 'strand':
        s.add(z3.Or([z3.And(fin[e], z3.Not(reach[e])) for e in range(N)]))
    else:
        unk = [reach[e] if quarantine == 'r811' else z3.And(reach[e], fin[e]) for e in range(N)]
        s.add(z3.Or([z3.And(sg[e], rf[e], z3.Not(unk[e])) for e in range(N)]))
    return str(s.check())


def horizon_lemma():
    e, ff, H, C, G = z3.Ints('e ff H C G')
    s = z3.Solver()
    s.add(C == CAP, G == RESTORE_GAP, ff >= -1, e - ff <= C, H >= ff + G, e > H)
    return str(s.check())


def slh_section(epoch_counts):
    import oqs
    mechs = list(oqs.get_enabled_sig_mechanisms())
    name = None
    for c in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple'):
        if c in mechs:
            name = c
            break
    if name is None:
        for m in mechs:
            u = m.upper().replace('-', '_')
            if 'SHA2' in u and '128S' in u and ('PURE' in u or 'SIMPLE' in u) and 'PREHASH' not in u:
                name = m
                break
    if name is None:
        raise RuntimeError('no SLH-DSA-SHA2-128s mechanism in liboqs')
    kg = []
    signer = None
    pk = None
    for _ in range(7):
        sgn = oqs.Signature(name)
        t0 = time.perf_counter_ns()
        p = sgn.generate_keypair()
        kg.append((time.perf_counter_ns() - t0) / 1e6)
        if signer is None:
            signer = sgn
            pk = p
    keygen_ms = statistics.median(kg)
    k_esc = hashlib.sha256(b'SIT0413 fixture K_esc').digest()

    def leaf(e):
        salt = hmac.new(k_esc, b'SIT0413/S' + e.to_bytes(4, 'big'), hashlib.sha256).digest()
        script = bytes([0x20]) + salt + bytes([OP_DROP, 0x20]) + bytes(pk) + bytes([OP_CHECKSIG_SLH])
        return script, tagged('SIT0413/leaf', script)

    n_leaves = 4096
    t0 = time.perf_counter_ns()
    leaves = [leaf(e) for e in range(n_leaves)]
    per_epoch_us = (time.perf_counter_ns() - t0) / 1e3 / n_leaves
    unsalted = tagged('SIT0413/leaf', bytes([0x20]) + bytes(pk) + bytes([OP_CHECKSIG_SLH]))

    def digest(e):
        outpoint = hashlib.sha256(b'outpoint' + e.to_bytes(4, 'big')).digest()
        return hashlib.sha256(b'SIT0413/esc' + outpoint + leaves[e][1]).digest()

    d5 = digest(5)
    d9 = digest(9)
    t0 = time.perf_counter_ns()
    s5 = signer.sign(d5)
    sign_ms = (time.perf_counter_ns() - t0) / 1e6
    s9 = signer.sign(d9)
    ver = oqs.Signature(name)
    rows = []
    for n in epoch_counts:
        per = n * keygen_ms
        shared = keygen_ms + n * per_epoch_us / 1000.0
        rows.append(dict(epochs=int(n), per_epoch_keys_ms=round(per, 1), shared_key_ms=round(shared, 3),
                         speedup=round(per / shared, 1)))
    return dict(mechanism=name, pk_B=len(pk), sig_B=len(s5), keygen_median_ms=round(keygen_ms, 3),
                keygen_samples_ms=[round(x, 3) for x in kg], sign_ms=round(sign_ms, 1),
                salted_leaf_derive_us=round(per_epoch_us, 3), escape_script_B=len(leaves[0][0]),
                distinct_leaf_hashes=len({h for _, h in leaves}), leaves_tested=n_leaves,
                any_equals_unsalted=any(h == unsalted for _, h in leaves),
                verify_own_5=bool(ver.verify(d5, s5, pk)), verify_own_9=bool(ver.verify(d9, s9, pk)),
                cross_epoch_replay_accepted=bool(ver.verify(d9, s5, pk)), restore_cost=rows)


def main():
    log('reproduce Red-Team R873-F4')
    rt_z3 = {'fin_cap8_gap8': RT.strand_model(18, 8, 8, True), 'fin_cap8_gap7': RT.strand_model(18, 8, 7, True),
             'symbolic_gap_ge_cap': RT.symbolic_lemma()}
    trace = RT.make_trace(2.0, RT.SEED + 2000)
    thr = {n: RT.simulate(RT.POLICIES[n], trace, 100, 7) for n in ('r872', 'r873', 'r874')}
    log('G1 scenario')
    g1 = g1_scenario()
    log('monte carlo')
    mc = monte_carlo()
    log('z3')
    z3r = {'r811_reuse_C4_G4': z3_model(12, 4, 4, 'r811', 'fin', 'reuse'),
           'r811_strand_C4_G4': z3_model(12, 4, 4, 'r811', 'fin', 'strand'),
           'r811_reuse_C4_G3': z3_model(12, 4, 3, 'r811', 'fin', 'reuse'),
           'r89c_reuse_C4_G4': z3_model(12, 4, 4, 'r89c', 'fin', 'reuse'),
           'unfinal_anchor_reuse_C4_G4': z3_model(12, 4, 4, 'r811', 'any', 'reuse'),
           'horizon_lemma_C1024_G1024': horizon_lemma()}
    z3x = {'r811_reuse_C4_G4': 'unsat', 'r811_strand_C4_G4': 'unsat', 'r811_reuse_C4_G3': 'sat',
           'r89c_reuse_C4_G4': 'sat', 'unfinal_anchor_reuse_C4_G4': 'sat', 'horizon_lemma_C1024_G1024': 'unsat'}
    log('SLH-DSA shared salted escape key')
    hon = mc['honest']
    att = mc['rollback']
    slh = slh_section([RESTORE_GAP + 1, int(hon['median_restore_epochs']), RT_MEDIAN_RESTORE])
    checks = {
        'rt_z3_reproduced': rt_z3 == {'fin_cap8_gap8': 'unsat', 'fin_cap8_gap7': 'sat', 'symbolic_gap_ge_cap': 'unsat'},
        'rt_r873_throttled': thr['r873']['served_fraction'] < 0.2,
        'rt_r874_serves': thr['r874']['served_fraction'] > 0.95 and thr['r874']['stranded'] == 0,
        'g1_r89c_reuses_3': g1['r89c']['reused_keys'] == [3],
        'g1_r811_no_reuse': g1['r811']['reused_keys'] == [] and g1['r811']['horizon'] == RESTORE_GAP
                            and g1['r811']['resume_epoch'] == RESTORE_GAP + 1 and g1['r811']['reissued_opened_keys'] == [],
        'mc_honest_zero_reuse': hon['r89c_reuse'] == 0 and hon['r811_reuse'] == 0,
        'mc_rollback_r89c_reuses': att['r89c_reuse'] > 0,
        'mc_rollback_r811_zero_reuse': att['r811_reuse'] == 0,
        'mc_invariant_max_opened_le_H': hon['invariant_violations'] == 0 and att['invariant_violations'] == 0,
        'mc_zero_stranded': hon['stranded_coins'] == 0 and att['stranded_coins'] == 0,
        'mc_restore_matches_rt': hon['restore_mismatch'] == 0 and att['restore_mismatch'] == 0,
        'z3_match': z3r == z3x,
        'slh_pk_32B': slh['pk_B'] == 32,
        'slh_escape_script_68B': slh['escape_script_B'] == 68,
        'slh_leaves_distinct': slh['distinct_leaf_hashes'] == slh['leaves_tested'] and not slh['any_equals_unsalted'],
        'slh_shared_key_sigs_verify': slh['verify_own_5'] and slh['verify_own_9'],
        'slh_cross_epoch_replay_rejected': not slh['cross_epoch_replay_accepted'],
        'slh_restore_speedup_ge_20x': all(r['speedup'] >= 20 for r in slh['restore_cost']),
    }
    ok = all(checks.values())
    out = {
        'spec': 'SIT-BIP-0413 R8.11: R8.7.4 single finality cap (adopted from Red-Team) + 1024-epoch restore gap + R8.10c quarantine + salted shared SLH-DSA escape key; closes R873-F4; R8 freeze candidate for v0.8',
        'status': 'PASS' if ok else 'FAIL',
        'checks': checks,
        'rt_z3': rt_z3,
        'rt_throughput_l2_d100_h7': thr,
        'g1_scenario': g1,
        'monte_carlo': mc,
        'z3': z3r,
        'z3_expected': z3x,
        'slh_escape': slh,
        'weights': {'ots_spend_WU': OTS_SPEND_WU, 'escape_spend_WU_r89': ESCAPE_SPEND_WU_R89,
                    'escape_spend_WU_r811': ESCAPE_SPEND_WU, 'ots_spend_delta_WU': 0},
        'rule': {'open': 'e - F_fin <= 1024', 'F_fin': 'R8.8 receipt >= 330 sat buried >= 100 blocks',
                 'restore': 'stop after 1024 consecutive unfunded epochs; H = last examined',
                 'quarantine': 'every e <= H spends only via escape leaf; issuance resumes at H+1',
                 'escape_leaf': 'PUSH32 HMAC(K_esc, SIT0413/S|e) OP_DROP PUSH32 pk_slh OP_CHECKSIG_SLH',
                 'consensus_bytes': 0},
        'scope': 'Abstract signer/restore model; Z3 at N=12 with C=G=4 plus a symbolic horizon lemma at C=G=1024; Red-Team throughput via its own simulate(); real liboqs SLH-DSA keygen/sign/verify on the fixture key (seed derivation is normative text). Escape spends reveal pk_slh and so link escape spends of one wallet to each other; one-time spends stay unlinked. Reorgs deeper than 100 blocks out of scope.',
        'runtime_s': round(time.time() - START, 3),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    log('done')
    if not ok:
        print('FAIL: ' + json.dumps(checks))
        sys.exit(1)
    print('PASS: R8.11 closes R873-F4. Red-Team served fraction R8.7.3/R8.7.4 = %.3f/%.3f; G1 R8.9c reuses [3], R8.11 []; '
          'MC rollback reuse R8.9c=%d (%d histories) vs R8.11=0, stranded 0, max opened <= H; median restore %d epochs; '
          'extra escape spends/restore %.3f; Z3 %s; SLH keygen %.3f ms, salted leaf %.3f us, restore speedup %s; '
          'escape %d WU, one-time %d WU unchanged.' % (
              thr['r873']['served_fraction'], thr['r874']['served_fraction'], att['r89c_reuse'],
              att['r89c_reuse_histories'], int(hon['median_restore_epochs']), att['extra_escape_spends_per_restore'],
              z3r, slh['keygen_median_ms'], slh['salted_leaf_derive_us'],
              [r['speedup'] for r in slh['restore_cost']], ESCAPE_SPEND_WU, OTS_SPEND_WU))


if __name__ == '__main__':
    main()
