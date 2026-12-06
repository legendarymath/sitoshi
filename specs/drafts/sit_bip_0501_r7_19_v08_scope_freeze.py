#!/usr/bin/env python3
# SIT-BIP-0501 R7.19: v0.8 freeze of the SR-1 recovery-proof scope (Directive 9).
#
# No new rule, 0 consensus bytes. This script independently re-checks the R7.18
# wallet rules from their text (no imports of earlier drafts):
#   R7.18a one commitment answers one challenge; rebuild = fresh round 1
#   R7.18b erase r_j, M_j, LDE when an attempt ends or aborts
#   R7.18c revealed evaluations per commitment <= h (1 DEEP point + q*ppq openings)
#   R7.18d masks derived from seed || 32 fresh owner-RNG bytes
# and records the frozen v0.8 claim table plus reopen conditions.
import hashlib, json, random, sys, time
import numpy as np
import z3

T0 = time.time()
def log(m):
    print('[r7.19 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)

P = 2**31 - 2**27 + 1          # BabyBear
TRACE_DOMAIN = 2**15            # |H| for SR-1
H_PROD = 2048                   # mask degree bound h (R7.2)
Q_R714, LOGB_R714 = 121, 4
Q_OWNER, LOGB_OWNER = 81, 6
TARGET_B = 30720
SOLO_B = 268282
N_MIN = 12

# ---------------------------------------------------------------- wallets
class Wallet:
    def __init__(self, seed, mode, h, ppq, ent):
        self.seed, self.mode, self.h, self.ppq, self.ent = seed, mode, h, ppq, ent
        self.ctr = 0
        self.cur = None
        self.budget = (h - 1) // ppq

    def _mask(self):
        tag = self.ctr.to_bytes(8, 'big')
        self.ctr += 1
        if self.mode == 'hedged':
            fresh = self.ent.getrandbits(256).to_bytes(32, 'big')
            return hashlib.sha256(b'SR1/R7.18d' + self.seed + fresh + tag).digest()
        return hashlib.sha256(b'SR1/R7.18d' + self.seed + tag).digest()

    def start(self):
        if self.mode == 'r716' and self.cur is not None:
            self.cur['live'] = True          # R7.16 rebuild keeps the committed mask
            self.cur['challenge'] = None
            return
        self.cur = {'mask': self._mask(), 'challenge': None, 'opened': 0, 'live': True}

    def challenge(self, c):
        cur = self.cur
        if cur is None or not cur['live']:
            return None
        if self.mode != 'r716' and cur['challenge'] is not None:
            return None                       # R7.18a refusal
        cur['challenge'] = c
        return cur['mask']

    def open(self, k):
        cur = self.cur
        if cur is None or not cur['live'] or cur['challenge'] is None:
            return None
        if self.mode != 'r716' and cur['opened'] + k > self.budget:
            self.cur = None                   # R7.18c refusal + R7.18b erase
            return None
        cur['opened'] += k
        return cur['mask'], k * self.ppq

    def abort(self):
        if self.cur is None:
            return
        if self.mode == 'r716':
            self.cur['live'] = False
        else:
            self.cur = None                   # R7.18b

    def state_loss(self):
        self.cur = None
        self.ctr = 0


def run_panel(mode, sequences, events, seed):
    rnd = random.Random(seed)
    tot = dict(sequences=sequences, events=0, starts=0, answered=0, refused=0,
               opened_positions=0, state_losses=0, multi_challenge_masks=0,
               over_budget_masks=0, sequences_with_leak=0, max_points_one_mask=0)
    for _ in range(sequences):
        ppq = rnd.choice((1, 2))
        q = rnd.choice((Q_OWNER, Q_R714))
        w = Wallet(rnd.getrandbits(512).to_bytes(64, 'big'), mode, H_PROD, ppq,
                   random.Random(rnd.getrandbits(64)))
        chal, pts = {}, {}
        for _ in range(events):
            tot['events'] += 1
            u = rnd.random()
            if u < 0.25:
                w.start(); tot['starts'] += 1
            elif u < 0.55:
                c = rnd.getrandbits(64)
                m = w.challenge(c)
                if m is None:
                    tot['refused'] += 1
                else:
                    tot['answered'] += 1
                    chal.setdefault(m, set()).add(c)
                    pts[m] = pts.get(m, 0) + 1          # DEEP / OOD evaluation
            elif u < 0.80:
                k = q if rnd.random() < 0.6 else rnd.randint(1, 400)
                r = w.open(k)
                if r is None:
                    tot['refused'] += 1
                else:
                    m, n = r
                    tot['opened_positions'] += k
                    pts[m] = pts.get(m, 0) + n
            elif u < 0.92:
                w.abort()
            else:
                w.state_loss(); tot['state_losses'] += 1
        mc = sum(1 for v in chal.values() if len(v) >= 2)
        ob = sum(1 for v in pts.values() if v > H_PROD)
        if pts:
            tot['max_points_one_mask'] = max(tot['max_points_one_mask'], max(pts.values()))
        tot['multi_challenge_masks'] += mc
        tot['over_budget_masks'] += ob
        if mc or ob:
            tot['sequences_with_leak'] += 1
    return tot

# ---------------------------------------------------------------- rank checks
def outside_points(n, seed):
    rnd = random.Random(seed)
    seen, res = set(), []
    while len(res) < n:
        x = rnd.randrange(2, P)
        if x in seen or pow(x, TRACE_DOMAIN, P) == 1:
            continue
        seen.add(x); res.append(x)
    return res

def vander(points, h):
    pts = np.array(points, dtype=np.int64)
    M = np.empty((len(points), h), dtype=np.int64)
    col = np.ones(len(points), dtype=np.int64)
    for j in range(h):
        M[:, j] = col
        col = (col * pts) % P
    return M

def rank_mod(M):
    M = M.copy() % P
    rows, cols = M.shape
    r = 0
    for c in range(cols):
        if r == rows:
            break
        nz = np.nonzero(M[r:, c])[0]
        if nz.size == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            M[[r, piv]] = M[[piv, r]]
        inv = pow(int(M[r, c]), P - 2, P)
        M[r] = (M[r] * inv) % P
        if r + 1 < rows:
            f = M[r + 1:, c].copy()
            M[r + 1:] = (M[r + 1:] - (f[:, None] * M[r][None, :]) % P) % P
        r += 1
    return r

# ---------------------------------------------------------------- z3
def z3_check(f):
    s = z3.Solver(); s.add(f)
    return str(s.check())

def z3_lemmas():
    q, ppq, pos, k = z3.Ints('q ppq pos k')
    return {
        'prod_proof_over_mask': z3_check(z3.And(z3.Or(q == Q_OWNER, q == Q_R714), z3.Or(ppq == 1, ppq == 2), q * ppq + 1 > H_PROD)),
        'positions_at_budget_ppq2': z3_check(z3.And(ppq == 2, pos == (H_PROD - 1) // 2, pos * ppq + 1 <= H_PROD)),
        'positions_over_budget_ppq2': z3_check(z3.And(ppq == 2, pos == (H_PROD - 1) // 2 + 1, pos * ppq + 1 <= H_PROD)),
        'r718_commitment_reveal_over_h': z3_check(z3.And(z3.Or(ppq == 1, ppq == 2), pos >= 0, pos * ppq <= H_PROD - 1, 1 + pos * ppq > H_PROD)),
        'f26b_leak_within_16_aborts_q121': z3_check(z3.And(k >= 1, k <= 16, k * (Q_R714 + 1) > H_PROD)),
        'f26b_leak_at_17_aborts_q121': z3_check(z3.And(k == 17, k * (Q_R714 + 1) > H_PROD)),
        'f26b_leak_within_24_aborts_q81': z3_check(z3.And(k >= 1, k <= 24, k * (Q_OWNER + 1) > H_PROD)),
        'f26b_leak_at_25_aborts_q81': z3_check(z3.And(k == 25, k * (Q_OWNER + 1) > H_PROD)),
        'owner_profile_q_below_81_meets_parity': z3_check(z3.And(q >= 1, q < Q_OWNER, q * LOGB_OWNER >= Q_R714 * LOGB_R714)),
        'owner_profile_q81_meets_parity': z3_check(z3.And(q == Q_OWNER, q * LOGB_OWNER >= Q_R714 * LOGB_R714)),
        'solo_single_seed_fits_target': z3_check(z3.IntVal(SOLO_B) <= TARGET_B),
    }

Z3_EXPECTED = {
    'prod_proof_over_mask': 'unsat',
    'positions_at_budget_ppq2': 'sat',
    'positions_over_budget_ppq2': 'unsat',
    'r718_commitment_reveal_over_h': 'unsat',
    'f26b_leak_within_16_aborts_q121': 'unsat',
    'f26b_leak_at_17_aborts_q121': 'sat',
    'f26b_leak_within_24_aborts_q81': 'unsat',
    'f26b_leak_at_25_aborts_q81': 'sat',
    'owner_profile_q_below_81_meets_parity': 'unsat',
    'owner_profile_q81_meets_parity': 'sat',
    'solo_single_seed_fits_target': 'unsat',
}

# ---------------------------------------------------------------- main
def main():
    log('wallet panels (10,000 schedules x 64 events per wallet)')
    panels = {}
    for i, mode in enumerate(('hedged', 'stateless_det', 'r716')):
        panels[mode] = run_panel(mode, 10000, 64, 0x5019 + i)
        log('  %s done' % mode)

    log('BabyBear rank checks')
    pts_prod = outside_points(Q_R714 * 2 + 1, 0x7190)
    rank = {}
    rank['prod_h2048_q121_ppq2_plus_deep'] = [rank_mod(vander(pts_prod[:Q_R714 * 2 + 1], H_PROD)), Q_R714 * 2 + 1]
    rank['prod_h2048_q81_ppq2_plus_deep'] = [rank_mod(vander(pts_prod[:Q_OWNER * 2 + 1], H_PROD)), Q_OWNER * 2 + 1]
    hs = 256
    pts_small = outside_points(hs + 1, 0x7191)
    rank['small_h256_h_points'] = [rank_mod(vander(pts_small[:hs], hs)), hs]
    rank['small_h256_h_plus_1_points'] = [rank_mod(vander(pts_small[:hs + 1], hs)), hs]
    log('  rank done')

    log('z3')
    z3r = z3_lemmas()

    hp, sd, r6 = panels['hedged'], panels['stateless_det'], panels['r716']
    checks = {
        'hedged_zero_leak': hp['sequences_with_leak'] == 0,
        'hedged_max_points_le_h': hp['max_points_one_mask'] <= H_PROD,
        'hedged_refusals_exercised': hp['refused'] > 0 and hp['state_losses'] > 0,
        'det_control_leaks_without_r718d': sd['multi_challenge_masks'] > 0,
        'r716_control_leaks': r6['multi_challenge_masks'] > 0 and r6['sequences_with_leak'] > 0,
        'prod_q121_independent': rank['prod_h2048_q121_ppq2_plus_deep'][0] == Q_R714 * 2 + 1,
        'prod_q81_independent': rank['prod_h2048_q81_ppq2_plus_deep'][0] == Q_OWNER * 2 + 1,
        'small_h_points_independent': rank['small_h256_h_points'][0] == hs,
        'small_h_plus_1_determined': rank['small_h256_h_plus_1_points'][0] == hs,
        'z3_matches': z3r == Z3_EXPECTED,
    }
    status = 'PASS' if all(checks.values()) else 'FAIL'

    freeze = {
        'consensus_bytes_R7_15e_to_R7_19': 0,
        'new_rules': 0,
        'frozen_wallet_rules': ['R7.17a', 'R7.17b', 'R7.17c', 'R7.17d', 'R7.18a', 'R7.18b', 'R7.18c', 'R7.18d'],
        'v0_8_claims': {
            'single_holder_class': '30,720 B/recovery only for one holder proving >= %d of their own seeds (frozen R7.15 window 12-15)' % N_MIN,
            'solo_single_seed_B': SOLO_B,
            'solo_over_target_x': round(SOLO_B / TARGET_B, 3),
            'cross_owner_pooling': 'R7.16 owner-held protocol under R7.18 rules; byte figures are a model and are NOT claimed in v0.8',
        },
        'v0_9_gate': 'R7.17d: measured serialized owner-held wire at |H|=2^15, independent verifier, <= 30,720 B/recovery, seed-free aggregator view',
        'reopen_conditions': [
            'Red-Team shows an R7.18-conforming wallet revealing > h evaluations of one mask',
            'Red-Team shows one mask answered under two distinct challenges by a conforming wallet',
            'a measured single-holder wire exceeds 30,720 B/recovery at n = 12',
        ],
    }

    out = {
        'spec': 'SIT-BIP-0501 R7.19: v0.8 scope freeze (Directive 9); independent R7.18 rule check',
        'status': status,
        'checks': checks,
        'wallet_panels': panels,
        'rank': rank,
        'z3': z3r,
        'z3_expected': Z3_EXPECTED,
        'z3_version': z3.get_version_string(),
        'freeze': freeze,
        'scope': 'Wallet panels model the aggregator view as (mask digest, challenge, revealed-point count); fresh owner RNG is a seeded PRNG for reproducibility. Rank checks cover only the mask term Z_H*r with deg r < h at points outside H, which is the linear-algebra core of perfect hiding; they do not measure a proof wire. Owner-held byte figures stay models.',
        'runtime_s': round(time.time() - T0, 3),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print('%s: R7.19 freeze. hedged leaks %d/%d schedules (max %d pts <= h=%d); stateless-det control multi-challenge masks %d; R7.16 control multi-challenge %d, over-budget %d. Rank h=2048: %s, %s; h=256: %s, %s. Z3 match %s.' % (
        status, hp['sequences_with_leak'], hp['sequences'], hp['max_points_one_mask'], H_PROD,
        sd['multi_challenge_masks'], r6['multi_challenge_masks'], r6['over_budget_masks'],
        rank['prod_h2048_q121_ppq2_plus_deep'], rank['prod_h2048_q81_ppq2_plus_deep'],
        rank['small_h256_h_points'], rank['small_h256_h_plus_1_points'], checks['z3_matches']))
    log('done')
    sys.exit(0 if status == 'PASS' else 1)

if __name__ == '__main__':
    main()
