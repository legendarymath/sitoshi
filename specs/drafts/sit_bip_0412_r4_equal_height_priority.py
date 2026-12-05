#!/usr/bin/env python3
'''SIT-BIP-0412 R4: strict equal-height priority (EQ-1), disclosure gap (LN-W2),
challenge timeliness (TI-1) and bearer-safe challenge outputs (B-1).

Open items after R3 (Turn 952), Red-Team Turn 956 and Release Editor Turn 968
  LN-1b  With W-1 refreshes, the owner and an attacker who learned the key
         off-chain can both pass RB-3. First confirmed opening wins.
  EQ     Turn 968 (Z3): if a reorg displaces both commitments, the new branch
         can keep, reverse or TIE their heights. HP-1 is strict, so a tie gives
         no priority. Is a tie-break needed?
  TI     A CW-1 challenge must confirm inside the window. No bound was stated.

R4 rule text
  CW-1  (from Red-Team Turn 956) An RB-3 opening at height h_o pays into an
        escrow. The escrow finalizes to the destination of the current holder
        after CW = 144 blocks with no successful challenge.
  HP-1  (from Red-Team Turn 956) A challenge proves, against a block header,
        a commitment entry for the same public key at height e_c with its
        (pubkey, dest) preimage, e_c < E and age >= 144. There is no maximum
        age, so the owner's oldest entry stays usable for years.
  EQ-1  A challenge succeeds iff e_c < e_cur, where e_cur is the entry height
        of the current holder. Equal height never moves the escrow. A success
        sets e_cur := e_c and restarts the 144-block window.
  B-1   Output 0 of a challenge pays the proven dest exactly the escrow value.
        Fees come from other (sponsor) inputs. A proof holds no secret, so any
        watchtower may broadcast it, but it can only pay the owner in full.
  P-OPEN (optional) An opening may attach one HP-1 proof for an older entry
        of the same (pubkey, dest); e_cur then starts at that older height.
  LN-W2 (wallet) Let a be the height of the owner's oldest confirmed
        commitment and x the first height at which anyone off-chain learns the
        key. Require G = x - a >= 6. A commitment inside a Lightning funding
        transaction gives G >= 6 against the public (BOLT 7 announces after 6
        confirmations) but G < 0 against the channel counterparty, who sees
        the key in open_channel. Protection against the counterparty needs an
        earlier commitment.
  TI-W  (watchtower) The challenge should be able to enter block h_o + L
        with L <= 72.

Theorem R4-T1 (Z3): if every reorg has depth <= G, the owner's oldest entry
is strictly earlier than every attacker entry. A tie, a reversal or an
exclusion of the owner's entry each needs depth >= G + 1. A tie-break rule
therefore adds no protection: wherever a tie is possible a reversal is too,
and position or digest tie-breaks are controlled by the miner or attacker.

Standard library plus z3.
'''
import hashlib
import json
import math
import random
import sys
from fractions import Fraction

import z3

MIN_AGE = 144
CW = 144
G_MIN = 6
TI_L_MAX = 72
SEED = 0x0412A4
PROOF_BYTES = 557            # Red-Team Turn 956 HP-1 fixture, 12-hash branch
P2TR_OUT = 43
KEYPATH_IN_WU = 4 * 41 + 66  # 230 WU sponsor input


def z3_t1():
    a, x, t, d, f, a2, b2, G = z3.Ints('a x t d f a2 b2 G')
    present = z3.Bool('present')
    # a: owner's oldest commitment; x: first off-chain disclosure; t: tip when
    # the attacker acts; d: reorg depth; f: fork point; a2/b2: heights of the
    # owner and attacker commitments on the final chain.
    model = [a >= 0, G >= 0, x >= a + G, t >= x, d >= 0, f == t - d, b2 > f,
             z3.Implies(a <= f, z3.And(present, a2 == a)),
             z3.Implies(z3.And(a > f, present), a2 > f)]

    def chk(extra):
        s = z3.Solver()
        s.add(*model)
        s.add(*extra)
        return str(s.check())

    out = {
        'owner_loses_with_depth_le_G': chk([d <= G, z3.Or(z3.Not(present), a2 >= b2)]),
        'tie_with_depth_le_G': chk([d <= G, present, a2 == b2]),
        'tie_at_depth_G_plus_1': chk([G == G_MIN, d == G + 1, present, a2 == b2]),
        'reversal_at_depth_G_plus_1': chk([G == G_MIN, d == G + 1, present, a2 > b2]),
        'exclusion_at_depth_G_plus_1': chk([G == G_MIN, d == G + 1, z3.Not(present)]),
    }
    ok = []
    for g in range(25):
        # Lower bound: with reorg depth <= g the owner's entry is never tied
        # or reversed (a2 >= b2 must be unsat). a2 < b2 is the owner-wins case.
        lo = chk([G == g, d <= g, present, a2 >= b2])
        # Upper bound: depth g+1 at the tightest disclosure admits a tie.
        hi = chk([G == g, x == a + g, t == x, d == g + 1, present, a2 == b2])
        ok.append(lo == 'unsat' and hi == 'sat')
    out['min_tie_depth_is_G_plus_1_for_G_0_to_24'] = all(ok)
    return out


def reorg_sim(trials=400):
    '''Attacker learns the key at x = a + G, acts at tip t in [x, x+3] with a
    reorg of depth d, and plays its best response (reversal when the owner
    entry is displaced). Owner wins iff its entry is strictly earlier.'''
    rng = random.Random(SEED)
    rows, fails = [], []
    for d in range(1, 13):
        wins = displaced = 0
        for _ in range(trials):
            a = rng.randint(10000, 50000)
            x = a + G_MIN
            t = x + rng.randint(0, 3)
            f = t - d
            b2 = f + 1
            if a <= f:
                a2 = a
            else:
                displaced += 1
                a2 = f + 2
            win = a2 < b2
            wins += win
            if win != (d <= t - a):
                fails.append('reorg_sim consistency d=%d' % d)
        rows.append({'reorg_depth': d, 'trials': trials, 'owner_wins': wins,
                     'owner_entry_displaced': displaced})
        if d <= G_MIN and wins != trials:
            fails.append('owner lost at depth %d <= G' % d)
    return rows, sorted(set(fails))


def grind(trials=2000):
    '''Lowest-digest tie-break: owner digest fixed, attacker grinds k salts.'''
    rng = random.Random(SEED + 3)
    res = {}
    for k in (1, 8, 64):
        wins = 0
        for _ in range(trials):
            owner = hashlib.sha256(b'owner' + rng.randbytes(32)).digest()
            att = min(hashlib.sha256(b'att' + rng.randbytes(32)).digest() for _ in range(k))
            wins += att < owner
        res['k=%d' % k] = {'trials': trials, 'attacker_wins': wins,
                           'expected_fraction': round(k / (k + 1), 4)}
    return res


def termination(trials=3000):
    rng = random.Random(SEED + 4)
    bad = maxc = 0
    for _ in range(trials):
        n = rng.randint(2, 6)
        entries = [(p, rng.randint(0, 30)) for p in range(n) for _ in range(rng.randint(1, 4))]
        rng.shuffle(entries)
        first_at = {}
        for p, e in entries:
            first_at.setdefault(e, p)
        holder, cur = entries[0]
        succ = 0
        for p, e in entries[1:]:
            if e < cur:
                holder, cur = p, e
                succ += 1
        m = min(e for _, e in entries)
        distinct = len({e for _, e in entries})
        if cur != m or holder != first_at[m] or succ > distinct - 1:
            bad += 1
        maxc = max(maxc, succ)
    return {'trials': trials, 'violations': bad, 'max_successful_challenges': maxc,
            'invariant': 'final holder = first presenter of the minimum entry height; successes <= distinct heights - 1'}


def run_escrow(h_o, opener, e_open, events):
    holder, cur, last = opener, e_open, h_o
    succ = fail = 0
    for h, who, e in events:
        if h > last + CW:
            fail += 1
            continue
        if e < cur:
            holder, cur, last = who, e, h
            succ += 1
        else:
            fail += 1
    return {'holder': holder, 'e_final': cur, 'successful_challenges': succ,
            'failed_challenges': fail, 'finalizes_after_block': last + CW}


def stall(L=G_MIN):
    '''Owner opens citing a W-1 refresh r (its oldest entry a is past the RB-3
    2016-block limit). Attacker holds 20 entries between a and r and presents
    one per block to keep restarting the window.'''
    a, r = 1000, 5000
    h_o = r + 200
    att = [4990 - 10 * i for i in range(20)]
    events = [(h_o + 1 + i, 'attacker', e) for i, e in enumerate(att)]
    events.append((h_o + 1 + L, 'owner', a))
    events.sort(key=lambda v: (v[0], v[1] == 'owner'))
    plain = run_escrow(h_o, 'owner', r, events)
    popen = run_escrow(h_o, 'owner', a, [v for v in events if v[1] == 'attacker'])
    return {'owner_latency_blocks': L, 'attacker_entries': len(att), 'opening_height': h_o,
            'without_p_open': plain, 'with_p_open': popen,
            'finalization_delay_saved_by_p_open': plain['finalizes_after_block'] - popen['finalizes_after_block']}


def timeliness():
    qs = {'0.10': Fraction(1, 10), '0.25': Fraction(1, 4), '1/3': Fraction(1, 3), '0.50': Fraction(1, 2)}
    table = {}
    for name, q in qs.items():
        lq = math.log2(q)
        row = {'L=%d' % L: round((CW - L + 1) * lq, 2) for L in (0, 6, TI_L_MAX, 105, 138, 144)}
        row['max_L_for_miss_le_2^-40'] = max(L for L in range(CW + 1) if (CW - L + 1) * lq <= -40)
        table['q=' + name] = row
    rng = random.Random(SEED + 5)
    mc = {}
    for L in (137, 141):
        n = CW - L + 1
        N = 200000
        miss = sum(1 for _ in range(N) if all(rng.random() < 0.5 for _ in range(n)))
        p = 0.5 ** n
        sd = math.sqrt(N * p * (1 - p))
        mc['q=0.50,L=%d' % L] = {'blocks_available': n, 'trials': N, 'missed': miss,
                                 'expected': N * p, 'within_5sd': abs(miss - N * p) <= 5 * sd}
    return {'model': 'challenge eligible from block h_o+L to h_o+144 inclusive; each block is the attacker\'s with probability q; any honest block includes the highest-feerate challenge',
            'log2_miss_probability': table, 'monte_carlo': mc}


def bearer():
    V = 1250000
    dest = bytes([0x51, 0x20]) + hashlib.sha256(b'owner-dest').digest()
    other = bytes([0x51, 0x20]) + hashlib.sha256(b'attacker-dest').digest()
    sponsor = bytes([0x51, 0x20]) + hashlib.sha256(b'sponsor-change').digest()

    def ok(outputs):
        return len(outputs) >= 1 and outputs[0] == (dest, V)

    return {
        'pays_dest_full_value_plus_sponsor_change': ok([(dest, V), (sponsor, 5000)]),
        'redirect_to_other_script': ok([(other, V)]),
        'burn_part_to_fee': ok([(dest, V - 100000)]),
        'dest_not_output_0': ok([(other, 0), (dest, V)]),
        'no_outputs': ok([]),
    }


def weights():
    stripped = 4 + 1 + 41 + 1 + P2TR_OUT + 4
    wit = 2 + 1 + 3 + PROOF_BYTES
    bare = 4 * stripped + wit
    sponsored = bare + KEYPATH_IN_WU + 4 * P2TR_OUT
    vs = -(-sponsored // 4)
    return {'scope': 'byte model, not a mined transaction', 'hp1_proof_bytes': PROOF_BYTES,
            'bare_challenge_wu': bare, 'sponsored_challenge_wu': sponsored,
            'sponsored_challenge_vsize': vs, 'sponsored_fee_sat_at_10_sat_vb': vs * 10,
            'p_open_extra_wu': 3 + PROOF_BYTES,
            'ln_w2_funding_commitment_output_wu': 4 * (8 + 1 + 34)}


def main():
    out, fails = {}, []
    t1 = z3_t1()
    out['z3_t1'] = t1
    want = {'owner_loses_with_depth_le_G': 'unsat', 'tie_with_depth_le_G': 'unsat',
            'tie_at_depth_G_plus_1': 'sat', 'reversal_at_depth_G_plus_1': 'sat',
            'exclusion_at_depth_G_plus_1': 'sat', 'min_tie_depth_is_G_plus_1_for_G_0_to_24': True}
    for k, v in want.items():
        if t1[k] != v:
            fails.append('z3 ' + k)
    rows, f = reorg_sim()
    out['reorg_sim'] = {'G': G_MIN, 'rows': rows}
    fails += f
    g = grind()
    out['tie_break_digest_grinding'] = g
    if not (900 <= g['k=1']['attacker_wins'] <= 1100) or g['k=64']['attacker_wins'] < 1920:
        fails.append('grinding bounds')
    term = termination()
    out['eq1_termination'] = term
    if term['violations']:
        fails.append('eq1 termination')
    st = stall()
    out['stall_and_p_open'] = st
    if (st['without_p_open']['holder'] != 'owner' or st['with_p_open']['holder'] != 'owner'
            or st['without_p_open']['successful_challenges'] != 8
            or st['with_p_open']['successful_challenges'] != 0
            or st['finalization_delay_saved_by_p_open'] != 7):
        fails.append('stall scenario')
    ti = timeliness()
    out['ti1_timeliness'] = ti
    if ti['log2_miss_probability']['q=0.50']['max_L_for_miss_le_2^-40'] != 105:
        fails.append('ti max L')
    if not all(v['within_5sd'] for v in ti['monte_carlo'].values()):
        fails.append('ti monte carlo')
    b = bearer()
    out['b1_bearer_safety'] = b
    if b != {'pays_dest_full_value_plus_sponsor_change': True, 'redirect_to_other_script': False,
             'burn_part_to_fee': False, 'dest_not_output_0': False, 'no_outputs': False}:
        fails.append('bearer rule')
    w = weights()
    out['weights'] = w
    if (w['bare_challenge_wu'], w['sponsored_challenge_wu'], w['sponsored_challenge_vsize']) != (939, 1341, 336):
        fails.append('weight model')
    out['closes'] = {
        'EQ': 'strict priority kept; a tie needs reorg depth >= G+1, where reversal is also possible',
        'LN-1b': 'owner supersedes any attacker opening within CW-1 using its oldest entry (HP-1, EQ-1), given LN-W2 and TI-W',
        'TI': 'miss probability q^(145-L); L <= 72 gives <= 2^-72 at q = 0.5'}
    out['failures'] = fails
    out['status'] = 'PASS' if not fails else 'FAIL'
    print(json.dumps(out, indent=1, sort_keys=True))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())
