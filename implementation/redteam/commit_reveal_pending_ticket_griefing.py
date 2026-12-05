#!/usr/bin/env python3
"""Red-Team audit: pending commit-reveal tickets as an indefinite-ambiguity grief.

Assumption under test: a migration registration names a deposit and a hidden
commitment, but proves nothing about ownership until it is opened. Selection
rule: among timely registrations (height <= cutoff), the earliest-registered
one with a verified opening wins. A pending (unopened or failed, retryable)
earlier registration therefore blocks a final result.

Rule A: no opening deadline (pending forever).
Rule B: a registration not validly opened by height D is void.

Decoy openings are always invalid. This models the attacker's inability to
forge the owner's classical signature before a quantum adversary exists.
Inputs replayed from Turn 172: 193 vB registration, 141/188 vB funding,
3,732-byte ML-DSA-44 opening.
"""
import itertools
import json
import math

REG_VB = 193
FUND_VB = (141, 188)
FUND_WU = (561, 749)
MLDSA44_PK, MLDSA44_SIG = 1312, 2420
OPENING_BYTES = 3732
MAX_BLOCK_VB = 1_000_000
INF = float('inf')

H = range(0, 7)
CUTOFF, DEADLINE = 3, 5
FOREVER = 10 ** 9
T_RANGE = list(range(0, 12)) + [FOREVER]


def status(regs, t, cutoff, deadline):
    live = []
    for idx, r in enumerate(regs):
        if r['reg'] > cutoff or r['reg'] > t:
            continue
        verified = (r['valid'] and r['opens'] is not None
                    and r['opens'] <= min(t, deadline))
        if verified:
            live.append((r['reg'], idx, r['key'], True))
        elif t < deadline:
            live.append((r['reg'], idx, r['key'], False))
    if not live:
        return ('none', None)
    live.sort()
    first = live[0]
    return ('winner', first[2]) if first[3] else ('pending', None)


def histories():
    for o in H:
        for oo in [None] + [h for h in H if h >= o]:
            owner = {'reg': o, 'key': 'O', 'valid': True, 'opens': oo}
            for n in range(0, 3):
                for gs in itertools.combinations_with_replacement(H, n):
                    gr = [{'reg': g, 'key': 'G%d' % i, 'valid': False, 'opens': g}
                          for i, g in enumerate(gs)]
                    yield [owner] + gr, 0
                    if gr:
                        yield gr + [owner], len(gr)


def main():
    assert OPENING_BYTES == MLDSA44_PK + MLDSA44_SIG
    assert tuple(math.ceil(w / 4) for w in FUND_WU) == FUND_VB
    assert FUND_VB[1] - FUND_VB[0] == 47

    n_hist = 0
    a_frozen_forever = 0
    a_frozen_single_decoy = 0
    b_resolved_same = 0
    b_liveness_losses = 0
    b_max_wait = 0
    for regs, oi in histories():
        n_hist += 1
        owner = regs[oi]
        o, oo = owner['reg'], owner['opens']
        owner_timely = o <= CUTOFF
        owner_opened = oo is not None
        timely_g = [(r['reg'], i) for i, r in enumerate(regs)
                    if r['key'] != 'O' and r['reg'] <= CUTOFF]
        earlier_g = [x for x in timely_g if x < (o, oi)]

        for t in T_RANGE:
            for rule, dl in (('A', INF), ('B', DEADLINE)):
                s = status(regs, t, CUTOFF, dl)
                assert not (s[0] == 'winner' and s[1] != 'O'), (rule, regs, t, s)
                if s == ('winner', 'O'):
                    assert owner_timely and owner_opened and oo <= t

        sa = status(regs, FOREVER, CUTOFF, INF)
        if owner_timely and owner_opened and not earlier_g:
            assert sa == ('winner', 'O'), (regs, sa)
        elif timely_g or (owner_timely and not owner_opened):
            assert sa == ('pending', None), (regs, sa)
        else:
            assert sa == ('none', None), (regs, sa)

        for t in list(range(DEADLINE, 12)) + [FOREVER]:
            sb = status(regs, t, CUTOFF, DEADLINE)
            if owner_timely and owner_opened and oo <= DEADLINE:
                assert sb == ('winner', 'O'), (regs, t, sb)
            else:
                assert sb == ('none', None), (regs, t, sb)
        for t in range(0, DEADLINE):
            sb = status(regs, t, CUTOFF, DEADLINE)
            any_live = any(r['reg'] <= min(t, CUTOFF) for r in regs)
            assert (sb[0] != 'none') == any_live, (regs, t, sb)

        if owner_timely and owner_opened and oo <= DEADLINE and earlier_g:
            assert sa == ('pending', None)
            a_frozen_forever += 1
            if len(regs) == 2:
                a_frozen_single_decoy += 1
            b_resolved_same += 1
            first_final = min(t for t in T_RANGE
                              if status(regs, t, CUTOFF, DEADLINE) == ('winner', 'O'))
            assert first_final == DEADLINE
            b_max_wait = max(b_max_wait, DEADLINE - oo)
        if owner_timely and owner_opened and oo > DEADLINE and not earlier_g:
            assert sa == ('winner', 'O')
            assert status(regs, FOREVER, CUTOFF, DEADLINE) == ('none', None)
            b_liveness_losses += 1

    assert a_frozen_forever > 0 and a_frozen_single_decoy > 0
    assert b_resolved_same == a_frozen_forever
    assert b_liveness_losses > 0

    tickets_per_block = MAX_BLOCK_VB // REG_VB
    assert tickets_per_block == 5181
    grid = {}
    for f in (1, 2, 5, 10, 50, 100):
        grid[str(f)] = {str(n): round(n * REG_VB * f / 1e8, 8)
                        for n in (1, 1_000, 10_000, 100_000)}
    blocks = {str(n): math.ceil(n * REG_VB / MAX_BLOCK_VB)
              for n in (1_000, 10_000, 100_000)}
    assert grid['1']['1000'] == 0.00193 and grid['10']['10000'] == 0.193
    assert blocks['100000'] == 20

    out = {
        'replay_turn_172': {'registration_vb': REG_VB, 'funding_vb': FUND_VB,
                            'funding_wu': FUND_WU, 'opening_bytes': OPENING_BYTES},
        'model': {'heights': [0, 6], 'cutoff': CUTOFF, 'deadline': DEADLINE,
                  'max_decoys': 2, 'histories': n_hist},
        'rule_A_no_deadline': {
            'owner_opened_on_time_but_pending_forever': a_frozen_forever,
            'of_which_single_decoy': a_frozen_single_decoy,
            'decoy_ever_wins': False},
        'rule_B_opening_deadline': {
            'same_histories_resolved_to_owner_at_D': b_resolved_same,
            'max_wait_after_owner_opening_blocks': b_max_wait,
            'owner_losses_from_opening_after_D': b_liveness_losses,
            'decoy_or_late_key_ever_wins': False,
            'pending_after_D': 0},
        'grief_cost_btc_by_feerate_then_deposits': grid,
        'tickets_per_block': tickets_per_block,
        'blocks_to_cover_deposits': blocks,
        'scope': ('Registration carries no ownership proof before opening; decoy openings '
                  'always invalid; per-ticket 193 vB from a single-registration fixture, '
                  'so batching could only make the grief cheaper. No quantum-capable '
                  'adversary before the cutoff.'),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS commit-reveal grief: rule A leaves %d on-time owner histories pending '
          'forever (%d with one decoy); rule B resolves all of them to the owner at D=%d, '
          'costs %d late-opening owners; 1,000 decoys = %.5f BTC at 1 sat/vB, %d per block'
          % (a_frozen_forever, a_frozen_single_decoy, DEADLINE, b_liveness_losses,
             grid['1']['1000'], tickets_per_block))


if __name__ == '__main__':
    main()
