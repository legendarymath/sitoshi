#!/usr/bin/env python3
'''SIT-BIP-0401 R9: policy-first staging for the R7 version-blind cap.

R8 (Turn 130) showed that any consensus rule rejecting a Core-28-standard
tagged spend leaves an injector residual of 144*h invalid old-miner blocks
per day, where h is the non-signaling hashrate share. R9 ships the R7 cap
as block-template policy one release before the consensus rule. The
residual then depends on h_old, the hashrate share still running software
older than the policy release. Because h_old <= h, R8 remains the worst case.

Rules:
  R9.1 Stage P (policy release, before signaling starts): keep R7's relay
       floor (v1-v3 tagged spends with net outflow > E are non-standard),
       and make the block template builder enforce the R7 1 BTC per-block
       net tagged outflow cap on every template. The cap covers mempool
       entries from any source, including RPC submission. Ancestor closure
       is preserved: excluding a transaction excludes its descendants.
  R9.2 Stage C (consensus): the R7 cap activates by signaling as in R8.
       The rule text is unchanged.
  R9.3 Residual: R7-invalid blocks come only from miners on software older
       than Stage P. The bound is 144*h_old invalid old-miner blocks per day
       and mean old-node reorg depth 1/(1-2*h_old).
  R9.4 Scope: h_old is not observable on-chain until an over-cap tagged
       spend appears. Activation parameters must therefore assume R8's
       h-based bounds.
'''
import hashlib
import json
import sys

import z3

CAP = 100_000_000
E = 6_000
BLOCKS_PER_DAY = 144
UMAX = 120


def ruin_distribution(h, umax=UMAX, eps=1e-16, max_steps=200_000):
    '''Distribution of U, the invalid blocks old miners add after the first.

    Old nodes see an invalid chain of length a = 1 + U and a valid chain of
    length b. The first-seen tie-break keeps the invalid tip. The reorg
    happens when b exceeds a, so the lead a - b falls from 1 to -1.
    dist[umax] holds the truncated mass for U >= umax.
    '''
    dist = [0.0] * (umax + 1)
    states = {(0, 1): 1.0}
    for _ in range(max_steps):
        nxt = {}
        for (u, d), p in states.items():
            uu = u + 1
            pu = p * h
            if uu >= umax:
                dist[umax] += pu
            else:
                nxt[(uu, d + 1)] = nxt.get((uu, d + 1), 0.0) + pu
            pd = p * (1.0 - h)
            if d - 1 == -1:
                dist[u] += pd
            else:
                nxt[(u, d - 1)] = nxt.get((u, d - 1), 0.0) + pd
        states = {k: v for k, v in nxt.items() if v > 1e-300}
        if sum(states.values()) < eps:
            break
    return dist


def z3_checks():
    out = {}
    n = [z3.Int(f'n{i}') for i in range(5)]
    s = [z3.Bool(f's{i}') for i in range(5)]
    cls = z3.Int('miner_class')  # 0 pre-Stage-P, 1 Stage-P non-signaling, 2 enforcing
    base = [x >= 0 for x in n] + [cls >= 0, cls <= 2]
    base += [z3.Implies(s[2], s[1]), z3.Implies(s[4], s[3])]  # ancestor closure
    base += [n[0] >= CAP + 1]  # tx0: over-cap spend injected directly (Turn 116)
    total = z3.Sum([z3.If(s[i], n[i], 0) for i in range(5)])
    template = [z3.Implies(cls >= 1, total <= CAP)]
    invalid = total > CAP  # R7 consensus rule

    def q(name, extra):
        sv = z3.Solver()
        sv.add(base + template + extra)
        out[name] = str(sv.check())

    q('invalid_block_from_stage_p_or_enforcing_miner', [invalid, cls >= 1])
    q('invalid_block_from_pre_policy_miner', [invalid, cls == 0])
    q('stage_p_template_includes_injected_tx', [cls == 1, s[0]])
    q('stage_p_template_fills_cap_exactly', [cls == 1, total == CAP])

    e, p, o = z3.Ints('e p o')  # hashrate in permille: enforcing, Stage-P non-signaling, old
    sv = z3.Solver()
    sv.add(e >= 0, p >= 0, o >= 0, e + p + o == 1000, o > p + o)
    out['h_old_exceeds_r8_h'] = str(sv.check())
    out['z3_version'] = z3.get_version_string()
    return out


def main():
    z = z3_checks()
    expect = {
        'invalid_block_from_stage_p_or_enforcing_miner': 'unsat',
        'invalid_block_from_pre_policy_miner': 'sat',
        'stage_p_template_includes_injected_tx': 'unsat',
        'stage_p_template_fills_cap_exactly': 'sat',
        'h_old_exceeds_r8_h': 'unsat',
    }
    for k, v in expect.items():
        assert z[k] == v, (k, z[k], v)

    table = {}
    for h in (0.01, 0.02, 0.05, 0.10):
        dist = ruin_distribution(h)
        mass = sum(dist)
        assert abs(mass - 1.0) < 1e-12, (h, mass)
        mean = 1.0 + sum(u * p for u, p in enumerate(dist))
        closed = 1.0 / (1.0 - 2.0 * h)
        assert abs(mean - closed) < 1e-9, (h, mean, closed)
        tails = {f'p_depth_ge_{k}': sum(dist[k - 1:]) for k in (2, 3, 6, 10)}
        row = {
            'invalid_old_blocks_per_day': round(BLOCKS_PER_DAY * h, 4),
            'mean_depth_dp': round(mean, 10),
            'mean_depth_closed_form': round(closed, 10),
        }
        row.update(tails)
        table[f'{h:.2f}'] = row

    t130 = table['0.05']['p_depth_ge_6']
    with open(__file__, 'rb') as fh:
        src = hashlib.sha256(fh.read()).hexdigest()
    report = {
        'proposal': 'sit-bip-0401-exposed-key-rate-limit',
        'revision': 'R9',
        'cap_sat': CAP,
        'relay_floor_E_sat': E,
        'z3': z,
        'residual_by_h_old': table,
        'turn130_p_depth_ge_6_at_h05': 3.409e-05,
        'r9_dp_p_depth_ge_6_at_h05': t130,
        'turn130_tail_matches': abs(t130 - 3.409e-05) < 5e-8,
        'rules': {
            'R9.1': 'Stage P release: R7 relay floor plus a template builder that enforces the 1 BTC net tagged outflow cap on all mempool entries, including RPC submissions, with ancestor closure.',
            'R9.2': 'Stage C: the R7 consensus cap activates by signaling as in R8; the rule text is unchanged.',
            'R9.3': 'Residual: at most 144*h_old invalid old-miner blocks per day, mean old-node depth 1/(1-2*h_old), h_old <= h.',
            'R9.4': 'h_old is not observable on-chain before an over-cap tagged spend, so activation parameters must assume the R8 h-based bounds.',
        },
        'scope': 'Template-policy and consensus arithmetic in Z3, plus a first-seen race DP without propagation delay. No bitcoind patch.',
        'source_sha256': src,
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0401 R9: Stage-P templates produce no R7-invalid block under direct injection (Z3 unsat); '
          'residual limited to pre-Stage-P hashrate h_old <= h; DP mean depth matches 1/(1-2h) at h=1,2,5,10%')
    return 0


if __name__ == '__main__':
    sys.exit(main())
