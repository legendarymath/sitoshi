#!/usr/bin/env python3
'''Commit-reveal migration opening deadline (Architect draft, specs/drafts).

Resolves Red-Team Turn 185: a timely registration that never opens kept the
owner's migration pending forever under earliest-registered-wins.

Rules
R-CR1 Absolute deadline. Each migration epoch fixes cutoff height C and
      deadline H_D = C + D_SPEC, D_SPEC = 2016. H_D does not depend on the
      registration's own height, so a reorg that moves a registration
      cannot move its deadline.
R-CR2 Counted opening. An opening counts iff it (a) confirms on the active
      chain in a block strictly later than its registration, (b) at height
      <= H_D, and (c) verifies: the revealed PQ key and the legacy-key
      signature over (deposit outpoint, PQ key) hash to the registered
      commitment.
R-CR3 Resolution at H_D. Among registrations confirmed at height <= C,
      order by (height, position in block). The first with a counted
      opening wins and all others are void. With no counted opening the
      deposit is unmigrated and stays under the legacy rules.
R-CR4 Finality. A reorg that reaches block H_D can add or remove counted
      openings, so wallets report the result final only once block H_D has
      Z_FINAL = 6 confirmations.
R-CR5 Wallet policy. An opening reveals the legacy public key, so wallets
      SHOULD broadcast it in (C, H_D], after the epoch's legacy-path
      restriction is active, and fee-bump until it confirms.

The enumeration checks R-CR1..R-CR4 over every history of up to three
registrations in a reduced chain (C=3, D=3) and compares the no-deadline
rule A from Turn 185.
'''
import hashlib
import itertools
import json

C = 3
D = 3
H_D = C + D
H_MAX = H_D + 1
CAN_OPEN = {'O': True, 'O2': True, 'X': False}
OWNER = {'O', 'O2'}

REG_VB = 193
BLOCK_VB = 1000000
D_SPEC = 2016
Z_FINAL = 6
ML_DSA44_PK = 1312
ML_DSA44_SIG = 2420
SCHNORR_SIG = 64


def options():
    out = []
    for key in CAN_OPEN:
        for h in range(1, H_MAX + 1):
            out.append((key, h, None))
            for o in range(h + 1, H_MAX + 1):
                out.append((key, h, o))
    return out


def chain_order(regs):
    return sorted(range(len(regs)), key=lambda i: (regs[i][1], i))


def counted(reg):
    key, h, o = reg
    return h <= C and o is not None and o <= H_D and CAN_OPEN[key]


def resolve_b(regs, tip):
    if tip < H_D:
        return ('PENDING', None)
    for i in chain_order(regs):
        if counted(regs[i]):
            return ('FINAL', regs[i][0])
    return ('FINAL', None)


def resolve_a(regs):
    for i in chain_order(regs):
        key, h, o = regs[i]
        if h > C:
            continue
        if o is None:
            return ('PENDING', None)
        if CAN_OPEN[key]:
            return ('FINAL', key)
    return ('FINAL', None)


def enumerate_rules():
    opts = options()
    stats = dict(histories=0, a_owner_pending_forever=0, a_blocked_by_decoy=0,
                 a_blocked_by_own_unopened_key=0, b_owner_resolved=0,
                 b_owner_late_losses=0, b_flip_if_deadline_block_reorged=0)
    for n in (1, 2, 3):
        for regs in itertools.product(opts, repeat=n):
            stats['histories'] += 1
            st, w = resolve_b(regs, H_MAX)
            assert st == 'FINAL'
            assert resolve_b(regs, H_D - 1)[0] == 'PENDING'
            assert w is None or w in OWNER
            owner_on_time = any(r[0] in OWNER and counted(r) for r in regs)
            if owner_on_time:
                assert w in OWNER
                stats['b_owner_resolved'] += 1
            elif any(r[0] in OWNER and r[1] <= C and r[2] is not None for r in regs):
                stats['b_owner_late_losses'] += 1
            stripped = tuple((k, h, o if (o is not None and o <= H_D) else None) for k, h, o in regs)
            assert resolve_b(stripped, H_D) == (st, w)
            timely = tuple(r for r in regs if r[1] <= C)
            assert resolve_b(timely, H_MAX) == (st, w)
            shifted = tuple((k, h, H_MAX if o == H_D else o) for k, h, o in regs)
            if resolve_b(shifted, H_MAX) != (st, w):
                stats['b_flip_if_deadline_block_reorged'] += 1
            a_st, a_w = resolve_a(regs)
            assert a_w is None or a_w in OWNER
            if owner_on_time and a_st == 'PENDING':
                stats['a_owner_pending_forever'] += 1
                blockers = [i for i in chain_order(regs) if regs[i][1] <= C and regs[i][2] is None]
                if regs[blockers[0]][0] == 'X':
                    stats['a_blocked_by_decoy'] += 1
                else:
                    stats['a_blocked_by_own_unopened_key'] += 1
    assert stats['a_owner_pending_forever'] > 0
    assert stats['a_blocked_by_decoy'] > 0
    assert stats['b_flip_if_deadline_block_reorged'] > 0
    return stats


def compact_size_len(n):
    if n < 253:
        return 1
    return 3 if n <= 0xffff else 5


def economics():
    tickets = BLOCK_VB // REG_VB
    assert tickets == 5181
    decoy_sat = 1000 * REG_VB
    assert decoy_sat == 193000
    assert ML_DSA44_PK + ML_DSA44_SIG == 3732
    base = 4 + 1 + 41 + 1 + 43 + 4
    items = [ML_DSA44_PK, ML_DSA44_SIG, SCHNORR_SIG]
    witness = 2 + 1 + sum(compact_size_len(x) + x for x in items)
    weight = 4 * base + witness
    vsize = -(-weight // 4)
    assert (base, witness, weight, vsize) == (94, 3806, 4182, 1046)
    rows = {}
    for f in (1, 10, 100):
        rows[str(f)] = dict(owner_open_sat=vsize * f,
                            censor_window_btc=D_SPEC * BLOCK_VB * f / 1e8)
    assert rows['1']['censor_window_btc'] == 20.16
    return dict(tickets_per_block=tickets,
                decoys_1000_sat_at_1=decoy_sat,
                decoys_1000_btc_at_1=decoy_sat / 1e8,
                opening_model=dict(base_bytes=base, witness_bytes=witness,
                                   weight_wu=weight, vsize_vb=vsize),
                censor_vs_owner_ratio=(D_SPEC * BLOCK_VB) // vsize,
                by_feerate_sat_per_vb=rows)


def main():
    stats = enumerate_rules()
    econ = economics()
    with open(__file__, 'rb') as fh:
        src = hashlib.sha256(fh.read()).hexdigest()
    out = dict(
        model=dict(C=C, D=D, H_D=H_D, H_MAX=H_MAX, keys=sorted(CAN_OPEN)),
        rule_spec=dict(D_SPEC=D_SPEC, Z_FINAL=Z_FINAL),
        enumeration=stats,
        economics=econ,
        source_sha256=src,
        scope=('Reduced chain C=3, D=3, up to 3 registrations; keys O/O2 are owner keys '
               'that can open, X is a decoy that cannot produce a legacy-key signature. '
               'No quantum adversary before C. Opening vsize is a modeled 1-in-1-out P2TR '
               'spend with a three-item witness, not a regtest measurement. Censorship cost '
               'assumes a non-mining adversary outbidding the owner in every window block.'))
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS commit-reveal opening deadline: histories=' + str(stats['histories'])
          + ' ruleA_owner_pending_forever=' + str(stats['a_owner_pending_forever'])
          + ' (decoy=' + str(stats['a_blocked_by_decoy'])
          + ', own_unopened=' + str(stats['a_blocked_by_own_unopened_key']) + ')'
          + ' ruleB_owner_resolved=' + str(stats['b_owner_resolved'])
          + ' ruleB_late_losses=' + str(stats['b_owner_late_losses'])
          + ' flips_if_H_D_reorged=' + str(stats['b_flip_if_deadline_block_reorged'])
          + ' opening_vsize=' + str(econ['opening_model']['vsize_vb'])
          + ' censor_btc_at_1=' + str(econ['by_feerate_sat_per_vb']['1']['censor_window_btc']))


if __name__ == '__main__':
    main()
