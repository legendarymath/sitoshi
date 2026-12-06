#!/usr/bin/env python3
'''Red-Team 0413-R86-F1 -- R8.6 lineage ids (m, i) can be bent by the host.

Target: specs/drafts/sit_bip_0413_r8_6_chain_anchored_lineage.py (Turn 1385).

R8.6.3 names a lineage L = (m, i): the height and block position of the signer's
anchor self-spend. R8.6.5 recovers coins by scanning the chain and recomputing
(m, i) from where the anchor actually sits. Three host-driven gaps:

 F1  Position is not committed uniquely by a Bitcoin Merkle branch.
     F1a  where a level has an odd node count, the last node is paired with itself,
          so the left/right bit at that level can be flipped and the same branch still
          reaches the same root (CVE-2012-2459 shape).
     F1b  a verifier that takes an integer index (like Core's
          ComputeMerkleRootFromBranch) ignores bits above the branch length, so
          i + t*2^depth also verifies.
     The signer cannot tell, derives keys under (m, i'), and the scan, which uses
     the real i, never finds them: stranded on signer loss.
 F2  R8.6.4 applies R8.5 rotation h = max(tip, d+1) to a NEW lineage, which has no d.
     A host reporting tip < m puts the first epoch below the scan floor m: stranded.
 F3  Nothing binds m. If the host supplies m, two devices on one seed can be given
     the same L; with a stale tip their one-time keys are identical (double-sign).

Proposed errata R8.6.7 (0 consensus bytes):
  (a) lineage id L = wtxid of the anchor the signer itself signed (hedged, so it is
      unique per device); position no longer an input;
  (b) first epoch floor d := m + K - 1, with m read from the BIP-34 height in the
      coinbase that the SPV bundle already carries for the witness commitment;
  (c) if any position is kept, reject index >= 2^len(branch) and any step with
      bit = 1 and sibling == node.

The audit imports the draft's own epoch_secret/head_script/marker_script/scan.
'''
import hashlib, hmac, importlib.util, json, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs' / 'drafts' / 'sit_bip_0413_r8_6_chain_anchored_lineage.py'
RESERVED = b'\x00' * 32
M = 10
K = 6
TIP = 40
N_BRUTE = range(2, 65)
N_PANEL = [2, 3, 4, 5, 6, 7, 8, 9, 100, 255, 256, 1000, 2001, 3000, 4095, 4096]
N_STRAND = [3, 5, 6, 7, 101, 3001]


def load_draft():
    spec = importlib.util.spec_from_file_location('r86_draft', DRAFT)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def dsha(b):
    return hashlib.sha256(hashlib.sha256(b).digest()).digest()


def make_leaves(n):
    out = [b'\x00' * 32]  # coinbase wtxid is all-zero in the witness tree
    for i in range(1, n):
        out.append(hashlib.sha256(b'R86F1/wtxid' + n.to_bytes(4, 'big') + i.to_bytes(4, 'big')).digest())
    return out


def levels(leaves):
    lv = [list(leaves)]
    while len(lv[-1]) > 1:
        cur = lv[-1]
        if len(cur) % 2:
            cur = cur + [cur[-1]]
        lv.append([dsha(cur[i] + cur[i + 1]) for i in range(0, len(cur), 2)])
    return lv


def branch(lv, idx):
    out = []
    for cur in lv[:-1]:
        sib = idx ^ 1
        out.append(cur[sib] if sib < len(cur) else cur[idx])
        idx >>= 1
    return out


def root_from_branch(leaf, br, idx):
    h = leaf
    for s in br:
        h = dsha(s + h) if idx & 1 else dsha(h + s)
        idx >>= 1
    return h


def naive_accepts(wtxid, idx, br, commit):
    return dsha(root_from_branch(wtxid, br, idx) + RESERVED) == commit


def canonical_accepts(wtxid, idx, br, commit):
    if idx >> len(br):
        return False
    h, i = wtxid, idx
    for s in br:
        if i & 1:
            if s == h:
                return False
            h = dsha(s + h)
        else:
            h = dsha(h + s)
        i >>= 1
    return dsha(h + RESERVED) == commit


def dup_aliases(n, idx):
    flips, size, p, k = [], n, idx, 0
    while size > 1:
        if size % 2 == 1 and p == size - 1:
            flips.append(k)
        p >>= 1
        size = (size + 1) // 2
        k += 1
    out = []
    for mask in range(1, 1 << len(flips)):
        a = idx
        for t, kk in enumerate(flips):
            if mask >> t & 1:
                a ^= 1 << kk
        out.append(a)
    return sorted(out)


def merkle_audit():
    brute_ok, brute_cases = True, 0
    for n in N_BRUTE:
        leaves = make_leaves(n)
        lv = levels(leaves)
        root, depth = lv[-1][0], len(lv) - 1
        for j in range(n):
            br = branch(lv, j)
            if root_from_branch(leaves[j], br, j) != root:
                brute_ok = False
            brute = sorted(a for a in range(1 << depth) if a != j and root_from_branch(leaves[j], br, a) == root)
            brute_cases += 1
            if brute != dup_aliases(n, j):
                brute_ok = False
    panel = []
    totals = dict(real=0, real_naive=0, real_canon=0, dup_alias=0, dup_naive=0, dup_canon_rej=0,
                  dup_below_n=0, hb=0, hb_naive=0, hb_canon_rej=0)
    for n in N_PANEL:
        leaves = make_leaves(n)
        lv = levels(leaves)
        root, depth = lv[-1][0], len(lv) - 1
        commit = dsha(root + RESERVED)
        aliased_tx = 0
        for j in range(n):
            br = branch(lv, j)
            totals['real'] += 1
            totals['real_naive'] += naive_accepts(leaves[j], j, br, commit)
            totals['real_canon'] += canonical_accepts(leaves[j], j, br, commit)
            al = dup_aliases(n, j)
            if al:
                aliased_tx += 1
            for a in al:
                totals['dup_alias'] += 1
                totals['dup_below_n'] += a < n
                totals['dup_naive'] += naive_accepts(leaves[j], a, br, commit)
                totals['dup_canon_rej'] += not canonical_accepts(leaves[j], a, br, commit)
            hb = j + (1 << depth)
            totals['hb'] += 1
            totals['hb_naive'] += naive_accepts(leaves[j], hb, br, commit)
            totals['hb_canon_rej'] += not canonical_accepts(leaves[j], hb, br, commit)
        panel.append({'n_tx': n, 'depth': depth, 'branch_B': 32 * depth,
                      'positions_with_dup_alias': aliased_tx,
                      'fraction_dup_aliased': round(aliased_tx / n, 6)})
    return brute_ok, brute_cases, panel, totals


def efix(k, wtxid, h):
    return hmac.new(k, b'SIT0413/epoch-w' + wtxid + h.to_bytes(4, 'big'), hashlib.sha256).digest()


def build_chain(draft, k, n, j, dev_scripts):
    blocks = [[] for _ in range(TIP + 1)]

    def add(hgt, ins, outs, wtxid=None):
        txid = draft.H(b'tx', hgt, len(blocks[hgt]), *ins, *outs)
        blocks[hgt].append({'txid': txid, 'ins': ins, 'outs': outs,
                            'wtxid': wtxid if wtxid is not None else draft.H(b'w', txid)})
        return txid

    leaves = make_leaves(n)
    op0 = None
    for hgt in range(TIP + 1):
        if hgt == M:
            for pos in range(n):
                if pos == j:
                    add(M, [op0], [draft.marker_script(k, op0)], wtxid=leaves[j])
                else:
                    add(M, [], [draft.H(b'filler', M, pos)])
        else:
            add(hgt, [], [draft.H(b'filler', hgt)])
        if hgt == 4:
            c0 = add(4, [], [draft.head_script(draft.epoch_secret(k, draft.L0, 3), 0)])
            op0 = c0 + (0).to_bytes(4, 'little')
    dev_ops = []
    for hgt, script in dev_scripts:
        t = add(hgt, [], [script])
        dev_ops.append(t + (0).to_bytes(4, 'little'))
    return blocks, dev_ops, leaves[j]


def scan_fix(draft, k, blocks, tip):
    outs, spends = {}, {}
    for hgt, blk in enumerate(blocks):
        for pos, tx in enumerate(blk):
            for v, sc in enumerate(tx['outs']):
                outs.setdefault(sc, []).append(tx['txid'] + v.to_bytes(4, 'little'))
            for op in tx['ins']:
                spends[op] = (hgt, pos, tx)
    queue, found, idx = [('L0', None, 0)], set(), 0
    while idx < len(queue):
        kind, w, start = queue[idx]
        idx += 1
        for h in range(start, tip + 1):
            e = draft.epoch_secret(k, draft.L0, h) if kind == 'L0' else efix(k, w, h)
            for jj in range(4):
                for op in outs.get(draft.head_script(e, jj), []):
                    found.add(op)
                    if op in spends:
                        sh, spos, stx = spends[op]
                        if stx['outs'] and stx['outs'][0] == draft.marker_script(k, op):
                            found.add(stx['txid'] + (0).to_bytes(4, 'little'))
                            item = ('W', stx['wtxid'], sh)
                            if item not in queue:
                                queue.append(item)
    return found


def epochs_as_written(host_tips):
    e0 = max(host_tips[0], -1 + 1)          # R8.6.4: new lineage, no d
    e1 = max(host_tips[1], e0 + 1)
    return e0, e1


def epochs_fixed(host_tips):
    d = M + K - 1                            # R8.6.7(b): floor at BIP-34 height m + K
    e0 = max(host_tips[0], d + 1)
    e1 = max(host_tips[1], e0 + 1)
    return e0, e1


def placements(e0, e1):
    return [(M + 8, e0, 0), (M + 9, e0, 1), (M + 13, e1, 0), (M + 14, e1, 2)]


def strand_audit(draft, k):
    honest_tips, stale_tips = (M + K, M + K + 5), (3, 5)
    rows, ok = [], True
    for n in N_STRAND:
        j = next(x for x in range(1, n) if dup_aliases(n, x))
        depth = len(levels(make_leaves(n))) - 1
        cases = {
            'honest': ((M, j), honest_tips),
            'F1a_dup_alias': ((M, dup_aliases(n, j)[0]), honest_tips),
            'F1b_highbit_alias': ((M, j + (1 << depth)), honest_tips),
            'F2_stale_tip': ((M, j), stale_tips),
        }
        row = {'n_tx': n, 'anchor_pos': j}
        for name, (lin, tips) in cases.items():
            e0, e1 = epochs_as_written(tips)
            scripts = [(hgt, draft.head_script(draft.epoch_secret(k, lin, e), jj)) for hgt, e, jj in placements(e0, e1)]
            blocks, dev_ops, _ = build_chain(draft, k, n, j, scripts)
            lins, found, _ = draft.scan(k, blocks, TIP)
            got = len(set(dev_ops) & found)
            row[name] = {'claimed_lineage': list(lin), 'epochs': [e0, e1], 'device_coins_found': got,
                         'scan_lineages': [list(x) for x in lins]}
        for name, tips in (('fix_F1_any_alias', honest_tips), ('fix_F2_stale_tip', stale_tips)):
            wtxid = make_leaves(n)[j]
            e0, e1 = epochs_fixed(tips)
            scripts = [(hgt, draft.head_script(efix(k, wtxid, e), jj)) for hgt, e, jj in placements(e0, e1)]
            blocks, dev_ops, _ = build_chain(draft, k, n, j, scripts)
            got = len(set(dev_ops) & scan_fix(draft, k, blocks, TIP))
            row[name] = {'epochs': [e0, e1], 'device_coins_found': got}
        ok &= row['honest']['device_coins_found'] == 4
        ok &= row['honest']['scan_lineages'] == [[0, 0], [M, j]]
        ok &= row['F1a_dup_alias']['device_coins_found'] == 0
        ok &= row['F1b_highbit_alias']['device_coins_found'] == 0
        ok &= row['F2_stale_tip']['device_coins_found'] == 0
        ok &= row['fix_F1_any_alias']['device_coins_found'] == 4
        ok &= row['fix_F2_stale_tip']['device_coins_found'] == 4
        rows.append(row)
    return ok, rows


def collision_audit(draft, k):
    la, lb_real = (M, 2), (M + 10, 2)
    ea = epochs_as_written((M + K, M + K + 5))[0]
    sa = {draft.head_script(draft.epoch_secret(k, la, ea), jj) for jj in range(4)}
    eb = epochs_as_written((ea, ea + 5))[0]          # host replays A's tip to B
    sb_unbound = {draft.head_script(draft.epoch_secret(k, la, eb), jj) for jj in range(4)}
    sb_bound = {draft.head_script(draft.epoch_secret(k, lb_real, eb), jj) for jj in range(4)}
    wa = hashlib.sha256(b'hedged-anchor-A').digest()
    wb = hashlib.sha256(b'hedged-anchor-B').digest()
    fa = {draft.head_script(efix(k, wa, ea), jj) for jj in range(4)}
    fb = {draft.head_script(efix(k, wb, max(eb, M + 10 + K)), jj) for jj in range(4)}
    return {'unbound_m_identical_head_scripts_of_4': len(sa & sb_unbound),
            'bip34_bound_m_identical_of_4': len(sa & sb_bound),
            'fix_wtxid_lineage_identical_of_4': len(fa & fb),
            'device_A_lineage': list(la), 'device_B_real_lineage': list(lb_real), 'epoch': ea}


def z3_checks():
    from z3 import Int, Bool, Solver, And, Not, If, BoolVal

    def run(*cs):
        s = Solver()
        s.add(*cs)
        return str(s.check())

    r = {}
    tip, d, h, m, kk = Int('tip'), Int('d'), Int('h'), Int('m'), Int('K')
    r['f2_unfloored_first_epoch_below_anchor'] = run(m >= 1, tip >= 0, d == -1, h == If(tip > d + 1, tip, d + 1), h < m)
    r['fix_floored_first_epoch_below_anchor'] = run(m >= 1, kk == 6, tip >= 0, d == m + kk - 1, h == If(tip > d + 1, tip, d + 1), h < m)
    ma, mb, cb, ia, ib = Int('mA'), Int('mB'), Int('cB'), Int('iA'), Int('iB')
    r['f3_unbound_height_lineage_collision'] = run(ma >= 1, mb >= 1, ma != mb, ia >= 1, ib == ia, cb == ma)
    r['f3_bip34_bound_lineage_collision'] = run(ma >= 1, mb >= 1, ma != mb, ia >= 1, ib == ia, cb == mb, cb == ma)
    wa, wb, la, lb = Int('wA'), Int('wB'), Int('LA'), Int('LB')
    r['fix_wtxid_lineage_collision'] = run(wa != wb, la == wa, lb == wb, la == lb)
    dup, sib_eq, bit = Bool('dup'), Bool('sib_eq'), Bool('bit')
    real_bit = BoolVal(False)  # a duplicated lone-last node is always the left child
    r['f1a_naive_accepts_flipped_bit'] = run(dup, sib_eq == dup, bit != real_bit)
    r['fix_canonical_rejects_flipped_bit'] = run(dup, sib_eq == dup, bit != real_bit, Not(And(bit, sib_eq)))
    depth, idx, t, idx2 = Int('depth'), Int('idx'), Int('t'), Int('idx2')
    r['f1b_naive_highbit_alias'] = run(depth == 12, idx >= 0, idx < 4096, t >= 1, idx2 == idx + 4096 * t)
    r['fix_range_check_rejects_highbit'] = run(depth == 12, idx >= 0, idx < 4096, t >= 1, idx2 == idx + 4096 * t, idx2 < 4096)
    return r


Z3_EXPECT = {
    'f2_unfloored_first_epoch_below_anchor': 'sat',
    'fix_floored_first_epoch_below_anchor': 'unsat',
    'f3_unbound_height_lineage_collision': 'sat',
    'f3_bip34_bound_lineage_collision': 'unsat',
    'fix_wtxid_lineage_collision': 'unsat',
    'f1a_naive_accepts_flipped_bit': 'sat',
    'fix_canonical_rejects_flipped_bit': 'unsat',
    'f1b_naive_highbit_alias': 'sat',
    'fix_range_check_rejects_highbit': 'unsat',
}


def main():
    t0 = time.time()
    draft = load_draft()
    k = hashlib.sha256(b'sitoshi-r86-f1-redteam-seed').digest()
    brute_ok, brute_cases, panel, mt = merkle_audit()
    strand_ok, strand_rows = strand_audit(draft, k)
    coll = collision_audit(draft, k)
    z = z3_checks()
    checks = {
        'analytic_dup_aliases_match_bruteforce': brute_ok,
        'all_real_proofs_accepted_naive': mt['real_naive'] == mt['real'],
        'all_real_proofs_accepted_canonical': mt['real_canon'] == mt['real'],
        'dup_aliases_exist': mt['dup_alias'] > 0,
        'dup_aliases_all_beyond_real_count': mt['dup_below_n'] == 0,
        'dup_aliases_accepted_naive': mt['dup_naive'] == mt['dup_alias'],
        'dup_aliases_rejected_canonical': mt['dup_canon_rej'] == mt['dup_alias'],
        'highbit_aliases_accepted_naive': mt['hb_naive'] == mt['hb'],
        'highbit_aliases_rejected_canonical': mt['hb_canon_rej'] == mt['hb'],
        'draft_scan_strands_F1_F2_and_fix_recovers': strand_ok,
        'f3_unbound_collides_4_of_4': coll['unbound_m_identical_head_scripts_of_4'] == 4,
        'f3_bound_and_fix_no_collision': coll['bip34_bound_m_identical_of_4'] == 0 and coll['fix_wtxid_lineage_identical_of_4'] == 0,
        'z3_expected': all(z[key] == val for key, val in Z3_EXPECT.items()),
    }
    status = 'PASS' if all(checks.values()) else 'FAIL'
    out = {
        'finding': '0413-R86-F1',
        'target': 'specs/drafts/sit_bip_0413_r8_6_chain_anchored_lineage.py',
        'verdict': 'REPRODUCED' if status == 'PASS' else 'NOT_REPRODUCED',
        'status': status,
        'checks': checks,
        'merkle': {'bruteforce_positions_checked': brute_cases, 'totals': mt, 'panel': panel},
        'stranding': strand_rows,
        'collision_F3': coll,
        'z3': z,
        'z3_expected': Z3_EXPECT,
        'draft_model_gap': 'evaluate() gives every new lineage the epochs (m, m+1) regardless of the host tip, and takes (m, pos) from the honest slot counter, so neither a host-chosen position nor a stale tip on a fresh lineage is modelled.',
        'required_fix': 'R8.6.7 (wallet rules, 0 consensus bytes): (a) L = wtxid of the signer-signed anchor; scanners compute it from the spending transaction; (b) first epoch floor d := m+K-1 with m taken from the BIP-34 coinbase height in the SPV bundle (the bundle already needs the coinbase for the witness commitment); (c) if a position is still used anywhere, reject index >= 2^len(branch) and any step with bit=1 and sibling==node.',
        'scope': 'Witness trees are real double-SHA256 Bitcoin Merkle trees over fixture wtxids (coinbase leaf zero) with the BIP-141 commitment SHA256d(root||reserved). Chains and scans use the draft functions unmodified. The coinbase txid branch and BIP-34 parsing are not built; F3 assumes, as the draft text allows, that m reaches the signer from the host. Head keys are HMAC-only, as in the draft.',
        'runtime_s': round(time.time() - t0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    s0 = strand_rows[0]
    print('%s: 0413-R86-F1 %s; dup aliases %d (naive accepts %d, canonical rejects %d); high-bit aliases %d (naive accepts %d, canonical rejects %d); draft scan device coins honest/F1a/F1b/F2 = %d/%d/%d/%d of 4 at n=%d, fix %d/%d; F3 identical head scripts unbound %d/4, bound %d/4, wtxid-fix %d/4; Z3 %d/%d as expected' % (
        status, out['verdict'], mt['dup_alias'], mt['dup_naive'], mt['dup_canon_rej'], mt['hb'], mt['hb_naive'], mt['hb_canon_rej'],
        s0['honest']['device_coins_found'], s0['F1a_dup_alias']['device_coins_found'], s0['F1b_highbit_alias']['device_coins_found'],
        s0['F2_stale_tip']['device_coins_found'], s0['n_tx'], s0['fix_F1_any_alias']['device_coins_found'], s0['fix_F2_stale_tip']['device_coins_found'],
        coll['unbound_m_identical_head_scripts_of_4'], coll['bip34_bound_m_identical_of_4'], coll['fix_wtxid_lineage_identical_of_4'],
        sum(z[key] == val for key, val in Z3_EXPECT.items()), len(Z3_EXPECT)))
    sys.exit(0 if status == 'PASS' else 1)


if __name__ == '__main__':
    main()
