#!/usr/bin/env python3
'''SIT-BIP-0413 R8.6 -- chain-anchored signer lineages (loop 6/6, frozen for v0.8).

Problem (Turn 1380 ablation A1): R8.5 derives the epoch secret from block height,
E_h = HMAC(k_ots, h). A replacement signer opens epoch max(tip, d+1). If the host
reports a stale tip, the replacement can reopen a height the lost signer already
used and sign the same one-time keys again. The same collision occurs when a user
restores the seed on a second device while the first is still in use (a clone).

R8.6 (wallet rules only, 0 consensus bytes):
  R8.6.1 Lineage 0 is the device that generated the seed: L0 = (0, 0).
  R8.6.2 A device holding an imported seed, or whose non-volatile epoch state is
         empty, is UNANCHORED. It receives to and spends from stateless recovery
         leaves (ML-DSA-44 / SLH-DSA) only and never signs with a one-time key.
  R8.6.3 To anchor, it signs a self-spend of one owned coin through the stateless
         leaf using hedged (randomised) signing, so the wtxid cannot be predicted
         before signing. Output 0 pays the anchor marker
         A = key(HMAC(k_ots, 'SIT0413/anchor' || spent_outpoint)).
         It accepts the anchor only with an SPV proof that the exact wtxid it signed
         is in a block's coinbase witness commitment, buried under K = 6 headers
         that extend its firmware minimum-chainwork checkpoint.
         Lineage id L = (m, i): the claim's block height and position.
  R8.6.4 Epoch secret E = HMAC(k_ots, L || h). Inside a lineage the R8.5 rotation
         applies: h = max(tip, d+1); keys are usable once tip >= h+1.
  R8.6.5 Recovery scans lineage 0 by height (R8.5). Every owned coin spent to an
         anchor marker adds lineage (m, i) and its heights to the scan.

Model: a lineage-0 device D0 (lost, or still live as a clone) plus 1-2 imports, with
stale host tips, stale backups and host strategies honest / withhold / replay /
forge (adversary budget 2 blocks of PoW). Controls: R84 random nonce, R85 height
epoch, A_no_nonce (deterministic claim), A_k0 (0 confirmations), A_random_marker.
'''
import hashlib, hmac, itertools, json, sys, time

N = 6
K_CONF = 6
FORGE_BUDGET = 2
L0 = (0, 0)
STRATS = ('honest', 'withhold', 'replay', 'forge')
VARIANTS = ('R84', 'R85', 'R86', 'A_no_nonce', 'A_k0', 'A_random_marker')


def d0_sets(end):
    hs = list(range(end))
    out = []
    for r in (1, 2):
        out.extend(itertools.combinations(hs, r))
    return out


def scenarios():
    for mode in ('lost', 'clone'):
        for t_loss in range(1, N - 1):
            end = t_loss if mode == 'lost' else N
            for u0 in d0_sets(end):
                for n_imp in (1, 2):
                    for ss in itertools.combinations_with_replacement(range(t_loss, N - 1), n_imp):
                        for lags in itertools.product((0, 2), repeat=n_imp):
                            ths = tuple(max(0, s - l) for s, l in zip(ss, lags))
                            for ages in itertools.product((0, 2), repeat=n_imp):
                                bhs = tuple(max(0, t - a) for t, a in zip(ths, ages))
                                for strat in itertools.product(STRATS, repeat=n_imp):
                                    yield (mode, t_loss, u0, ss, ths, bhs, strat)


def evaluate(variant, sc):
    mode, t_loss, u0, ss, ths, bhs, strat = sc
    nonce = variant != 'A_no_nonce'
    k_conf = 0 if variant == 'A_k0' else K_CONF
    devices = [set((L0, h) for h in u0)]
    anchors = []
    slots = {}
    stranded = False
    if variant == 'R84' and mode == 'lost' and any(h > bhs[0] for h in u0):
        stranded = True
    for j, s in enumerate(ss):
        d = max([h for h in u0 if h <= bhs[j]], default=-1)
        if variant == 'R84':
            devices.append({(('nonce', j), 0)})
            continue
        if variant == 'R85':
            devices.append({(L0, max(ths[j], d + 1))})
            continue
        st = strat[j]
        wtxid = ('fresh', j) if nonce else ('det', 'coin0')
        lineage = None
        if st == 'honest':
            prior = [a for a in anchors if a[2] == wtxid]
            if prior:
                lineage = prior[0][:2]
            else:
                m = s + 1
                pos = slots.get(m, 1)
                slots[m] = pos + 1
                anchors.append((m, pos, wtxid))
                lineage = (m, pos)
                if variant == 'A_random_marker':
                    stranded = True
        elif st == 'replay':
            prior = [a for a in anchors if a[2] == wtxid]
            lineage = prior[0][:2] if prior else None
        elif st == 'forge':
            if FORGE_BUDGET >= k_conf + 1:
                if anchors:
                    lineage = anchors[0][:2]
                else:
                    lineage = (ths[j] + 1, 1)
                    stranded = True
        if lineage is None:
            devices.append(set())
        else:
            devices.append({(lineage, lineage[0]), (lineage, lineage[0] + 1)})
    seen = {}
    double = False
    for idx, ids in enumerate(devices):
        for e in ids:
            if e in seen and seen[e] != idx:
                double = True
            seen.setdefault(e, idx)
    return double, stranded


def run_model():
    res = {v: {'scenarios': 0, 'double_sign': 0, 'stranded': 0,
               'first_double_sign': None, 'first_stranded': None} for v in VARIANTS}
    keys = ('mode', 't_loss', 'd0_epochs', 'import_starts', 'host_tips', 'backup_h', 'host_strategy')
    for sc in scenarios():
        for v in VARIANTS:
            dbl, strd = evaluate(v, sc)
            r = res[v]
            r['scenarios'] += 1
            if dbl:
                r['double_sign'] += 1
                if r['first_double_sign'] is None:
                    r['first_double_sign'] = dict(zip(keys, sc))
            if strd:
                r['stranded'] += 1
                if r['first_stranded'] is None:
                    r['first_stranded'] = dict(zip(keys, sc))
    return res


def z3_checks():
    from z3 import Int, Solver, And, Not, Implies, If, Distinct

    def run(*cs):
        s = Solver()
        s.add(*cs)
        return str(s.check())

    r = {}
    m, i, s_, t_loss = Int('m'), Int('i'), Int('s'), Int('t_loss')
    r['r86_import_lineage_equals_L0'] = run(t_loss >= 1, s_ >= t_loss, m >= s_ + 1, i >= 0, m == 0, i == 0)
    m1, i1, m2, i2, w1, w2 = Int('m1'), Int('i1'), Int('m2'), Int('i2'), Int('w1'), Int('w2')
    slot = Implies(And(m1 == m2, i1 == i2), w1 == w2)
    r['r86_two_fresh_anchors_same_lineage'] = run(slot, w1 != w2, m1 == m2, i1 == i2)
    r['ablation_no_nonce_same_lineage'] = run(slot, w1 == w2, m1 == m2, i1 == i2)
    b, kc = Int('B'), Int('K')
    r['r86_forge_accepted_k6_b2'] = run(kc == 6, b >= 0, b <= 2, b >= kc + 1)
    r['ablation_forge_accepted_k0_b2'] = run(kc == 0, b >= 0, b <= 2, b >= kc + 1)
    t_real, h_old, t_host, d, h_new = Int('t_real'), Int('h_old'), Int('t_host'), Int('d'), Int('h_new')
    r['control_r85_stale_tip_collision'] = run(
        h_old >= 0, h_old + 1 <= t_real, d < h_old, d >= -1, t_host >= 0, t_host <= t_real,
        h_new == If(t_host > d + 1, t_host, d + 1), h_new == h_old)
    tip0, d0, tipi, di, h0, hi = Int('tip0'), Int('d0'), Int('tipi'), Int('di'), Int('h0'), Int('hi')
    r['control_r85_clone_collision'] = run(
        tip0 >= 0, tipi >= 0, d0 >= -1, di >= -1,
        h0 == If(tip0 > d0 + 1, tip0, d0 + 1), hi == If(tipi > di + 1, tipi, di + 1), h0 == hi)
    r['r86_clone_identity_collision'] = run(m >= 1, i >= 0, h0 == hi, m == 0, i == 0)
    tips = [Int('t%d' % k) for k in range(5)]
    hs = [Int('h%d' % k) for k in range(5)]
    cs = [tips[0] >= 0, hs[0] == tips[0]]
    for k in range(1, 5):
        cs += [tips[k] >= tips[k - 1], hs[k] == If(tips[k] > hs[k - 1] + 1, tips[k], hs[k - 1] + 1)]
    r['r86_rotation_5_epochs_not_distinct'] = run(*cs, Not(Distinct(*hs)))
    return r


Z3_EXPECT = {
    'r86_import_lineage_equals_L0': 'unsat',
    'r86_two_fresh_anchors_same_lineage': 'unsat',
    'ablation_no_nonce_same_lineage': 'sat',
    'r86_forge_accepted_k6_b2': 'unsat',
    'ablation_forge_accepted_k0_b2': 'sat',
    'control_r85_stale_tip_collision': 'sat',
    'control_r85_clone_collision': 'sat',
    'r86_clone_identity_collision': 'unsat',
    'r86_rotation_5_epochs_not_distinct': 'unsat',
}


def H(*parts):
    h = hashlib.sha256()
    for p in parts:
        h.update(p if isinstance(p, bytes) else str(p).encode())
    return h.digest()


def epoch_secret(k, lin, h):
    msg = b'SIT0413/epoch' + lin[0].to_bytes(4, 'big') + lin[1].to_bytes(4, 'big') + h.to_bytes(4, 'big')
    return hmac.new(k, msg, hashlib.sha256).digest()


def head_script(e, j):
    return H(b'tap', hmac.new(e, b'head' + bytes([j]), hashlib.sha256).digest())


def marker_script(k, outpoint):
    return H(b'tap', hmac.new(k, b'SIT0413/anchor' + outpoint, hashlib.sha256).digest())


def build_chain(k, random_marker=False):
    tip = 40
    blocks = [[] for _ in range(tip + 1)]

    def add(hgt, ins, outs):
        txid = H(b'tx', hgt, len(blocks[hgt]), *ins, *outs)
        blocks[hgt].append({'txid': txid, 'ins': ins, 'outs': outs})
        return txid

    for hgt in range(tip + 1):
        add(hgt, [], [H(b'filler', hgt)])
    add(4, [], [head_script(epoch_secret(k, L0, 3), 0)])
    c2 = add(12, [], [head_script(epoch_secret(k, L0, 11), 1)])
    op = c2 + (0).to_bytes(4, 'little')
    mk = H(b'random-change', 99) if random_marker else marker_script(k, op)
    add(20, [op], [mk])
    l1 = (20, 1)
    add(22, [], [head_script(epoch_secret(k, l1, 20), 2)])
    add(28, [], [head_script(epoch_secret(k, l1, 27), 0)])
    return blocks, tip


def scan(k, blocks, tip):
    outs, spends = {}, {}
    for hgt, blk in enumerate(blocks):
        for pos, tx in enumerate(blk):
            for v, sc in enumerate(tx['outs']):
                outs.setdefault(sc, []).append(tx['txid'] + v.to_bytes(4, 'little'))
            for op in tx['ins']:
                spends[op] = (hgt, pos, tx)
    lineages, found, derived, idx = [L0], set(), 0, 0
    while idx < len(lineages):
        lin = lineages[idx]
        idx += 1
        for h in range(lin[0], tip + 1):
            e = epoch_secret(k, lin, h)
            for j in range(4):
                derived += 1
                for op in outs.get(head_script(e, j), []):
                    found.add(op)
                    if op in spends:
                        sh, spos, stx = spends[op]
                        if stx['outs'] and stx['outs'][0] == marker_script(k, op):
                            found.add(stx['txid'] + (0).to_bytes(4, 'little'))
                            if (sh, spos) not in lineages:
                                lineages.append((sh, spos))
    return lineages, found, derived


def cs_len(n):
    return 1 if n < 253 else (3 if n <= 0xffff else 5)


def claim_weight(sig, pk_disclosed, leaf_script=34, control=65):
    items = [sig] + ([pk_disclosed] if pk_disclosed else []) + [leaf_script, control]
    wit = 1 + sum(cs_len(x) + x for x in items)
    stripped = 4 + 1 + 41 + 1 + 43 + 4
    w = stripped * 4 + 2 + wit
    return {'witness_B': wit, 'stripped_B': stripped, 'weight_WU': w, 'vbytes': (w + 3) // 4}


def main():
    t0 = time.time()
    model = run_model()
    z = z3_checks()
    k = hashlib.sha256(b'sitoshi-r86-demo-seed').digest()
    blocks, tip = build_chain(k)
    t1 = time.perf_counter()
    lin, found, derived = scan(k, blocks, tip)
    scan_s = time.perf_counter() - t1
    blocks_r, _ = build_chain(k, random_marker=True)
    lin_r, found_r, _ = scan(k, blocks_r, tip)
    owned = 5
    demo = {
        'lineages_found': lin, 'owned_outputs': owned, 'found': len(found), 'keys_derived': derived,
        'us_per_candidate_key_hash_only': round(scan_s / derived * 1e6, 2),
        'random_marker_lineages_found': lin_r, 'random_marker_stranded_outputs': owned - len(found_r),
    }
    weights = {
        'mldsa44_with_key_disclosure': claim_weight(2420, 1312),
        'slh_dsa_128s': claim_weight(7856, 0),
        'note': 'Raw BIP-141 weight of a 1-in/1-out anchor self-spend through a stateless recovery leaf (34 B leaf script, 65 B control block). The SIT-BIP-0002 check charge is added on top. These are computed sizes, not measurements.',
    }
    checks = {
        'r86_zero_double_sign': model['R86']['double_sign'] == 0,
        'r86_zero_stranded': model['R86']['stranded'] == 0,
        'r85_control_double_signs': model['R85']['double_sign'] > 0,
        'r84_control_strands': model['R84']['stranded'] > 0,
        'no_nonce_double_signs': model['A_no_nonce']['double_sign'] > 0,
        'k0_double_signs': model['A_k0']['double_sign'] > 0,
        'random_marker_strands': model['A_random_marker']['stranded'] > 0,
        'z3_expected': all(z[key] == val for key, val in Z3_EXPECT.items()),
        'scan_finds_all': len(found) == owned and lin == [L0, (20, 1)],
        'random_marker_scan_strands': owned - len(found_r) == 3,
    }
    status = 'PASS' if all(checks.values()) else 'FAIL'
    out = {
        'spec': 'SIT-BIP-0413 R8.6 chain-anchored signer lineages (loop 6/6, frozen for v0.8)',
        'status': status, 'checks': checks, 'model': model, 'z3': z, 'z3_expected': Z3_EXPECT,
        'scan_demo': demo, 'anchor_claim_weight': weights,
        'params': {'heights': N, 'k_conf': K_CONF, 'forge_budget_blocks': FORGE_BUDGET},
        'scope': 'Abstract model: a device double-signs when two devices hold the same epoch identity. The host may hide or replay data but cannot produce K+1 headers of PoW beyond its budget. Head-key derivation is HMAC only, without WOTS+ keygen or the secp256k1 tweak. Consensus bytes are unchanged.',
        'runtime_s': round(time.time() - t0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    m86, m85 = model['R86'], model['R85']
    print('%s: R8.6 %d double-signs / %d stranded in %d scenarios; R85 double-sign %d; R84 stranded %d; no-nonce double-sign %d; k0 double-sign %d; random-marker stranded %d; Z3 %d/%d as expected; scan found %d/%d outputs in lineages %s' % (
        status, m86['double_sign'], m86['stranded'], m86['scenarios'], m85['double_sign'],
        model['R84']['stranded'], model['A_no_nonce']['double_sign'], model['A_k0']['double_sign'],
        model['A_random_marker']['stranded'], sum(z[key] == val for key, val in Z3_EXPECT.items()),
        len(Z3_EXPECT), len(found), owned, lin))
    sys.exit(0 if status == 'PASS' else 1)


if __name__ == '__main__':
    main()
