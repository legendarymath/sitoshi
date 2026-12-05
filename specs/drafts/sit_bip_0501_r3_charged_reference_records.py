#!/usr/bin/env python3
# SIT-BIP-0501 R3 (SR-3): recovery reference records whose secp256k1 work is bounded per charged WU.
# Answers Red-Team blocker B3 (Turn 1047). R2's 0x02 record let a depth-8, all-non-hardened path cost
# 10 scalar multiplications for 202 WU, ~2.35x the honest BIP-86 reference (4 pmul / 190 WU).
# R3 keeps R2's primary record (r = 0), the sunset gate SR-PRE-2 and transaction binding SR-2c unchanged,
# retires 0x02, and defines:
#   0x03  fixed-shape BIP-86 reference m/86h/0h/account/chain/index (the Turn 1047 SR-2e wire format),
#         12 or 44 bytes, with a MANDATORY per-transaction chain-node cache and a 119 WU debit per miss;
#   0x04  general-path reference for non-BIP-86 Taproot wallets (R2 layout, version byte 4), charged
#         68 WU per non-hardened step;
#   primary records are charged at least 742 WU (any real post-quantum proof already exceeds this).
# Each constant is the smallest integer for which Z3 proves pmul per charged WU <= 1.2x the cheapest honest
# reference input (a 0x03 cache hit: 2 pmul / 178 WU). The seed relation stands in for the ZK proof, as in R1/R2.
import hashlib, hmac, importlib.util, json, os, random, statistics, struct, sys, time
from z3 import Int, Solver

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
R2_REL = 'specs/drafts/sit_bip_0501_r2_sunset_gated_batched_recovery.py'
RT_REL = 'implementation/redteam/sit_bip_0501_r2_reference_cpu_audit.py'


def load(name, rel):
    spec = importlib.util.spec_from_file_location(name, os.path.join(ROOT, *rel.split('/')))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


r2 = load('sr3_r2', R2_REL)
rt = load('sr3_t1047', RT_REL)
sr1 = r2.sr1
H, N = sr1.H, sr1.N
Reject = r2.Reject
MAX_BLOCK_WU = 4000000
PURPOSE, COIN = 86 | H, H
MISS_DEBIT, STEP_DEBIT, PRIMARY_FLOOR = 119, 68, 742
BASE_PMUL, BASE_WU = 2, 178
CNT = [0]
_pmul = sr1.pmul


def counted_pmul(k, pt=sr1.G):
    CNT[0] += 1
    return _pmul(k, pt)


sr1.pmul = counted_pmul


def sha(b):
    return hashlib.sha256(b).digest()


def input_wu(items):
    return 4 * 41 + 1 + sum(r2.cs(len(x)) + len(x) for x in items)


def enc3(idx, acct, chain, index, root=b''):
    out = bytes([3, idx]) + struct.pack('>I', acct) + bytes([chain]) + struct.pack('>I', index)
    return out + (bytes([1]) + root if root else bytes([0]))


def dec3(rec):
    if len(rec) not in (12, 44) or rec[0] != 3:
        raise Reject('shape')
    acct = struct.unpack('>I', rec[2:6])[0]
    chain = rec[6]
    index = struct.unpack('>I', rec[7:11])[0]
    flag = rec[11]
    if acct < H:
        raise Reject('acct_unhardened')
    if chain > 1:
        raise Reject('chain')
    if index >= H:
        raise Reject('index_hardened')
    if flag == 0 and len(rec) == 12:
        root = b''
    elif flag == 1 and len(rec) == 44:
        root = rec[12:44]
    else:
        raise Reject('root_flag')
    return {'idx': rec[1], 'acct': acct, 'chain': chain, 'index': index, 'root': root}


def enc4(idx, path, root=b''):
    return bytes([4]) + r2.encode_ref(idx, path, root)[1:]


def dec4(rec):
    if len(rec) < 4 or rec[0] != 4:
        raise Reject('version')
    return r2.decode_ref(bytes([2]) + rec[1:])


def verify_tx3(tx, wits, height, cache=True):
    info = {'pmul': 0, 'per_input': [], 'misses': 0, 'ref_debit_wu': 0}
    if not r2.sr_active('R2_SR-PRE-2', height):
        return False, 'sr_inactive', None, info
    if len(wits) != len(tx['inputs']) or not 1 <= len(wits) <= 252:
        return False, 'arity', None, info
    sh = r2.sighash(tx)
    masters, nodes, seen = {}, {}, set()
    start = CNT[0]
    for i, ((op, q), (rec, proof)) in enumerate(zip(tx['inputs'], wits)):
        c_in, t_in = CNT[0], time.perf_counter_ns()
        try:
            kind = rec[:1]
            if kind == bytes([1]):
                r2.verify_input(i, q, rec, proof, sh, masters)
                actual = input_wu([b'', rec])  # proof counted as 0 bytes: the floor alone must carry the cost
                tag, charged = 'primary', max(actual, PRIMARY_FLOOR)
            elif kind == bytes([3]):
                if proof is not None:
                    raise Reject('ref_with_proof')
                r = dec3(rec)
                if r['idx'] >= i or r['idx'] not in masters:
                    raise Reject('bad_ref')
                key = (r['idx'], r['acct'], r['chain'])
                miss = key not in seen
                seen.add(key)
                node = nodes.get(key) if cache else None
                if node is None:
                    k0, c0 = masters[r['idx']]
                    ka, ca = sr1.derive(k0, c0, [PURPOSE, COIN, r['acct']])
                    kc, cc = sr1.ckd_priv(ka, ca, r['chain'])
                    node = (kc, cc, sr1.serp(sr1.pmul(kc)))
                    if cache:
                        nodes[key] = node
                kc, cc, kser = node
                d = hmac.new(cc, kser + sr1.ser32(r['index']), hashlib.sha512).digest()
                il = int.from_bytes(d[:32], 'big')
                if il >= N:
                    raise Reject('il_ge_n')
                ki = (il + kc) % N
                if ki == 0:
                    raise Reject('child_zero')
                r2.check_output(ki, r['root'], q)
                actual = input_wu([rec])
                debit = MISS_DEBIT if miss else 0
                info['misses'] += miss
                info['ref_debit_wu'] += debit
                tag, charged = ('ref03_miss' if miss else 'ref03_hit'), actual + debit
            elif kind == bytes([4]):
                if proof is not None:
                    raise Reject('ref_with_proof')
                r = dec4(rec)
                if r['idx'] >= i or r['idx'] not in masters:
                    raise Reject('bad_ref')
                k0, c0 = masters[r['idx']]
                r2.check_output(sr1.derive(k0, c0, r['path'])[0], r['root'], q)
                u = sum(1 for x in r['path'] if x < H)
                actual = input_wu([rec])
                info['ref_debit_wu'] += STEP_DEBIT * u
                tag, charged = 'ref04', actual + STEP_DEBIT * u
            else:
                raise Reject('version')
        except Reject as e:
            info['pmul'] = CNT[0] - start
            return False, str(e), i, info
        info['per_input'].append({'tag': tag, 'pmul': CNT[0] - c_in, 'actual_wu': actual, 'charged_wu': charged,
                                  'ns': time.perf_counter_ns() - t_in})
    info['pmul'] = CNT[0] - start
    return True, 'ok', None, info


def out_path(it):
    if it[0] == 'p':
        return it[1], it[2]
    if it[0] == '3':
        return [PURPOSE, COIN, it[2], it[3], it[4]], it[5]
    return it[2], it[3]


def make(seed, items, tag):
    km, cm = sr1.master(seed)
    ins = []
    for j, it in enumerate(items):
        path, root = out_path(it)
        q = sr1.taproot_output(sr1.derive(km, cm, path)[0], root)[1]
        ins.append((sha(tag + struct.pack('>I', j)) + struct.pack('<I', j), q))
    tx = {'inputs': ins, 'outputs': sha(tag + b'/dest')}
    sh = r2.sighash(tx)
    wits = []
    for it in items:
        if it[0] == 'p':
            rec = sr1.encode(0, it[1], len(seed), km, cm, it[2])
            wits.append((rec, {'seed': seed, 'msg': r2.bind(sh, rec)}))
        elif it[0] == '3':
            wits.append((enc3(*it[1:]), None))
        else:
            wits.append((enc4(*it[1:]), None))
    return tx, wits


def weight_r3(n, p, misses, prim=89):
    return r2.weight_r2(n, p, prim=prim, ref=12) + MISS_DEBIT * misses


def zcheck(D, S, F):
    np_, nh, nm, n4, U, L = (Int(x) for x in ('np', 'nh', 'nm', 'n4', 'U', 'L'))
    s = Solver()
    s.set('timeout', 30000)
    s.add(np_ >= 0, nh >= 0, nm >= 0, n4 >= 0, U >= 0, U <= L, L <= 8 * n4, np_ + nh + nm + n4 >= 1)
    pm = 10 * np_ + 2 * nh + 4 * nm + 2 * n4 + U
    ch = F * np_ + 178 * nh + (178 + D) * nm + 170 * n4 + 4 * L + S * U
    s.add(10 * BASE_WU * pm > 12 * BASE_PMUL * ch)
    r = str(s.check())
    if r == 'unknown':
        raise SystemExit('z3 unknown')
    return r


def main():
    t0 = time.time()
    rng = random.Random(1053)

    def rb(n):
        return bytes(rng.getrandbits(8) for _ in range(n))

    shas = {}
    for rel in (R2_REL, RT_REL):
        with open(os.path.join(ROOT, *rel.split('/')), 'rb') as f:
            shas[rel] = hashlib.sha256(f.read()).hexdigest()

    honest = []
    for w in range(4):
        items = [('p', [PURPOSE, COIN, H, 0, 0], b'')]
        for j in range(1, 16):
            items.append(('3', 0, (j % 2) | H, (j // 2) % 2, j, rb(32) if j % 4 == 3 else b''))
        honest.append(make(rb(64), items, b'honest' + bytes([w])))
    attack3 = make(rb(64), [('p', [PURPOSE, COIN, H, 0, 0], b'')] + [('3', 0, j | H, 0, 0, b'') for j in range(1, 32)], b'attack3')
    mixed = make(rb(64), [('p', [PURPOSE, COIN, H, 0, 0], b''), ('p', [11, 1, 2, 3, 4, 5, 6, 7], b''),
                          ('4', 0, [48 | H, COIN, H, 2 | H, 0, 5], b''), ('4', 0, [21, 1, 2, 3, 4, 5, 6, 7], b''),
                          ('4', 1, [7 | H, 3, 9], rb(32)), ('3', 0, H, 1, 4, b''), ('3', 0, H, 1, 5, b''),
                          ('3', 1, H, 1, 6, b'')], b'mixed')

    seed_a = rb(64)
    km, cm = sr1.master(seed_a)
    spec_a = [(rt.attack_path(j), b'') for j in range(16)]
    tx_a = {'inputs': [(sha(b'r2atk' + bytes([j])) + struct.pack('<I', j), sr1.taproot_output(sr1.derive(km, cm, p)[0], r)[1])
                       for j, (p, r) in enumerate(spec_a)], 'outputs': sha(b'r2atk/dest')}
    wits_a = r2.build_wits(seed_a, tx_a, spec_a)
    r2_hole = r2.verify_tx(tx_a, wits_a, r2.H_EC)[:2]
    r3_on_r2_attack = list(verify_tx3(tx_a, wits_a, r2.H_EC)[:2])

    scen = {'honest_%d' % w: honest[w] for w in range(4)}
    scen['attack_distinct_accounts'] = attack3
    scen['mixed_non_bip86'] = mixed
    res = {k: verify_tx3(tx, wt, r2.H_EC) for k, (tx, wt) in scen.items()}

    tx0, w0 = honest[0]
    txm, wm = mixed

    def sw(base, i, item):
        out = list(base)
        out[i] = item
        return out

    neg = {
        'chain_2': (tx0, sw(w0, 1, (enc3(0, H | 1, 2, 1), None)), 'chain'),
        'acct_unhardened': (tx0, sw(w0, 1, (enc3(0, 1, 0, 1), None)), 'acct_unhardened'),
        'index_hardened': (tx0, sw(w0, 1, (enc3(0, H | 1, 0, 1 | H), None)), 'index_hardened'),
        'trailing_byte': (tx0, sw(w0, 1, (w0[1][0] + bytes([0]), None)), 'shape'),
        'truncated': (tx0, sw(w0, 1, (w0[1][0][:-1], None)), 'shape'),
        'root_flag_mismatch': (tx0, sw(w0, 1, (w0[1][0][:11] + bytes([1]), None)), 'root_flag'),
        'ref_forward': (tx0, sw(w0, 2, (enc3(5, H, 1, 2), None)), 'bad_ref'),
        'ref_self': (tx0, sw(w0, 2, (enc3(2, H, 1, 2), None)), 'bad_ref'),
        'ref_to_ref': (tx0, sw(w0, 3, (enc3(2, H | 1, 1, 3), None)), 'bad_ref'),
        'wrong_index': (tx0, sw(w0, 1, (enc3(0, H | 1, 0, 101), None)), 'output_mismatch'),
        'ref_with_proof': (tx0, sw(w0, 1, (w0[1][0], w0[0][1])), 'ref_with_proof'),
        'r2_record_retired': (tx0, sw(w0, 1, (r2.encode_ref(0, [PURPOSE, COIN, H | 1, 0, 1]), None)), 'version'),
        'outputs_changed': (dict(tx0, outputs=sha(b'thief')), w0, 'binding'),
        'ref04_depth9': (txm, sw(wm, 2, (enc4(0, [1] * 9), None)), 'depth'),
        'ref04_wrong_path': (txm, sw(wm, 2, (enc4(0, [48 | H, COIN, H, 2 | H, 0, 6]), None)), 'output_mismatch'),
        'ref04_trailing': (txm, sw(wm, 2, (wm[2][0] + bytes([0]), None)), 'trailing'),
    }
    neg_out, cache_equal, diff = {}, True, {}
    for name, (tx, wt, want) in neg.items():
        a = verify_tx3(tx, wt, r2.H_EC)
        b = verify_tx3(tx, wt, r2.H_EC, cache=False)
        cache_equal &= a[:3] == b[:3]
        neg_out[name] = {'accepted': a[0], 'reason': a[1], 'at': a[2], 'matched': (not a[0]) and a[1] == want}
    pre = verify_tx3(tx0, w0, r2.H_EC - 1)
    neg_out['pre_sunset'] = {'accepted': pre[0], 'reason': pre[1], 'matched': pre[1] == 'sr_inactive'}
    for k, (tx, wt) in scen.items():
        b = verify_tx3(tx, wt, r2.H_EC, cache=False)
        cache_equal &= res[k][:3] == b[:3]

    # Differential against the Red-Team's own SR-2e verifier on every 0x01/0x03-only case.
    rt_cases = {k: scen[k] for k in scen if k != 'mixed_non_bip86'}
    rt_cases.update({k: (v[0], v[1]) for k, v in neg.items() if not k.startswith('ref04')})
    for k, (tx, wt) in rt_cases.items():
        mine = list(verify_tx3(tx, wt, r2.H_EC)[:2])
        theirs = list(rt.verify_tx_e(tx, wt, r2.H_EC)[:2])
        diff[k] = {'r3': mine, 't1047_sr2e': theirs, 'match': mine == theirs}

    # Exact per-input multiplication classes and density against the cheapest honest reference input.
    exp_ok, dens, groups = True, [], {}
    for k, (ok, why, at, info) in res.items():
        for e in info['per_input']:
            dens.append((e['pmul'] * BASE_WU) / (e['charged_wu'] * BASE_PMUL))
            if e['tag'] == 'ref03_hit':
                exp_ok &= e['pmul'] == 2
            elif e['tag'] == 'ref03_miss':
                exp_ok &= e['pmul'] == 4
            key = '%s/pmul%d/charged%d' % (e['tag'], e['pmul'], e['charged_wu'])
            groups.setdefault(key, []).append(e['ns'])
    for rep in range(2):
        for k, (tx, wt) in scen.items():
            for e in verify_tx3(tx, wt, r2.H_EC)[3]['per_input']:
                groups['%s/pmul%d/charged%d' % (e['tag'], e['pmul'], e['charged_wu'])].append(e['ns'])
    mixed_pmul = [e['pmul'] for e in res['mixed_non_bip86'][3]['per_input']]
    exp_ok &= mixed_pmul == [4, 10, 4, 10, 4, 4, 2, 4]
    hit_key = [g for g in groups if g.startswith('ref03_hit/pmul2/charged178')][0]
    hit_density = statistics.median(groups[hit_key]) / 178
    time_density = {g: round((statistics.median(v) / int(g.split('charged')[1])) / hit_density, 3) for g, v in groups.items()}
    max_ratio = max(dens)

    z = {'D119_S68_F742_above_1p2x': zcheck(MISS_DEBIT, STEP_DEBIT, PRIMARY_FLOOR),
         'D118_breaks': zcheck(MISS_DEBIT - 1, STEP_DEBIT, PRIMARY_FLOOR),
         'S67_breaks': zcheck(MISS_DEBIT, STEP_DEBIT - 1, PRIMARY_FLOOR),
         'F741_breaks': zcheck(MISS_DEBIT, STEP_DEBIT, PRIMARY_FLOOR - 1)}

    table = {}
    for label, p in (('gate_30000', r2.GATE_PROOF), ('T1019_measured', r2.T1019_PROOF)):
        for n in (1, 16, 64, 252):
            m = min(n - 1, 2)
            w3, w2 = weight_r3(n, p, m), r2.weight_r2(n, p)
            table['%s_n%d' % (label, n)] = {'r3_charged_wu_one_account': w3, 'r2_wu': w2, 'r3_minus_r2': w3 - w2,
                                            'r3_sweeps_per_block': MAX_BLOCK_WU // w3}
    closed = all(weight_r3(n, p, m) - weight_r3(1, p, 0) == 178 * (n - 1) + MISS_DEBIT * m
                 for p in (r2.GATE_PROOF, r2.T1019_PROOF) for n in range(2, 253) for m in (0, 1, 2, 4))

    checks = {
        'kats': all(sr1.kats().values()),
        'r2_hole_reproduced': r2_hole[0] is True,
        'r3_retires_r2_records': r3_on_r2_attack == [False, 'version'],
        'honest_4_of_4': all(res['honest_%d' % w][0] for w in range(4)),
        'honest_4_misses_each': all(res['honest_%d' % w][3]['misses'] == 4 for w in range(4)),
        'attack_distinct_accounts_valid_all_misses': res['attack_distinct_accounts'][0] and res['attack_distinct_accounts'][3]['misses'] == 31,
        'mixed_non_bip86_valid': res['mixed_non_bip86'][0] is True,
        'pmul_classes_exact': exp_ok,
        'cache_is_consensus_neutral': cache_equal,
        'negatives_matched': all(v['matched'] for v in neg_out.values()),
        't1047_differential_match': all(v['match'] for v in diff.values()),
        'max_pmul_density_le_1p2x': max_ratio <= 1.2,
        'z3_constants_minimal': z['D119_S68_F742_above_1p2x'] == 'unsat' and z['D118_breaks'] == 'sat' and z['S67_breaks'] == 'sat' and z['F741_breaks'] == 'sat',
        'weight_closed_form': closed,
    }
    out = {
        'proposal': 'SIT-BIP-0501 R3 / SR-3 charged reference records',
        'answers': 'Turn 1047 Red-Team blocker B3 (R2 reference-record CPU asymmetry)',
        'status': 'PASS' if all(checks.values()) else 'FAIL',
        'checks': checks, 'imported_unmodified_sha256': shas,
        'r2_attack': {'r2_result': list(r2_hole), 'r3_result': r3_on_r2_attack},
        'scenario_pmul_and_debit': {k: {'accepted': v[0], 'reason': v[1], 'pmul': v[3]['pmul'], 'misses': v[3]['misses'],
                                        'ref_debit_wu': v[3]['ref_debit_wu']} for k, v in res.items()},
        'mixed_per_input_pmul': mixed_pmul,
        'max_pmul_density_vs_cheapest_honest_ref': round(max_ratio, 4),
        'max_pmul_density_vs_t1047_r2_honest_4_per_190': round(max_ratio * (BASE_PMUL / BASE_WU) / (4 / 190), 4),
        'python_time_density_vs_hit': time_density,
        'negatives': neg_out, 't1047_differential': diff, 'z3': z, 'weight_table': table,
        'rule_text': {
            'SR-3a': 'R2 SR-2a (primary record, r = 0), SR-2c (SIGHASH_DEFAULT binding), SR-PRE-2 (full secp256k1 sunset) and SR-SIZE-2 carry over unchanged. 0x02 records are invalid (version).',
            'SR-3b': '0x03 | ref_index(1) | account(4, BE, hardened bit set) | chain(1, 0 or 1) | index(4, BE, < 2^31) | flag(1) [| root(32)]; length exactly 12 (flag 0) or 44 (flag 1). Path m/86h/0h/account/chain/index from the master (k_0, c_0) of an earlier valid primary.',
            'SR-3c': 'Validators MUST cache (k, c, serP(K)) for each (ref_index, account, chain) within one transaction (at most 252 entries, about 24 KB). The first 0x03 input naming a new key adds 119 WU to the transaction charged weight. Cache use does not change validity.',
            'SR-3d': '0x04 | ref_index(1) | L(1, <= 8) | L x ser32 | flag(1) [| root(32)] (R2 0x02 layout). Each index < 2^31 in the path adds 68 WU to charged weight; no cache.',
            'SR-3e': 'Each primary input is charged max(actual input weight, 742 WU), in addition to the SR-2d proof-verification debit.',
            'SR-3f': 'Charged weight = BIP-141 weight + SR-3c + SR-3d + SR-3e debits; blocks must keep total charged weight <= 4,000,000, one-dimensional as in SIT-BIP-0002 R6.5.',
        },
        'scope': 'Pure-Python secp256k1/BIP-32/BIP-341 from the unmodified R1/R2 drafts; scalar multiplications are counted exactly by wrapping sr1.pmul. The baseline is the cheapest honest reference input (0x03 cache hit, 2 pmul / 178 WU). Primary densities assume a zero-byte proof, so the 742 WU floor alone carries them. HMAC-SHA512 cost is not charged; Python times are reported but not gated. Proof soundness, measured r = 0 proof bytes and libsecp256k1 timings remain open.',
        'seed': 1053, 'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    sys.exit(0 if out['status'] == 'PASS' else 1)


if __name__ == '__main__':
    main()
