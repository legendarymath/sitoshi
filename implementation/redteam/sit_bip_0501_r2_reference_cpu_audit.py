#!/usr/bin/env python3
# Red-Team audit of SIT-BIP-0501 R2 (SR-2, Turn 1040): verification-cost asymmetry of reference records.
# R2 lets a 0x02 reference record name any path of depth <= 8 below the published master (k_0, c_0).
# Each non-hardened step runs one secp256k1 scalar multiplication and the BIP-341 tweak runs two more,
# but a reference input is charged only its bytes. An attacker funds Taproot outputs at all-non-hardened
# depth-8 paths under its own seed, then spends them with one proof per 252 inputs.
# Proposed fix SR-2e: a fixed-shape 12-byte BIP-86 reference record with a per-transaction chain-node
# cache. The target draft is imported unmodified; only sr1.pmul is wrapped with a call counter.
import hashlib, hmac, importlib.util, json, os, random, statistics, struct, sys, time
from z3 import And, Bool, If, Int, Not, Solver, Sum

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
TARGET = 'specs/drafts/sit_bip_0501_r2_sunset_gated_batched_recovery.py'


def load(name, rel):
    spec = importlib.util.spec_from_file_location(name, os.path.join(ROOT, *rel.split('/')))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


r2 = load('sr2_target', TARGET)
sr1 = r2.sr1
H, N = sr1.H, sr1.N
Reject = r2.Reject
MAX_BLOCK_WU = 4000000
N_IN = 32
REPS = 3
CNT = [0]
_pmul = sr1.pmul


def counted_pmul(k, pt=sr1.G):
    CNT[0] += 1
    return _pmul(k, pt)


sr1.pmul = counted_pmul


def honest_path(j):
    return [86 | H, H, (j % 2) | H, (j // 2) % 2, j]


def attack_path(j):
    return [j, 1, 2, 3, 4, 5, 6, 7]


def worst_e_path(j):
    return [86 | H, H, j | H, 0, 0]


def in_wu(rec_len):
    return 4 * 41 + 1 + r2.cs(rec_len) + rec_len


def make_tx(seed, spec, tag):
    km, cm = sr1.master(seed)
    ins = []
    for j, (path, root) in enumerate(spec):
        q = sr1.taproot_output(sr1.derive(km, cm, path)[0], root)[1]
        ins.append((hashlib.sha256(tag + struct.pack('>I', j)).digest() + struct.pack('<I', j), q))
    return km, cm, {'inputs': ins, 'outputs': hashlib.sha256(tag + b'/dest').digest()}


# ---- SR-2e (proposed fix) ----
def encode_e(idx, acct, chain, index, root=b''):
    out = bytes([3, idx]) + struct.pack('>I', acct) + bytes([chain]) + struct.pack('>I', index)
    return out + (bytes([1]) + root if root else bytes([0]))


def decode_e(rec):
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


def verify_ref_e(i, q, rec, masters, cache):
    r = decode_e(rec)
    if r['idx'] >= i or r['idx'] not in masters:
        raise Reject('bad_ref')
    key = (r['idx'], r['acct'], r['chain'])
    if key not in cache:
        k0, c0 = masters[r['idx']]
        ka, ca = sr1.derive(k0, c0, [86 | H, H, r['acct']])
        kc, cc = sr1.ckd_priv(ka, ca, r['chain'])
        cache[key] = (kc, cc, sr1.serp(sr1.pmul(kc)))
    kc, cc, kser = cache[key]
    d = hmac.new(cc, kser + sr1.ser32(r['index']), hashlib.sha512).digest()
    il = int.from_bytes(d[:32], 'big')
    if il >= N:
        raise Reject('il_ge_n')
    ki = (il + kc) % N
    if ki == 0:
        raise Reject('child_zero')
    r2.check_output(ki, r['root'], q)


def verify_tx_e(tx, wits, height):
    if not r2.sr_active('R2_SR-PRE-2', height):
        return False, 'sr_inactive', None
    if len(wits) != len(tx['inputs']) or not 1 <= len(wits) <= 252:
        return False, 'arity', None
    sh = r2.sighash(tx)
    masters, cache = {}, {}
    for i, ((op, q), (rec, proof)) in enumerate(zip(tx['inputs'], wits)):
        try:
            if rec[:1] == bytes([1]):
                r2.verify_input(i, q, rec, proof, sh, masters)
            elif rec[:1] == bytes([3]):
                if proof is not None:
                    raise Reject('ref_with_proof')
                verify_ref_e(i, q, rec, masters, cache)
            else:
                raise Reject('version')
        except Reject as e:
            return False, str(e), i
    return True, 'ok', None


def build_wits_e(seed, tx, spec):
    km, cm = sr1.master(seed)
    path0, root0 = spec[0]
    rec0 = sr1.encode(0, path0, len(seed), km, cm, root0)
    wits = [(rec0, {'seed': seed, 'msg': r2.bind(r2.sighash(tx), rec0)})]
    for path, root in spec[1:]:
        wits.append((encode_e(0, path[2], path[3], path[4], root), None))
    return wits


def primary_cost(tx, wits):
    masters = {}
    CNT[0] = 0
    r2.verify_input(0, tx['inputs'][0][1], wits[0][0], wits[0][1], r2.sighash(tx), masters)
    return CNT[0], masters


def main():
    t0 = time.time()
    rng = random.Random(1043)

    def rb(n):
        return bytes(rng.getrandbits(8) for _ in range(n))

    with open(os.path.join(ROOT, *TARGET.split('/')), 'rb') as f:
        target_sha = hashlib.sha256(f.read()).hexdigest()
    kats = all(sr1.kats().values())

    seed_h, seed_a, seed_w = rb(64), rb(64), rb(64)
    spec_h = [(honest_path(j), b'') for j in range(N_IN)]
    spec_a = [(attack_path(j), b'') for j in range(N_IN)]
    spec_w = [(worst_e_path(j), b'') for j in range(N_IN)]
    km_h, cm_h, tx_h = make_tx(seed_h, spec_h, b'honest')
    km_a, cm_a, tx_a = make_tx(seed_a, spec_a, b'attack')
    km_w, cm_w, tx_w = make_tx(seed_w, spec_w, b'worst-e')
    wits_h = r2.build_wits(seed_h, tx_h, spec_h)
    wits_a = r2.build_wits(seed_a, tx_a, spec_a)
    wits_e = build_wits_e(seed_h, tx_h, spec_h)
    wits_w = build_wits_e(seed_w, tx_w, spec_w)
    accept = {
        'r2_honest_bip86': list(r2.verify_tx(tx_h, wits_h, r2.H_EC)[:2]),
        'r2_attack_depth8': list(r2.verify_tx(tx_a, wits_a, r2.H_EC)[:2]),
        'sr2e_honest_bip86': list(verify_tx_e(tx_h, wits_e, r2.H_EC)[:2]),
        'sr2e_distinct_accounts': list(verify_tx_e(tx_w, wits_w, r2.H_EC)[:2]),
        'sr2e_on_attack_r2_records': list(verify_tx_e(tx_a, wits_a, r2.H_EC)[:2]),
    }

    p_h, m_h = primary_cost(tx_h, wits_h)
    p_a, m_a = primary_cost(tx_a, wits_a)
    p_w, m_w = primary_cost(tx_w, wits_w)
    sh_h, sh_a = r2.sighash(tx_h), r2.sighash(tx_a)

    def run_r2(tx, wits, masters, sh):
        out = []
        for i in range(1, N_IN):
            CNT[0] = 0
            t = time.perf_counter_ns()
            r2.verify_input(i, tx['inputs'][i][1], wits[i][0], None, sh, masters)
            out.append((CNT[0], time.perf_counter_ns() - t))
        return out

    def run_e(tx, wits, masters, warm):
        cache = {}
        if warm:
            for i in range(1, N_IN):
                verify_ref_e(i, tx['inputs'][i][1], wits[i][0], masters, cache)
        out = []
        for i in range(1, N_IN):
            c = cache if warm else {}
            CNT[0] = 0
            t = time.perf_counter_ns()
            verify_ref_e(i, tx['inputs'][i][1], wits[i][0], masters, c)
            out.append((CNT[0], time.perf_counter_ns() - t))
        return out

    jobs = {
        'r2_honest_bip86': lambda: run_r2(tx_h, wits_h, m_h, sh_h),
        'r2_attack_depth8': lambda: run_r2(tx_a, wits_a, m_a, sh_a),
        'sr2e_honest_cached': lambda: run_e(tx_h, wits_e, m_h, True),
        'sr2e_worst_cold': lambda: run_e(tx_w, wits_w, m_w, False),
    }
    rec_len = {'r2_honest_bip86': len(wits_h[1][0]), 'r2_attack_depth8': len(wits_a[1][0]),
               'sr2e_honest_cached': len(wits_e[1][0]), 'sr2e_worst_cold': len(wits_w[1][0])}
    names = list(jobs)
    samples = {k: [] for k in names}
    for rep in range(REPS):
        s = rep % len(names)
        for name in names[s:] + names[:s]:
            samples[name].extend(jobs[name]())
    prof, dens_c, dens_t = {}, {}, {}
    for name in names:
        counts = sorted({c for c, _ in samples[name]})
        med = statistics.median(ns for _, ns in samples[name])
        wu = in_wu(rec_len[name])
        dens_c[name] = max(counts) / wu
        dens_t[name] = med / wu
        prof[name] = {'record_bytes': rec_len[name], 'input_wu': wu, 'pmul_per_input': counts,
                      'max_pmul': max(counts), 'median_ns_per_input': med, 'samples': len(samples[name])}
    b = 'r2_honest_bip86'
    ratios = {n: {'pmul_density_vs_r2_honest': round(dens_c[n] / dens_c[b], 4),
                  'time_density_vs_r2_honest': round(dens_t[n] / dens_t[b], 4)} for n in names}

    def block(prim_len, ref_len, c_ref, c_prim):
        w = r2.weight_r2(252, r2.GATE_PROOF, prim=prim_len, ref=ref_len)
        ntx = MAX_BLOCK_WU // w
        return {'tx_wu': w, 'txs_per_block': ntx, 'reference_inputs': 251 * ntx,
                'pmul_per_block': ntx * (251 * c_ref + c_prim)}

    blk = {'r2_honest_bip86': block(len(wits_h[0][0]), rec_len[b], prof[b]['max_pmul'], p_h),
           'r2_attack_depth8': block(len(wits_a[0][0]), rec_len['r2_attack_depth8'], prof['r2_attack_depth8']['max_pmul'], p_a),
           'sr2e_worst_cold': block(len(wits_w[0][0]), rec_len['sr2e_worst_cold'], prof['sr2e_worst_cold']['max_pmul'], p_w)}
    hb_pm = blk[b]['pmul_per_block']
    blk_ratio = {'r2_attack_depth8': round(blk['r2_attack_depth8']['pmul_per_block'] / hb_pm, 4),
                 'sr2e_worst_cold': round(blk['sr2e_worst_cold']['pmul_per_block'] / hb_pm, 4)}

    neg_expected = {'chain_2': 'chain', 'acct_unhardened': 'acct_unhardened', 'index_hardened': 'index_hardened',
                    'trailing_byte': 'shape', 'truncated': 'shape', 'ref_forward': 'bad_ref', 'ref_self': 'bad_ref',
                    'wrong_index': 'output_mismatch', 'r2_record_retired': 'version', 'outputs_changed': 'binding'}

    def swap(i, item):
        out = list(wits_e)
        out[i] = item
        return out

    p1, p2 = spec_h[1][0], spec_h[2][0]
    cases = {
        'chain_2': (tx_h, swap(1, (encode_e(0, p1[2], 2, p1[4]), None))),
        'acct_unhardened': (tx_h, swap(1, (encode_e(0, p1[2] - H, p1[3], p1[4]), None))),
        'index_hardened': (tx_h, swap(1, (encode_e(0, p1[2], p1[3], p1[4] | H), None))),
        'trailing_byte': (tx_h, swap(1, (wits_e[1][0] + bytes([0]), None))),
        'truncated': (tx_h, swap(1, (wits_e[1][0][:-1], None))),
        'ref_forward': (tx_h, swap(2, (encode_e(5, p2[2], p2[3], p2[4]), None))),
        'ref_self': (tx_h, swap(2, (encode_e(2, p2[2], p2[3], p2[4]), None))),
        'wrong_index': (tx_h, swap(1, (encode_e(0, p1[2], p1[3], p1[4] + 100), None))),
        'r2_record_retired': (tx_h, swap(1, wits_h[1])),
        'outputs_changed': (dict(tx_h, outputs=hashlib.sha256(b'thief').digest()), wits_e),
    }
    neg = {}
    for name, (ctx, cw) in cases.items():
        ok, why, at = verify_tx_e(ctx, cw, r2.H_EC)
        neg[name] = {'accepted': ok, 'reason': why, 'matched': (not ok) and why == neg_expected[name]}

    bc, bw = prof[b]['max_pmul'], prof[b]['input_wu']
    hbits = [Bool('hardened_%d' % j) for j in range(8)]
    d = Int('depth')
    nonh = Sum([If(And(d > j, Not(hbits[j])), 1, 0) for j in range(8)])
    cost = 2 + nonh
    wt = 4 * 41 + 1 + 1 + 3 + 4 * d + 1
    s = Solver()
    s.add(d >= 0, d <= 8, 10 * cost * bw > 12 * bc * wt)
    z_r2 = str(s.check())
    replay = None
    if z_r2 == 'sat':
        m = s.model()
        dv = m.eval(d, model_completion=True).as_long()
        hard = [bool(m.eval(hbits[j], model_completion=True)) for j in range(dv)]
        path = [((j + 100) | H) if hard[j] else (j + 100) for j in range(dv)]
        km, cm = sr1.master(rb(64))
        CNT[0] = 0
        sr1.taproot_output(sr1.derive(km, cm, path)[0])
        nh = sum(1 for x in hard if not x)
        replay = {'depth': dv, 'non_hardened': nh, 'model_pmul': 2 + nh, 'replayed_pmul': CNT[0]}
    s2 = Solver()
    s2.add(d >= 0, d <= 8, cost > 10)
    z_r2_max = str(s2.check())
    miss = Bool('cache_miss')
    ew = prof['sr2e_worst_cold']['input_wu']
    s3 = Solver()
    s3.add(10 * If(miss, 4, 2) * bw > 12 * bc * ew)
    z_e = str(s3.check())

    checks = {
        'kats': kats,
        'r2_honest_accepts': accept['r2_honest_bip86'][0] is True,
        'r2_attack_tx_consensus_valid': accept['r2_attack_depth8'][0] is True,
        'r2_honest_4_pmul': prof[b]['pmul_per_input'] == [4],
        'r2_attack_10_pmul': prof['r2_attack_depth8']['pmul_per_input'] == [10],
        'r2_attack_pmul_density_gt_1p2': dens_c['r2_attack_depth8'] / dens_c[b] > 1.2,
        'r2_attack_time_density_gt_1p2': dens_t['r2_attack_depth8'] / dens_t[b] > 1.2,
        'r2_attack_block_gt_1p2': blk_ratio['r2_attack_depth8'] > 1.2,
        'sr2e_honest_accepts': accept['sr2e_honest_bip86'][0] is True,
        'sr2e_distinct_accounts_accepts': accept['sr2e_distinct_accounts'][0] is True,
        'sr2e_retires_0x02': accept['sr2e_on_attack_r2_records'] == [False, 'version'],
        'sr2e_pmul_caps': prof['sr2e_worst_cold']['max_pmul'] <= 4 and prof['sr2e_honest_cached']['max_pmul'] <= 2,
        'sr2e_pmul_density_le_1p2': dens_c['sr2e_worst_cold'] / dens_c[b] <= 1.2,
        'sr2e_block_le_1p2': blk_ratio['sr2e_worst_cold'] <= 1.2,
        'sr2e_negatives_matched': all(v['matched'] for v in neg.values()),
        'z3': z_r2 == 'sat' and z_r2_max == 'unsat' and z_e == 'unsat' and replay is not None and replay['model_pmul'] == replay['replayed_pmul'],
    }
    out = {
        'audit': 'SIT-BIP-0501 R2 (SR-2) reference-record verification-cost asymmetry (blocker B3)',
        'target': TARGET, 'target_sha256': target_sha, 'target_modified': False,
        'status': 'PASS' if all(checks.values()) else 'FAIL',
        'checks': checks, 'acceptance': accept,
        'primary_pmul': {'r2_honest_bip86': p_h, 'r2_attack_depth8': p_a, 'sr2e_worst_cold': p_w},
        'profiles': prof, 'density_ratios': ratios,
        'block_model_gate_30000': blk, 'block_pmul_ratio_vs_r2_honest': blk_ratio,
        'sr2e_negatives': neg,
        'z3': {'r2_ref_above_1p2x_honest': z_r2, 'r2_ref_cost_above_10': z_r2_max,
               'sr2e_ref_above_1p2x_honest': z_e, 'model_replay': replay},
        'proposed_fix': {
            'SR-2e': 'reference record = 0x03 | ref_index(1) | account(4, hardened bit required) | chain(1, 0 or 1) | index(4, < 2^31) | flag(1) [| root(32)]; the path is fixed to m/86h/0h/account/chain/index; the verifier caches (k, c, serP(K)) per (ref_index, account, chain) within the transaction, so a reference input costs at most 4 scalar multiplications (2 when cached); 0x02 records are invalid',
            'SR-2e-alt': 'if arbitrary paths must stay, charge each reference input an extra debit per non-hardened step so that worst-case multiplications per WU stay within 1.2x of the honest BIP-86 reference'},
        'scope': 'Pure-Python secp256k1 from the unmodified R1/R2 drafts. Scalar multiplications are counted exactly by wrapping sr1.pmul. Times are pure-Python medians, not libsecp256k1 measurements. Proof verification time for primaries is excluded (R2 SR-2d debits primaries). The block model uses the 30,000 B activation-gate proof.',
        'seed': 1043, 'inputs_per_tx': N_IN, 'reps': REPS,
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    sys.exit(0 if out['status'] == 'PASS' else 1)


if __name__ == '__main__':
    main()
