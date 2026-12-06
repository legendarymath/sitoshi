#!/usr/bin/env python3
'''SIT-BIP-0001 W1: one honest-work anchor for blocks that mix SR-1H proofs, SIT-BIP-0002 PQ checks and legacy weight.

Problem. Two adopted pricing rules use different honest-work anchors.
  * SIT-BIP-0002 R6.5 charges each PQ check C = ceil(5*4,000,000/(6*H)), H = 1,024 / 2,306 / 496 honest
    first-use ML-DSA-44 / Falcon-padded-512 / SLH-DSA-SHA2-128s spends per block. A pure block of one
    scheme therefore stays within 1.2x of A_k = H_k * t_k, the block of honest spends of that scheme.
  * SIT-BIP-0501 R9.12-R9.19 price the SR-1H debit D against P = 209.77 ms. Their Z3 mix lemmas model
    every other charged WU at density 1.2*P/4,000,000.
If some A_k exceeds P, the R9.x lemma under-models PQ filler. A block of SR-1H proofs plus PQ checks can
then exceed 1.2*P even though every row is priced correctly against its own anchor.

W1 (0 consensus bytes, no charge changes):
  W1-a  Honest work on host h is H*_h = max(P_h, 1024*t_ML,h, 2306*t_FAL,h, 496*t_SLH,h).
  W1-b  Each charged class k (each R6.5 row, the SR-1H envelope, legacy weight) must satisfy
        t_k,h / C_k <= 1.2 * H*_h / 4,000,000. Every within-1.2x claim refers to H*.
  W1-c  Certificate (exact integers): 6*C_k*H_k >= 5*4,000,000 for each R6.5 row, and D >= R9.13 D(t_SR1H,h).
        Then sum_k n_k*t_k <= 1.2*H*_h for every block within 4,000,000 charged WU.
  W1-d  D stays priced against P. P <= H*, so this is conservative and needs no change.
This script times stock liboqs verification of the three R6.5 schemes and the R9.19 kernels on one pinned
core, finds the worst integer block with Z3 Optimize, and reports which anchor binds.
Usage: python3 <this>                 reference gate (x86-64; host treated as the R9.19 reference, P = 209.77 ms)
       python3 <this> --host-profile  per-host PQ verify medians to append to T-119 shards
'''
import importlib.util
import json
import statistics
import sys
import tempfile
import time
import warnings
from fractions import Fraction as Fr
from pathlib import Path

warnings.filterwarnings('ignore')
import z3  # noqa: E402

HERE = Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location('r919', str(HERE / 'sit_bip_0501_r9_19_host_relative_debit.py'))
R19 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(R19)
R18 = R19.R

BLOCK = 4_000_000
P_MS = R18.P_MS
T_R916 = R18.T_R916
D_SR = 1_280_000
ROWS = [
    ('ML-DSA-44', 3256, 1024, ['ML-DSA-44'], 16, 8),
    ('Falcon-padded-512', 1446, 2306, ['Falcon-padded-512'], 16, 8),
    ('SLH-DSA-SHA2-128s', 6721, 496, ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple'], 3, 3),
]
PANELS = 9


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def fr(x):
    return Fr(x).limit_denominator(10 ** 7)


def q(x):
    return z3.Q(x.numerator, x.denominator)


def rat(v):
    v = z3.simplify(v)
    return Fr(v.numerator_as_long(), v.denominator_as_long())


def time_scheme(oqs, mech, nkeys, reps):
    sig = oqs.Signature(mech)
    items = []
    for i in range(nkeys):
        pk = sig.generate_keypair()
        msg = bytes([(i * 37 + j) % 256 for j in range(32)])
        items.append((msg, sig.sign(msg), pk))
    rejects = 0
    for msg, s, pk in items:
        require(sig.verify(msg, s, pk), mech + ' rejected a valid signature')
        bad = bytes([msg[0] ^ 1]) + msg[1:]
        require(not sig.verify(bad, s, pk), mech + ' accepted a changed digest')
        rejects += 1
    for msg, s, pk in items:
        sig.verify(msg, s, pk)
    per = []
    for _ in range(PANELS):
        t0 = time.thread_time_ns()
        for _r in range(reps):
            for msg, s, pk in items:
                sig.verify(msg, s, pk)
        per.append((time.thread_time_ns() - t0) / (reps * len(items)) / 1e6)
    return {'mech': mech, 'sig_bytes': len(items[0][1]), 'pk_bytes': len(items[0][2]), 'keys': nkeys,
            'verifies_timed': PANELS * reps * nkeys, 'changed_digest_rejected': rejects,
            'median_ms': statistics.median(per), 'worst_ms': max(per), 'min_ms': min(per)}


def measure():
    arch, flags = R18.arch_flags()
    with tempfile.TemporaryDirectory() as td:
        lib = R19.build(Path(td), flags)
        core, prof, spread = R19.profile(lib)
    import oqs
    en = set(oqs.get_enabled_sig_mechanisms())
    pq, missing = {}, []
    for name, _c, _h, aliases, nk, reps in ROWS:
        mech = next((a for a in aliases if a in en), None)
        if mech is None:
            missing.append(name)
            continue
        pq[name] = time_scheme(oqs, mech, nk, reps)
    return arch, flags, core, prof, spread, pq, missing


def block_model(t, C, t_sr, legacy):
    n = {k: z3.Int('n_' + k.replace('-', '_').replace('+', 'p')) for k in t}
    nsr, w = z3.Int('n_sr1h'), z3.Real('w_legacy')
    cons = [nsr >= 0, w >= 0] + [v >= 0 for v in n.values()]
    cons.append(z3.Sum([z3.ToReal(n[k]) * C[k] for k in t] + [z3.ToReal(nsr) * D_SR, w]) <= BLOCK)
    work = z3.Sum([z3.ToReal(n[k]) * q(t[k]) for k in t] + [z3.ToReal(nsr) * q(t_sr), w * q(legacy)])
    return n, nsr, w, cons, work


def worst_block(t, C, t_sr, legacy):
    n, nsr, w, cons, work = block_model(t, C, t_sr, legacy)
    o = z3.Optimize()
    o.add(*cons)
    o.maximize(work)
    require(o.check() == z3.sat, 'optimizer failed')
    m = o.model()
    counts = {k: m.eval(n[k], model_completion=True).as_long() for k in t}
    counts['SR-1H'] = m.eval(nsr, model_completion=True).as_long()
    wl = rat(m.eval(w, model_completion=True))
    val = rat(m.eval(work, model_completion=True))
    charged = sum(counts[k] * C[k] for k in t) + counts['SR-1H'] * D_SR + wl
    require(charged <= BLOCK, 'optimizer block over weight')
    return val, counts, wl


def exceeds(t, C, t_sr, legacy, bound):
    _n, _nsr, _w, cons, work = block_model(t, C, t_sr, legacy)
    s = z3.Solver()
    s.add(*cons)
    s.add(work > q(bound))
    return str(s.check())


def analyse(prof, pq, stat):
    C = {r[0]: r[1] for r in ROWS}
    H = {r[0]: r[2] for r in ROWS}
    t = {k: fr(v[stat]) for k, v in pq.items()}
    a_ref = fr(prof['aes128ctr_ms'])
    x = fr(min(prof['chacha12_l4_ms'], prof['chacha12_l8_ms']))
    t_sr = T_R916 + max(Fr(0), x - a_ref)
    d_need = R18.debit(t_sr)
    covered = d_need is not None and d_need <= D_SR
    anchors = {'P_ref': P_MS}
    for k in t:
        anchors['block_of_' + k] = H[k] * t[k]
    hname = max(anchors, key=lambda k: anchors[k])
    hstar = anchors[hname]
    legacy = Fr(6, 5) * P_MS / BLOCK
    dens = {k: t[k] / C[k] for k in t}
    dens['SR-1H'] = t_sr / D_SR
    dens['legacy_r9x_model'] = legacy
    best, counts, wl = worst_block(t, C, t_sr, legacy)
    lp = BLOCK * max(dens.values())
    require(best <= lp, 'integer optimum above LP bound')
    for k in t:
        require(best >= (BLOCK // C[k]) * t[k], 'optimizer below pure block of ' + k)
    return {
        't_ms': {k: round(float(v), 6) for k, v in t.items()},
        't_sr1h_ms': round(float(t_sr), 4), 'd_needed_wu': d_need, 'sr1h_debit_covers_host': covered,
        'anchors_ms': {k: round(float(v), 4) for k, v in anchors.items()},
        'hstar_anchor': hname, 'hstar_ms': round(float(hstar), 4),
        'density_ns_per_wu': {k: round(float(v * 10 ** 6), 4) for k, v in dens.items()},
        'classes_denser_than_1p2P': sorted(k for k, v in dens.items() if v > legacy),
        'pure_block_ratio_vs_P': {k: round(float((BLOCK // C[k]) * t[k] / P_MS), 4) for k in t},
        'worst_block': {'counts': counts, 'legacy_wu': round(float(wl), 2), 'work_ms': round(float(best), 4),
                        'ratio_vs_P': round(float(best / P_MS), 4), 'ratio_vs_hstar': round(float(best / hstar), 4)},
        'lp_bound_ms': round(float(lp), 4),
        'exceeds_1p2_P': exceeds(t, C, t_sr, legacy, Fr(6, 5) * P_MS),
        'exceeds_1p2_hstar': exceeds(t, C, t_sr, legacy, Fr(6, 5) * hstar),
    }


def main():
    t0 = time.time()
    require(sys.platform.startswith('linux'), 'Linux required')
    arch, flags, core, prof, spread, pq, missing = measure()
    if '--host-profile' in sys.argv:
        print(json.dumps({'mode': 'host_profile', 'rule': 'SIT-BIP-0001 W1', 'arch': arch, 'flags': flags,
                          'pinned_cpu': core, 'r919_median': {k: round(v, 4) for k, v in prof.items()},
                          'pq_verify': pq, 'missing': missing, 'status': 'PASS',
                          'runtime_s': round(time.time() - t0, 2)}, indent=1))
        return
    require(arch == 'x86_64', 'reference gate runs on the x86-64 reference host')
    require('ML-DSA-44' in pq and 'Falcon-padded-512' in pq, 'ML-DSA-44 and Falcon-padded-512 are required')
    C = {r[0]: r[1] for r in ROWS}
    H = {r[0]: r[2] for r in ROWS}
    cert = {k: 6 * C[k] * H[k] >= 5 * BLOCK for k in C}
    require(all(cert.values()), 'R6.5 row certificate failed: %s' % cert)
    res = {s: analyse(prof, pq, s) for s in ('median_ms', 'worst_ms')}
    for s, r in res.items():
        if r['sr1h_debit_covers_host']:
            require(r['exceeds_1p2_hstar'] == 'unsat', 'W1 theorem failed on %s timings' % s)
    med = res['median_ms']
    wb = med['worst_block']
    if med['exceeds_1p2_P'] == 'sat':
        finding = ('PQ filler is denser than the R9.x model: worst integer block %.4fx P = %.4fx H* (%s). '
                   'R9.12-R9.19 mix lemmas hold against H*, not P; no charge changes.' % (wb['ratio_vs_P'], wb['ratio_vs_hstar'], med['hstar_anchor']))
    else:
        finding = ('P binds on this host: no block mixing SR-1H, the R6.5 rows and legacy weight exceeds 1.2x P '
                   '(worst %.4fx P). The R9.x lemmas extend to PQ filler.' % wb['ratio_vs_P'])
    out = {
        'rule': 'SIT-BIP-0001 W1: one honest-work anchor H* = max(P, 1024 t_ML, 2306 t_FAL, 496 t_SLH)',
        'arch': arch, 'flags': flags, 'pinned_cpu': core,
        'r919_median': {k: round(v, 4) for k, v in prof.items()}, 'r919_max_over_min': spread,
        'pq_verify': pq, 'missing_schemes': missing,
        'row_certificate_6CH_ge_5B': cert,
        'analysis': res,
        'finding': finding,
        'rule_text': {
            'W1-a': 'Honest work on host h is H*_h = max(P_h, 1024 t_ML,h, 2306 t_FAL,h, 496 t_SLH,h).',
            'W1-b': 'Every charged class must satisfy t_k,h / C_k <= 1.2 H*_h / 4,000,000; within-1.2x claims refer to H*.',
            'W1-c': 'Exact certificate: 6 C_k H_k >= 20,000,000 per R6.5 row and D >= R9.13 D(t_SR1H,h) imply every block <= 1.2 H*_h.',
            'W1-d': 'D stays priced against P (P <= H*), which is conservative. 0 consensus bytes; no charge changes.'},
        'gates': ['Append --host-profile PQ verify medians to T-119 shards so H*_h is measured per board',
                  'Add FE-1 (C_FE = 1,591 WU) and the R6.27 compact rows as classes once their verify paths share this harness',
                  'P = 209.77 ms is the Turn 1712 measurement; this host is treated as reference by the R9.19 convention'],
        'scope': 'Stock liboqs verification through the Python binding (call overhead included, which overstates PQ density); R9.19 kernels on the same pinned core; attacker-favourable charge model with no stripped-input or framing weight. No bitcoind. The debit is block space paid to miners, not a burn. v0.9 unaffected.',
        'status': 'PASS',
        'runtime_s': round(time.time() - t0, 2),
    }
    print(json.dumps(out, indent=1))
    print('PASS: W1 H*=%s %.2f ms vs P 209.77 | worst block %.4fx P %.4fx H* | exceeds 1.2P %s | exceeds 1.2H* %s | SR-1H covered %s | missing %s' % (
        med['hstar_anchor'], med['hstar_ms'], wb['ratio_vs_P'], wb['ratio_vs_hstar'],
        med['exceeds_1p2_P'], med['exceeds_1p2_hstar'], med['sr1h_debit_covers_host'], missing))


if __name__ == '__main__':
    main()
