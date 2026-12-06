#!/usr/bin/env python3
# Red-Team R6.28.2-F1 (Agent 04): attack SIT-BIP-0002 R6.28.2 (Turn 1547).
# R6.28.2 makes an SQIsign-p324-3 row require five empirically learned bits to be
# zero and has the wallet re-sign until they are. Turn 1547 learned the mask on 4 keys,
# tested 4 held-out keys, and signed a different message on every attempt.
# This audit imports R6.28.2 unmodified and asks:
#  A. Mask completeness: on 48 fresh keys, does any single-bit flip outside the mask
#     verify, on ordinary signatures or on mask-zero signatures?
#  B. Termination: a real wallet re-signs the SAME payment digest. Does liboqs give a
#     fresh signature every attempt, and how many attempts does one payment take
#     (mean, p99, p99.9, observed max)?
#  C. Bit structure: are the mask bits uniform and independent, and can a signer
#     clear them (canonicalize) instead of re-signing?
# Scope: one x86 liboqs build via liboqs-python; single-bit flips only (R6.28.1 already
# ran byte-exhaustive panels); the mask is still empirical, not derived from the spec.
import os, sys, json, time, math, hashlib, warnings, importlib.util
import multiprocessing as mp
warnings.filterwarnings('ignore')
import oqs
import z3

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
R_PATH = os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0002_r6_28_2_mask_zero_resign.py')
_spec = importlib.util.spec_from_file_location('r6282', R_PATH)
R = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(R)

ALG = R.ALG
MASK = [tuple(x) for x in R.T1537_MASK]
MB = R.mask_bytes(MASK)
MASKSET = set(MASK)
K = 48
PANEL = 16
CAP = 4096
CLEAR_PER_KEY = 8
PAY_I = 999999
NPROC = min(32, os.cpu_count() or 1)
T0 = time.time()


def log(m):
    print(f'[rt-r6282 {time.time()-T0:7.2f}s] {m}', file=sys.stderr, flush=True)


def msg(k, i):
    return hashlib.sha256(b'sit-bip-0002/rt-r6.28.2-f1/%d/%d' % (k, i)).digest()


_G = {}


def _init():
    warnings.filterwarnings('ignore')
    _G['v'] = oqs.Signature(ALG)


def _ver(m, s, pk):
    return bool(_G['v'].verify(m, s, pk))


def t_keygen(k):
    with oqs.Signature(ALG) as s:
        t = time.thread_time_ns()
        pk = s.generate_keypair()
        dt = time.thread_time_ns() - t
        sk = s.export_secret_key()
    return k, bytes(pk), bytes(sk), dt


def t_panel(a):
    k, pk, sk = a
    rows = []
    with oqs.Signature(ALG, sk) as s:
        for i in range(PANEL):
            m = msg(k, i)
            t = time.thread_time_ns()
            sig = bytes(s.sign(m))
            dt = time.thread_time_ns() - t
            rows.append((i, sig, _ver(m, sig, pk), _ver(msg(k, i + 1000000), sig, pk), dt))
    return k, rows


def t_grind(a):
    # One payment: the wallet re-signs the SAME digest until every mask bit is zero.
    k, pk, sk = a
    m = msg(k, PAY_I)
    ns, seen, n = [], set(), 0
    with oqs.Signature(ALG, sk) as s:
        while n < CAP:
            t = time.thread_time_ns()
            sig = bytes(s.sign(m))
            ns.append(time.thread_time_ns() - t)
            n += 1
            seen.add(hashlib.sha256(sig).digest())
            if R.mask_zero(sig, MB):
                return k, n, sig, _ver(m, sig, pk), _ver(msg(k, PAY_I + 1), sig, pk), ns, len(seen)
    return k, n, None, False, False, ns, len(seen)


def t_flip(a):
    k, kind, pk, m, sig, b = a
    acc = []
    for t in range(8):
        x = bytearray(sig)
        x[b] ^= (1 << t)
        if _ver(m, bytes(x), pk):
            acc.append((t, (sig[b] >> t) & 1, R.mask_zero(bytes(x), MB)))
    return k, kind, b, acc


def t_clear(a):
    k, pk, m, sig = a
    x = bytearray(sig)
    for b, mm in MB.items():
        x[b] &= (~mm) & 0xFF
    return k, _ver(m, bytes(x), pk)


def z3_position(L, pos):
    # Can a mask-zero signature and its single-bit mutant at pos BOTH satisfy the predicate?
    n = 8 * L
    mv = 0
    for b, t in MASK:
        mv |= 1 << (8 * b + t)
    s = z3.BitVec('s', n)
    Mv = z3.BitVecVal(mv, n)
    e = z3.BitVecVal(1 << pos, n)
    sol = z3.Solver()
    sol.add((s & Mv) == 0, ((s ^ e) & Mv) == 0)
    return str(sol.check())


def q_attempts(p, q):
    return math.ceil(math.log(1 - q) / math.log(1 - p))


def newd():
    return {'mutants': 0, 'accepted': 0, 'inside_mask': 0, 'outside_mask': 0,
            'mutant_is_mask_zero': 0, 'keys_with_accept': set(), 'keys_outside': set(),
            'positions': {}, 'one_to_zero': 0, 'zero_to_one': 0}


def main():
    if ALG not in oqs.get_enabled_sig_mechanisms():
        print(json.dumps({'status': 'FAIL', 'reason': ALG + ' not enabled'}))
        sys.exit(1)
    with oqs.Signature(ALG) as s0:
        L = int(s0.details['length_signature'])
    log(f'import R6.28.2 unmodified ({os.path.relpath(R_PATH, ROOT)}); mask {MASK}; {K} fresh keys; L={L} B; {NPROC} procs')
    ctx = mp.get_context('fork')
    integ = {'bad_len': 0, 'honest_verify_fail': 0, 'changed_msg_accept': 0}
    with ctx.Pool(NPROC, initializer=_init) as pool:
        kg = pool.map(t_keygen, range(K), chunksize=1)
        keys = {r[0]: (r[1], r[2]) for r in kg}
        kg_ms = sorted(r[3] / 1e6 for r in kg)
        log(f'keygen: {K} keys, median {kg_ms[K // 2]:.1f} ms')
        panel = dict(pool.map(t_panel, [(k, keys[k][0], keys[k][1]) for k in range(K)], chunksize=1))
        panel_ns = []
        for k, rows in panel.items():
            for i, sig, ok, bad, dt in rows:
                integ['bad_len'] += int(len(sig) != L)
                integ['honest_verify_fail'] += int(not ok)
                integ['changed_msg_accept'] += int(bad)
                panel_ns.append(dt)
        log(f'panel: {K * PANEL} unconditioned signatures')
        grind = {r[0]: r for r in pool.map(t_grind, [(k, keys[k][0], keys[k][1]) for k in range(K)], chunksize=1)}
        grind_ns = []
        for k, r in grind.items():
            grind_ns += r[5]
            if r[2] is not None:
                integ['bad_len'] += int(len(r[2]) != L)
                integ['honest_verify_fail'] += int(not r[3])
                integ['changed_msg_accept'] += int(r[4])
        attempts = [grind[k][1] for k in range(K)]
        found = [k for k in range(K) if grind[k][2] is not None]
        fresh_ok = all(grind[k][6] == grind[k][1] for k in range(K))
        log(f'grind: found {len(found)}/{K}, attempts sum {sum(attempts)}, max {max(attempts)}, fresh each attempt {fresh_ok}')

        tasks = []
        for k in range(K):
            pk = keys[k][0]
            tasks += [(k, 'ordinary', pk, msg(k, 0), panel[k][0][1], b) for b in range(L)]
            if grind[k][2] is not None:
                tasks += [(k, 'mask_zero', pk, msg(k, PAY_I), grind[k][2], b) for b in range(L)]
        flips = pool.map(t_flip, tasks, chunksize=16)
        log(f'flip sweep: {len(tasks) * 8} single-bit mutants')

        ctasks = []
        for k in range(K):
            for i, sig, ok, bad, dt in panel[k][:CLEAR_PER_KEY]:
                if not R.mask_zero(sig, MB):
                    ctasks.append((k, keys[k][0], msg(k, i), sig))
        clears = pool.map(t_clear, ctasks, chunksize=4)
        log(f'clear-to-canonical probe: {len(ctasks)} signatures with mask bits set')

    per = {'ordinary': newd(), 'mask_zero': newd()}
    all_pos = set()
    for k, kind, b, acc in flips:
        d = per[kind]
        d['mutants'] += 8
        for t, orig, mz in acc:
            d['accepted'] += 1
            all_pos.add((b, t))
            key = f'{b}.{t}'
            d['positions'][key] = d['positions'].get(key, 0) + 1
            d['keys_with_accept'].add(k)
            if (b, t) in MASKSET:
                d['inside_mask'] += 1
            else:
                d['outside_mask'] += 1
                d['keys_outside'].add(k)
            if mz:
                d['mutant_is_mask_zero'] += 1
            if orig:
                d['one_to_zero'] += 1
            else:
                d['zero_to_one'] += 1
    for d in per.values():
        d['keys_with_accept'] = len(d['keys_with_accept'])
        d['keys_outside'] = sorted(d['keys_outside'])

    N = K * PANEL
    psigs = [row[1] for k in range(K) for row in panel[k]]
    bit_freq = {f'{b}.{t}': round(sum((s[b] >> t) & 1 for s in psigs) / N, 5) for b, t in MASK}
    p0_panel = sum(R.mask_zero(s, MB) for s in psigs) / N
    p0_indep = 1.0
    for v in bit_freq.values():
        p0_indep *= (1 - v)
    p0_geom = len(found) / sum(attempts) if sum(attempts) else 0.0
    p = p0_geom if p0_geom > 0 else p0_panel
    gs = sorted(grind_ns)
    med_sign_ms = gs[len(gs) // 2] / 1e6 if gs else None
    sa = sorted(attempts)
    signer = {'same_digest_resign': True, 'fresh_signature_every_attempt': fresh_ok,
              'payments_completed': len(found), 'cap_attempts': CAP,
              'attempts_median': sa[K // 2], 'attempts_max': sa[-1], 'attempts_total': sum(attempts),
              'p_mask_zero_geometric_mle': round(p0_geom, 6), 'median_sign_ms': round(med_sign_ms, 3) if med_sign_ms else None}
    if p > 0:
        signer['expected_attempts'] = round(1 / p, 2)
        signer['p99_attempts'] = q_attempts(p, 0.99)
        signer['p999_attempts'] = q_attempts(p, 0.999)
        if med_sign_ms:
            signer['expected_payment_sign_s'] = round(med_sign_ms / p / 1000, 3)
            signer['p99_payment_sign_s'] = round(med_sign_ms * q_attempts(p, 0.99) / 1000, 3)
            signer['p999_payment_sign_s'] = round(med_sign_ms * q_attempts(p, 0.999) / 1000, 3)

    clear_ok = sum(1 for _, ok in clears if ok)
    zpos = {}
    for b, t in sorted(all_pos | MASKSET):
        r = z3_position(L, 8 * b + t)
        zpos[f'{b}.{t}'] = {'both_mask_zero': r, 'in_mask': (b, t) in MASKSET}
    z3_consistent = all((v['both_mask_zero'] == 'unsat') == v['in_mask'] for v in zpos.values())

    exp_mut = 8 * L * (K + len(found))
    counts_ok = (per['ordinary']['mutants'] + per['mask_zero']['mutants']) == exp_mut
    integ_ok = all(v == 0 for v in integ.values())
    status = 'PASS' if (integ_ok and counts_ok and z3_consistent and N > 0) else 'FAIL'

    f2 = (len(found) < K) or (not fresh_ok)
    f1 = (per['ordinary']['outside_mask'] > 0 or per['mask_zero']['outside_mask'] > 0
          or per['mask_zero']['mutant_is_mask_zero'] > 0)
    uniform = all(abs(v - 0.5) < 0.1 for v in bit_freq.values())
    if f2:
        verdict = (f'R6.28.2-F2 CONFIRMED: same-digest re-sign completed {len(found)}/{K} payments '
                   f'(fresh each attempt={fresh_ok}); the re-sign loop is not a safe wallet rule as written')
    elif f1:
        verdict = (f'R6.28.2-F1 CONFIRMED: flips outside the 5-bit mask verify (ordinary {per["ordinary"]["outside_mask"]}, '
                   f'mask-zero {per["mask_zero"]["outside_mask"]}) on keys {sorted(set(per["ordinary"]["keys_outside"]) | set(per["mask_zero"]["keys_outside"]))}; '
                   'an empirical mask is incomplete, so an SQIsign row needs a spec-derived canonical decode (R6.27.2)')
    else:
        verdict = (f'R6.28.2 HOLDS on {K} fresh keys: 0 flips outside the mask verify, 0 mask-zero mutants survive; '
                   f're-sign terminates on the same digest in {len(found)}/{K} payments (max {sa[-1]} attempts)')
    out = {
        'target': 'SIT-BIP-0002 R6.28.2 (Turn 1547): SQIsign-p324-3 mask-zero predicate + wallet re-sign (0 consensus B)',
        'alg': ALG, 'sig_len_B': L, 'keys': K, 'mask': MASK, 'nproc': NPROC,
        'keygen_median_ms': round(kg_ms[K // 2], 3),
        'A_mask_completeness': per,
        'B_signer_cost': signer,
        'C_bit_structure': {'panel_sigs': N, 'bit_set_freq': bit_freq, 'bits_near_uniform': uniform,
                            'p_mask_zero_panel': round(p0_panel, 6), 'p_mask_zero_if_independent': round(p0_indep, 6),
                            'clear_probe_sigs': len(ctasks), 'clear_probe_verify': clear_ok,
                            'signer_can_canonicalize_by_clearing': bool(ctasks) and clear_ok == len(ctasks)},
        'z3_positions': zpos, 'z3_consistent_with_mask': z3_consistent,
        'integrity': integ, 'mutant_counts_complete': counts_ok,
        'verdict': verdict,
        'severity': 'non-blocking for v0.8 (SQIsign row unregistered, adopted rows unchanged); F1/F2 would block any future SQIsign row',
        'scope': 'single x86 liboqs build via liboqs-python; single-bit flips; mask still empirical, not derived from the SQIsign spec; AVX2/ref/NEON paths not compared',
        'status': status, 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(out, indent=1))
    print(f'{status}: {verdict}; E[attempts]={signer.get("expected_attempts")} p99={signer.get("p99_attempts")} '
          f'clear-probe {clear_ok}/{len(ctasks)}; bit freq {bit_freq}')
    sys.exit(0 if status == 'PASS' else 1)


if __name__ == '__main__':
    main()
