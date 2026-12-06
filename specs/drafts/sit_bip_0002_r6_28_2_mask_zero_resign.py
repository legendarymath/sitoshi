#!/usr/bin/env python3
# SIT-BIP-0002 R6.28.2 (Architect, 0 consensus bytes)
# Mask-zero row predicate + signer re-sign for SQIsign-p324-3.
#
# R6.28 (Turn 1537) and R6.28.1 (Turn 1542) found SQIsign substitutions that still
# verify. All of them lie inside the Turn 1537 bit mask, but honest signatures
# sometimes set those bits, so a bare mask failed the R6.28b held-out rule.
# R6.28.2 asks: if a row requires the mask bits to be zero and the wallet re-signs
# (fresh randomness) until they are, does a byte-exhaustive panel on held-out keys
# accept 0 substitutions, and what is the expected re-sign count?
import os, sys, json, time, random, hashlib, warnings
import multiprocessing as mp
warnings.filterwarnings('ignore')
import oqs
from z3 import BitVec, BitVecVal, Solver
import z3

ALG = 'SQIsign-p324-3'
T1537_MASK = [(106, 4), (131, 5), (156, 4), (156, 5), (181, 5)]
LEARN_KEYS, HOLD_KEYS = 4, 4
LEARN_SIGS = 32
FLIP_SIGS_PER_KEY = 2
BATCH, MAX_BATCHES = 32, 16
RAND2 = 2048
NPROC = min(32, os.cpu_count() or 1)
T0 = time.time()


def log(m):
    print(f'[r6.28.2 {time.time()-T0:7.2f}s] {m}', file=sys.stderr, flush=True)


def msg(k, i):
    return hashlib.sha256(b'sit-bip-0002/r6.28.2/%d/%d' % (k, i)).digest()


_G = {}


def _init():
    warnings.filterwarnings('ignore')
    _G['v'] = oqs.Signature(ALG)


def _ver(m, s, pk):
    return bool(_G['v'].verify(m, s, pk))


def t_sign(a):
    sk, pk, k, i = a
    m = msg(k, i)
    with oqs.Signature(ALG, sk) as s:
        t = time.thread_time_ns()
        sig = s.sign(m)
        dt = time.thread_time_ns() - t
    sig = bytes(sig)
    ok = _ver(m, sig, pk)
    bad = _ver(msg(k, i + 1000000), sig, pk)
    return (k, i, sig, ok, bad, dt)


def t_flip(a):
    pk, m, sig, b = a
    acc = []
    for t in range(8):
        x = bytearray(sig)
        x[b] ^= (1 << t)
        if _ver(m, bytes(x), pk):
            acc.append(t)
    return b, acc


def t_byte(a):
    pk, m, sig, b, k = a
    acc = []
    n = 0
    for v in range(256):
        if v == sig[b]:
            continue
        x = bytearray(sig)
        x[b] = v
        n += 1
        if _ver(m, bytes(x), pk):
            acc.append(v)
    return k, b, n, acc


def t_rand2(a):
    pk, m, sig, seed, count, k = a
    rng = random.Random(seed)
    acc = []
    L = len(sig)
    for _ in range(count):
        i, j = rng.sample(range(L), 2)
        x = bytearray(sig)
        x[i] = (x[i] + rng.randrange(1, 256)) & 255
        x[j] = (x[j] + rng.randrange(1, 256)) & 255
        if _ver(m, bytes(x), pk):
            acc.append((i, x[i], j, x[j]))
    return k, count, acc


def mask_bytes(M):
    d = {}
    for b, t in M:
        d[b] = d.get(b, 0) | (1 << t)
    return d


def mask_zero(sig, MB):
    return all((sig[b] & m) == 0 for b, m in MB.items())


def inside_mask(b, old, new, MB):
    return ((old ^ new) & ~MB.get(b, 0) & 0xFF) == 0


def z3_lemmas(MB):
    out = {}
    for b, m in sorted(MB.items()):
        x, y = BitVec('x', 8), BitVec('y', 8)
        mm = BitVecVal(m, 8)
        s = Solver()
        s.add(x & mm == 0, y & mm == 0, x != y, (x ^ y) & ~mm == 0)
        with_pred = str(s.check())
        s2 = Solver()
        s2.add(x != y, (x ^ y) & ~mm == 0)
        without_pred = str(s2.check())
        out[str(b)] = {'mask': m, 'inside_mask_change_with_predicate': with_pred,
                       'inside_mask_change_without_predicate': without_pred}
    return out


def main():
    if ALG not in oqs.get_enabled_sig_mechanisms():
        print(json.dumps({'status': 'FAIL', 'reason': ALG + ' not enabled'}))
        sys.exit(1)
    ctx = mp.get_context('fork')
    with oqs.Signature(ALG) as s0:
        L = int(s0.details['length_signature'])
    keys = []
    for k in range(LEARN_KEYS + HOLD_KEYS):
        with oqs.Signature(ALG) as s:
            pk = s.generate_keypair()
            keys.append((bytes(pk), bytes(s.export_secret_key())))
    log(f'{len(keys)} keys, L={L} B, {NPROC} procs')
    integ = {'honest_verify_fail': 0, 'changed_msg_accept': 0, 'bad_len': 0}
    sign_ns = []

    def tally(r):
        if len(r[2]) != L:
            integ['bad_len'] += 1
        if not r[3]:
            integ['honest_verify_fail'] += 1
        if r[4]:
            integ['changed_msg_accept'] += 1
        sign_ns.append(r[5])

    with ctx.Pool(NPROC, initializer=_init) as pool:
        learn = pool.map(t_sign, [(keys[k][1], keys[k][0], k, i)
                                  for k in range(LEARN_KEYS) for i in range(LEARN_SIGS)])
        for r in learn:
            tally(r)
        log(f'learn: {len(learn)} honest sigs on keys 0..{LEARN_KEYS-1}')
        flip_set = [r for r in learn if r[1] < FLIP_SIGS_PER_KEY]
        tasks = [(keys[r[0]][0], msg(r[0], r[1]), r[2], b) for r in flip_set for b in range(L)]
        res = pool.map(t_flip, tasks, chunksize=8)
        learned = sorted({(b, t) for b, acc in res for t in acc})
        learn_flip_acc = sum(len(acc) for _, acc in res)
        M = sorted(set(learned) | set(T1537_MASK))
        MB = mask_bytes(M)
        log(f'learn flips: {len(tasks)*8} verifies, {learn_flip_acc} accepted, positions {learned}; mask {M}')
        freq = {f'{b}.{t}': sum((r[2][b] >> t) & 1 for r in learn) for b, t in M}
        p0_learn = sum(mask_zero(r[2], MB) for r in learn) / len(learn)

        selected, attempts, hold_all = {}, {}, []
        hold_keys = list(range(LEARN_KEYS, LEARN_KEYS + HOLD_KEYS))
        for batch in range(MAX_BATCHES):
            pending = [k for k in hold_keys if k not in selected]
            if not pending:
                break
            out = pool.map(t_sign, [(keys[k][1], keys[k][0], k, batch * BATCH + j)
                                    for k in pending for j in range(BATCH)])
            for r in out:
                tally(r)
                hold_all.append(r)
            for k in pending:
                for r in sorted([r for r in out if r[0] == k], key=lambda r: r[1]):
                    if mask_zero(r[2], MB):
                        selected[k] = r
                        attempts[k] = r[1] + 1
                        break
        p0_hold = sum(mask_zero(r[2], MB) for r in hold_all) / max(1, len(hold_all))
        log(f'holdout: selected {len(selected)}/{HOLD_KEYS} mask-zero sigs, attempts {attempts}')

        tasks = [(keys[k][0], msg(k, r[1]), r[2], b, k) for k, r in selected.items() for b in range(L)]
        res = pool.map(t_byte, tasks, chunksize=4)
        per = {k: {'byte_mutants': 0, 'verify_accepted': 0, 'outside_mask': 0, 'after_predicate': 0,
                   'examples': []} for k in selected}
        for k, b, n, acc in res:
            d = per[k]
            d['byte_mutants'] += n
            orig = selected[k][2][b]
            for v in acc:
                d['verify_accepted'] += 1
                if not inside_mask(b, orig, v, MB):
                    d['outside_mask'] += 1
                if (v & MB.get(b, 0)) == 0:
                    d['after_predicate'] += 1
                if len(d['examples']) < 8:
                    d['examples'].append([b, orig, v])
        log('byte panel done: ' + json.dumps({k: [d['byte_mutants'], d['verify_accepted'], d['after_predicate']] for k, d in per.items()}))

        chunk = 256
        rt = []
        for k, r in selected.items():
            for c in range(RAND2 // chunk):
                rt.append((keys[k][0], msg(k, r[1]), r[2], 7919 * k + c, chunk, k))
        r2 = pool.map(t_rand2, rt)
        rand2 = {k: {'mutants': 0, 'verify_accepted': 0, 'after_predicate': 0} for k in selected}
        for k, cnt, acc in r2:
            rand2[k]['mutants'] += cnt
            for (i, vi, j, vj) in acc:
                rand2[k]['verify_accepted'] += 1
                x = bytearray(selected[k][2])
                x[i] = vi
                x[j] = vj
                if mask_zero(x, MB):
                    rand2[k]['after_predicate'] += 1
        log('rand2 done')

    zl = z3_lemmas(MB)
    z3_ok = all(v['inside_mask_change_with_predicate'] == 'unsat' and
                v['inside_mask_change_without_predicate'] == 'sat' for v in zl.values())
    byte_ok = all(d['byte_mutants'] == 255 * L for d in per.values())
    integ_ok = all(v == 0 for v in integ.values())
    pred_byte = sum(d['after_predicate'] for d in per.values())
    pred_r2 = sum(d['after_predicate'] for d in rand2.values())
    outside = sum(d['outside_mask'] for d in per.values())
    closes = (len(selected) == HOLD_KEYS and pred_byte == 0 and pred_r2 == 0 and outside == 0 and p0_learn > 0)
    sign_ns.sort()
    med_sign_ms = sign_ns[len(sign_ns) // 2] / 1e6 if sign_ns else None
    exp_resign = (1.0 / p0_learn) if p0_learn > 0 else None
    status = 'PASS' if (integ_ok and byte_ok and z3_ok) else 'FAIL'
    out = {
        'spec': 'SIT-BIP-0002 R6.28.2: mask-zero row predicate + signer re-sign for SQIsign-p324-3 (0 consensus bytes)',
        'alg': ALG, 'sig_len_B': L, 'nproc': NPROC,
        'learn': {'keys': list(range(LEARN_KEYS)), 'honest_sigs': len(learn),
                  'flip_sigs': len(flip_set), 'flip_verifies': len(flip_set) * L * 8,
                  'flip_accepted': learn_flip_acc, 'accepted_positions': learned,
                  'mask': M, 'mask_bits': len(M), 'honest_bit_set_counts': freq,
                  'p_mask_zero_unbiased': round(p0_learn, 5)},
        'signer': {'expected_signs_per_payment': (round(exp_resign, 3) if exp_resign else None),
                   'median_sign_ms': (round(med_sign_ms, 3) if med_sign_ms else None),
                   'expected_sign_ms': (round(exp_resign * med_sign_ms, 3) if exp_resign and med_sign_ms else None),
                   'holdout_attempts_to_first_mask_zero': {str(k): v for k, v in attempts.items()},
                   'holdout_p_mask_zero_stopping_biased': round(p0_hold, 5)},
        'holdout': {'keys': [str(k) for k in selected], 'byte_panel': {str(k): v for k, v in per.items()},
                    'rand2': {str(k): v for k, v in rand2.items()},
                    'accepted_after_predicate_byte': pred_byte, 'accepted_after_predicate_rand2': pred_r2,
                    'verify_accepted_outside_mask': outside},
        'z3': zl, 'z3_ok': z3_ok, 'integrity': integ, 'byte_counts_complete': byte_ok,
        'closes_r628b_on_this_panel': closes,
        'rule': 'R6.28.2: row predicate checks every mask bit equals 0 before verify (counts toward rho); wallet re-signs with fresh randomness until mask-zero; SQIsign row stays unregistered for v0.8 pending multi-path rerun',
        'consensus_bytes': 0,
        'scope': 'single x86 liboqs build via liboqs-python; byte-exhaustive on 1 mask-zero sig per held-out key; sampled two-byte; mask learned empirically, not derived from the SQIsign spec',
        'status': status, 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(out, indent=1))
    print(f'{status}: R6.28.2 mask {len(M)} bits, p0={p0_learn:.4f}, expected signs={exp_resign}, '
          f'held-out accepted after predicate byte={pred_byte} rand2={pred_r2}, outside mask={outside}, closes={closes}')
    sys.exit(0 if status == 'PASS' else 1)


if __name__ == '__main__':
    main()
