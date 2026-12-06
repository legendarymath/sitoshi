#!/usr/bin/env python3
"""Red-Team FN-DSA-H1: nonce grinding against Falcon-512 HashToPoint verification work.

RECEIPT_KIND = AUDIT_NO_RULE. 0 consensus bytes. No new rule.

Threat. A Falcon-padded-512 verifier derives the challenge c = HashToPoint(nonce || m)
by squeezing SHAKE256 (rate 136 bytes = 68 sixteen-bit words) and keeping words < 5q =
61,445 until 512 are kept. The 40-byte nonce is chosen by the signer. A spender signing
their own inputs can re-sign until every signature needs the maximum feasible number of
squeeze blocks. R6.5 prices a Falcon check at 1,446 WU: floor(4e6/1446) = 2,766 checks vs
the 1.2*H = 2,767.2 limit (H = 2,306), a slack of only 0.0434%. Any per-check inflation
delta above that slack breaks the 1.2x ceiling for a block of ground signatures.

This audit:
  A. exact block-count distribution B (integer binomials), E[B], and grinding work for B>=10;
     whether B=10 is grindable is a FINDING (threshold 2^-64 per signature, conservative),
     not a sanity check -- it selects b_max, it cannot invalidate the audit;
  B. cross-checks its HashToPoint against the independent replay module and confirms the
     replay verifier accepts liboqs signatures (same hash input);
  C. times liboqs verify on real signatures grouped by B (interleaved, 64 per group);
  D. measures one Keccak-f squeeze block (hashlib SHAKE256) and derives the vartime-verifier
     inflation delta_vt = (B_max - E[B]) * t_block / t_verify;
  E. Z3: B >= 8 always; breach at 1,446 WU iff delta > slack; reprice C' fits.
The Python call overhead is included in t_verify, which understates delta (conservative).
Exit 0 iff all sanity checks pass; the verdict (CLOSED or OPEN + reprice) is printed either way.
"""
import hashlib, importlib.util, json, math, os, random, statistics, sys, time
from fractions import Fraction
from math import comb
from pathlib import Path

import mpmath
import oqs
import z3

RECEIPT_KIND = 'AUDIT_NO_RULE'
ROOT = Path(__file__).resolve().parents[2]
REPLAY = ROOT / 'implementation/crypto/falcon_archive_independent_replay.py'
PROFILE = 'Falcon-padded-512'
N, Q = 512, 12289
ACC, WORD = 5 * Q, 1 << 16          # accept words < 61445 out of 65536
RATE = 136
WPB = RATE // 2                     # 68 words per squeeze block
BLOCK_WU, C_STOCK, H_STOCK = 4_000_000, 1446, 2306
LIMIT = Fraction(6 * H_STOCK, 5)    # 2767.2
GRIND_LOG2_FEASIBLE = -64           # per-signature success prob at/above which B is treated as grindable
N_SIGS, GROUP, ROUNDS, INNER = 600, 64, 40, 8
T0 = time.time()


def log(m):
    print(f'[rt-fndsa-h1 {time.time() - T0:6.2f}s] {m}', file=sys.stderr, flush=True)


def load_replay():
    spec = importlib.util.spec_from_file_location('falcon_replay_h1', REPLAY)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def h2p_blocks(nonce, msg):
    """Return (points, squeeze blocks needed) for Falcon HashToPoint (vartime order)."""
    nblk = 12
    while True:
        out = hashlib.shake_256(nonce + msg).digest(RATE * nblk)
        pts = []
        for w in range(len(out) // 2):
            v = (out[2 * w] << 8) | out[2 * w + 1]
            if v < ACC:
                pts.append(v % Q)
                if len(pts) == N:
                    return pts, w // WPB + 1
        nblk *= 2


def p_kept_ge(n, k):
    a, b = ACC, WORD - ACC
    num = sum(comb(n, i) * a ** i * b ** (n - i) for i in range(k, n + 1))
    return Fraction(num, WORD ** n)


def flog2(fr):
    return float(mpmath.log(mpmath.mpf(fr.numerator) / mpmath.mpf(fr.denominator), 2))


def distribution():
    cdf = {k: p_kept_ge(WPB * k, N) if WPB * k >= N else Fraction(0) for k in range(1, 14)}
    pmf = {k: cdf[k] - cdf.get(k - 1, Fraction(0)) for k in range(1, 14)}
    eb = sum(k * p for k, p in pmf.items())
    mpmath.mp.dps = 60
    tail10 = 1 - cdf[9]
    return cdf, pmf, eb, tail10, flog2(tail10)


def keccak_block_ns():
    seed = bytes(72)
    best = []
    for hi, lo in ((12, 2),):
        for _ in range(7):
            t = time.perf_counter_ns()
            for _ in range(3000):
                hashlib.shake_256(seed).digest(RATE * hi)
            a = time.perf_counter_ns() - t
            t = time.perf_counter_ns()
            for _ in range(3000):
                hashlib.shake_256(seed).digest(RATE * lo)
            b = time.perf_counter_ns() - t
            best.append((a - b) / 3000 / (hi - lo))
    return min(x for x in best if x > 0) if any(x > 0 for x in best) else -1.0, statistics.median(best)


def reprice(delta):
    d = Fraction(delta).limit_denominator(10 ** 12)
    c = C_STOCK
    while (BLOCK_WU // c) * (1 + d) > LIMIT:
        c += 1
    return c


def z3_lemmas(delta, c_new):
    out = {}
    k = z3.Int('k')
    s = z3.Solver(); s.add(WPB * k >= N, k <= 7)
    out['Z1_fewer_than_8_blocks'] = str(s.check())
    d = z3.RealVal(str(Fraction(delta).limit_denominator(10 ** 12)))
    for name, c in (('Z2_breach_at_1446', C_STOCK), ('Z3_breach_at_reprice', c_new)):
        n = z3.Int('n')
        s = z3.Solver()
        s.add(n * c <= BLOCK_WU, (n + 1) * c > BLOCK_WU, z3.ToReal(n) * (1 + d) > z3.RealVal('13836/5'))
        out[name] = str(s.check())
    return out


def main():
    checks = {}
    mod = load_replay()
    cdf, pmf, eb, tail10, log2_tail10 = distribution()
    p8, p9 = pmf[8], pmf[9]
    log(f'exact: P(B<=7) {float(cdf[7])} P8 {float(p8):.6f} P9 {float(p9):.6f} E[B] {float(eb):.6f} log2 P(B>=10) {log2_tail10:.2f}')
    checks['C4_dist_exact'] = cdf[7] == 0 and abs(float(sum(pmf.values())) - 1) < 1e-30
    # Integrity of the tail itself (sanity): finite, strictly inside (0,1), consistent with the pmf.
    tail_from_pmf = sum((p for k, p in pmf.items() if k >= 10), Fraction(0)) + (1 - cdf[13])
    checks['C5_tail_in_range'] = (0 < tail10 < 1 and math.isfinite(log2_tail10) and log2_tail10 < 0
                                  and abs(float(tail_from_pmf - tail10)) < 1e-12)
    # Finding (not a sanity check): can a signer grind every signature to B = 10?
    grind_b10_feasible = log2_tail10 >= GRIND_LOG2_FEASIBLE
    b_max = 10 if grind_b10_feasible else 9
    log2_block_grind = log2_tail10 * -1 + math.log2(BLOCK_WU // C_STOCK)

    rng = random.Random(0x48_31)
    ok = True
    for _ in range(256):
        nonce = bytes(rng.getrandbits(8) for _ in range(40))
        msg = bytes(rng.getrandbits(8) for _ in range(32))
        if h2p_blocks(nonce, msg)[0] != mod.hash_to_point(nonce, msg):
            ok = False
    checks['C1_h2p_matches_replay'] = ok

    signer = oqs.Signature(PROFILE)
    pk = signer.generate_keypair()
    verifier = oqs.Signature(PROFILE)
    sigs = {8: [], 9: []}
    counts = {}
    replay_ok = 0
    for i in range(N_SIGS):
        m = hashlib.sha256(b'FN-DSA-H1 sighash %d' % i).digest()
        sig = signer.sign(m)
        _, b = h2p_blocks(sig[1:41], m)
        counts[b] = counts.get(b, 0) + 1
        if b in sigs and len(sigs[b]) < GROUP:
            sigs[b].append((m, sig))
        if i < 4:
            rec = dict(profile=PROFILE, public_key=pk.hex(), message=m.hex(), signature=sig.hex())
            replay_ok += int(bool(mod.verify(rec)))
    checks['C2_replay_accepts_liboqs'] = replay_ok == 4
    p9_hat = counts.get(9, 0) / N_SIGS
    z9 = (p9_hat - float(p9)) / math.sqrt(float(p9) * (1 - float(p9)) / N_SIGS)
    checks['C3_liboqs_nonce_dist_matches'] = abs(z9) < 4 and len(sigs[8]) == GROUP and len(sigs[9]) == GROUP
    log(f'liboqs sigs {N_SIGS}: blocks {counts} | P9 hat {p9_hat:.4f} z {z9:+.2f}')

    items = [(b, m, s) for b in (8, 9) for (m, s) in sigs[b]]
    per = [[] for _ in items]
    order = list(range(len(items)))
    for r in range(ROUNDS):
        rng.shuffle(order)
        for j in order:
            b, m, s = items[j]
            t = time.perf_counter_ns()
            for _ in range(INNER):
                verifier.verify(m, s, pk)
            per[j].append((time.perf_counter_ns() - t) / INNER)
    med = [statistics.median(x) for x in per]
    g = {b: [med[j] for j in range(len(items)) if items[j][0] == b] for b in (8, 9)}
    mean8, mean9 = statistics.mean(g[8]), statistics.mean(g[9])
    se = math.sqrt(statistics.variance(g[8]) / GROUP + statistics.variance(g[9]) / GROUP)
    diff = mean9 - mean8
    t_v = float(p8) * mean8 + (1 - float(p8)) * mean9
    liboqs_vartime = diff > 3 * se
    delta_lib = max(0.0, float(p8) * diff) / t_v
    log(f'verify ns: B8 {mean8:.0f} B9 {mean9:.0f} diff {diff:+.0f} se {se:.0f} | t_v {t_v:.0f} | liboqs vartime {liboqs_vartime}')

    t_blk, t_blk_med = keccak_block_ns()
    delta_vt = (b_max - float(eb)) * t_blk / t_v
    delta_vt_b9 = (9 - float(eb)) * t_blk / t_v
    checks['C6_timings_positive'] = t_blk > 0 and t_v > 0
    slack = float(LIMIT / (BLOCK_WU // C_STOCK)) - 1
    delta_bind = max(delta_vt, delta_lib)
    c_new = reprice(delta_bind)
    c_new_b9 = reprice(max(delta_vt_b9, delta_lib))
    z = z3_lemmas(delta_bind, c_new)
    checks['C7_z3_floor'] = z['Z1_fewer_than_8_blocks'] == 'unsat' and z['Z3_breach_at_reprice'] == 'unsat'
    breach = delta_bind > slack
    checks['C8_z3_agrees_with_breach'] = (z['Z2_breach_at_1446'] == 'sat') == breach
    verdict = f'H1_OPEN_REPRICE_FALCON_TO_{c_new}_WU' if breach else 'H1_CLOSED_WITHIN_SLACK'
    log(f'keccak block {t_blk:.1f} ns (med {t_blk_med:.1f}) | b_max {b_max} (B10 grindable {grind_b10_feasible}) | '
        f'delta_vt {delta_vt:.5%} delta_lib {delta_lib:.5%} slack {slack:.5%} | {verdict} | z3 {z}')

    fails = [k for k, v in checks.items() if not v]
    report = dict(
        audit='FN-DSA-H1 HashToPoint nonce grinding', receipt_kind=RECEIPT_KIND, consensus_bytes=0, new_rule=False,
        exact=dict(p_le7=float(cdf[7]), p8=float(p8), p9=float(p9), e_blocks=float(eb), log2_p_ge10=round(log2_tail10, 2),
                   b_max_grindable=b_max),
        findings=dict(grind_b10_feasible=grind_b10_feasible, feasibility_threshold_log2=GRIND_LOG2_FEASIBLE,
                      log2_sigs_per_b10_sig=round(-log2_tail10, 2), log2_sigs_full_block_b10=round(log2_block_grind, 2),
                      sensitivity_bmax9=dict(delta_vartime=delta_vt_b9, reprice_wu=c_new_b9, breach=max(delta_vt_b9, delta_lib) > slack)),
        liboqs=dict(sigs=N_SIGS, block_counts=counts, p9_hat=p9_hat, z9=round(z9, 2), mean8_ns=round(mean8), mean9_ns=round(mean9),
                    diff_ns=round(diff, 1), se_ns=round(se, 1), t_verify_ns=round(t_v), vartime_detected=liboqs_vartime,
                    delta_liboqs=delta_lib),
        keccak_block_ns=round(t_blk, 2), delta_vartime=delta_vt, delta_binding=delta_bind,
        slack_at_1446=slack, checks_at_1446=BLOCK_WU // C_STOCK, limit=float(LIMIT), reprice_wu=c_new,
        z3=z, z3_version=z3.get_version_string(), checks=checks, fails=fails, verdict=verdict,
        scope=['consensus verify CPU only', 'Python call overhead inflates t_verify, so delta is a lower bound',
               'vartime verifier modelled from measured SHAKE256 block cost', 'server core only; ARM64 not timed',
               'B=10 treated as grindable when per-sig prob >= 2^-64 (conservative; full block needs ~2766x that work)'],
        runtime_s=round(time.time() - T0, 2))
    print(json.dumps(report, indent=1, default=str))
    tag = 'PASS' if not fails else 'FAIL'
    print(f'{tag}: FN-DSA-H1 | {verdict} | E[B] {float(eb):.4f} b_max {b_max} log2P(B>=10) {log2_tail10:.1f} | '
          f'keccak {t_blk:.0f} ns t_v {t_v:.0f} ns | delta_vt {delta_vt:.4%} delta_lib {delta_lib:.4%} slack {slack:.4%} | '
          f'reprice {c_new} WU (b_max9: {c_new_b9}) | failed {fails} | {report["runtime_s"]} s')
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())
