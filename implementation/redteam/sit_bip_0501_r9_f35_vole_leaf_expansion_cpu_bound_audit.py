#!/usr/bin/env python3
"""Red-Team audit of SIT-BIP-0501 R9 (Architect, Turn 1690).

R9 moves the SR-1H proof to a FAEST-style VOLE-in-the-head (VOLEitH) format and
quotes ~283 KB for the tau=11 (FAEST-128s) profile. Proof bytes were checked
against the standard-transaction cap; verifier CPU was extrapolated only.

SR1-F35: a VOLEitH verifier must expand every unopened GGM leaf of every
repetition to the full witness length l_hat = l + 2*lambda bits. For FAEST-128s
l = 1,600 bits; for R9 l ~ 204,150 bits (one bit per AND gate plus c_par).
This gate lower-bounds R9 verify time as leaves * l_hat/8 * beta, where beta is
the fastest single-core AES-128-CTR throughput measured on this host or the
per-byte cost implied by liboqs FAEST verify, whichever is lower. It compares a
block of R9 proofs at stock 1 WU/byte with the slowest honest stock block
P = max(H_i * t_i), H = 1024 ML-DSA-44 / 2306 Falcon-padded-512 / 496
SLH-DSA-128s (the SIT-BIP-0303 ceiling counts).

Scope: lower bound only (PRG expansion; GGM hashing, QuickSilver and
Fiat-Shamir work excluded). No VOLEitH proof is built or serialized here.
"""
import json, math, os, re, statistics, subprocess, sys, time, warnings
from pathlib import Path

warnings.filterwarnings('ignore')
ROOT = Path(__file__).resolve().parents[2]
R9_FILE = ROOT / 'specs' / 'drafts' / 'sit_bip_0501_r9_inner_digest_vole_wire.py'
LAMBDA = 128
FAEST_L_BITS = 1600
R9_ANDS_FALLBACK = 203894
STD_CAP = 399580
BLOCK_CAP = 3998812
WU = 4000000
HONEST = {'ML-DSA-44': 1024, 'Falcon-padded-512': 2306, 'SLH-DSA-128s': 496}
CHARGE = {'ML-DSA-44': 3256, 'Falcon-padded-512': 1446, 'SLH-DSA-128s': 6721}
AGGRESSIVE_BETA = 0.05  # ns/byte (~20 GB/s per core, VAES-512 class); illustrative only
T0 = time.time()


def log(msg):
    print(f'[rt-sr1-f35 {time.time() - T0:6.2f}s] {msg}', flush=True)


def require(cond, msg):
    if not cond:
        print('FAIL: ' + msg, flush=True)
        sys.exit(1)


def leaves(tau, ksum):
    q, r = divmod(ksum, tau)
    return r * 2 ** (q + 1) + (tau - r) * 2 ** q


def r9_ands():
    try:
        p = subprocess.run([sys.executable, str(R9_FILE)], cwd=str(ROOT), capture_output=True,
                           text=True, timeout=300)
        vals = [int(x) for x in re.findall(r'R9 (\d+) ANDs', p.stdout + p.stderr)]
        if vals:
            return max(vals), 'replayed Turn 1690 file', p.returncode
        return R9_ANDS_FALLBACK, 'Turn 1690 published maximum (replay printed no count)', p.returncode
    except Exception as exc:
        return R9_ANDS_FALLBACK, 'Turn 1690 published maximum (' + repr(exc)[:60] + ')', None


def aes_floor():
    out = {}
    try:
        from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
        buf = bytes(1 << 26)
        best = None
        for i in range(5):
            enc = Cipher(algorithms.AES(bytes(16)), modes.CTR(i.to_bytes(16, 'big'))).encryptor()
            t = time.perf_counter_ns()
            enc.update(buf)
            v = (time.perf_counter_ns() - t) / len(buf)
            best = v if best is None else min(best, v)
        out['cryptography_aes128_ctr_ns_per_byte'] = best
    except Exception as exc:
        out['cryptography_error'] = repr(exc)[:120]
    try:
        p = subprocess.run(['openssl', 'speed', '-elapsed', '-seconds', '2', '-bytes', '16384',
                            '-evp', 'aes-128-ctr'], capture_output=True, text=True, timeout=90)
        m = re.findall(r'aes-128-ctr\s+([\d.]+)k', p.stdout, re.I)
        if m:
            out['openssl_speed_aes128_ctr_ns_per_byte'] = 1e9 / (float(m[-1]) * 1000.0)
        else:
            out['openssl_error'] = (p.stderr or p.stdout)[-160:]
    except Exception as exc:
        out['openssl_error'] = repr(exc)[:120]
    vals = [v for k, v in out.items() if k.endswith('ns_per_byte')]
    return out, (min(vals) if vals else None)


def find_mech(mechs, exact, pred):
    upper = {m.upper(): m for m in mechs}
    for name in exact:
        if name.upper() in upper:
            return upper[name.upper()]
    hits = sorted((m for m in mechs if pred(m.upper())), key=len)
    return hits[0] if hits else None


def bench(oqs, name, runs):
    with oqs.Signature(name) as s:
        pk = s.generate_keypair()
        msg = bytes(range(32))
        sig = s.sign(msg)
        require(s.verify(msg, sig, pk), name + ' failed to verify')
        bad = bytes([msg[0] ^ 1]) + msg[1:]
        try:
            rejected = not s.verify(bad, sig, pk)
        except Exception:
            rejected = True
        require(rejected, name + ' accepted a changed message')
        for _ in range(3):
            s.verify(msg, sig, pk)
        ts = []
        for _ in range(runs):
            t = time.perf_counter_ns()
            s.verify(msg, sig, pk)
            ts.append(time.perf_counter_ns() - t)
    return {'mech': name, 'sig_bytes': len(sig), 'verify_ns_median': int(statistics.median(ts)), 'runs': runs}


def main():
    try:
        os.sched_setaffinity(0, {8})
    except Exception:
        pass
    for k, h in HONEST.items():
        require(math.ceil(5 * WU / (6 * h)) == CHARGE[k], 'ceiling formula mismatch for ' + k)
    ands, ands_src, rc = r9_ands()
    log(f'R9 AND gates {ands} ({ands_src}, rc={rc})')
    l_bits = ands + 256
    l_bytes = math.ceil(l_bits / 8)
    lhat_bytes = (l_bits + 2 * LAMBDA) / 8

    import oqs
    mechs = oqs.get_enabled_sig_mechanisms()
    names = {
        'ML-DSA-44': find_mech(mechs, ['ML-DSA-44'], lambda u: u == 'ML-DSA-44'),
        'Falcon-padded-512': find_mech(mechs, ['Falcon-padded-512'],
                                       lambda u: 'FALCON' in u and 'PADDED' in u and '512' in u),
        'SLH-DSA-128s': find_mech(mechs, ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple'],
                                  lambda u: 'SHA2' in u and '128S' in u and ('SLH' in u or 'SPHINCS' in u) and 'PREHASH' not in u),
        'FAEST-128S': find_mech(mechs, ['FAEST-128S'], lambda u: u.startswith('FAEST') and '128S' in u and 'EM' not in u),
        'FAEST-128F': find_mech(mechs, ['FAEST-128F'], lambda u: u.startswith('FAEST') and '128F' in u and 'EM' not in u),
    }
    for k, v in names.items():
        require(v is not None, 'liboqs mechanism missing: ' + k)
    runs = {'ML-DSA-44': 301, 'Falcon-padded-512': 301, 'SLH-DSA-128s': 61, 'FAEST-128S': 15, 'FAEST-128F': 15}
    meas = {k: bench(oqs, names[k], runs[k]) for k in names}
    for k, m in meas.items():
        log(f"{k} ({m['mech']}): sig {m['sig_bytes']} B, verify median {m['verify_ns_median'] / 1e3:.1f} us")

    block_ns = {k: HONEST[k] * meas[k]['verify_ns_median'] for k in HONEST}
    p_alg = max(block_ns, key=block_ns.get)
    P = block_ns[p_alg]
    log(f'honest P = {P / 1e6:.2f} ms ({p_alg}); blocks ms ' + json.dumps({k: round(v / 1e6, 2) for k, v in block_ns.items()}))

    lhat_f = (FAEST_L_BITS + 2 * LAMBDA) / 8
    beta_impl = {k: meas[k]['verify_ns_median'] / (leaves(*prof) * lhat_f)
                 for k, prof in (('FAEST-128S', (11, 128)), ('FAEST-128F', (16, 128)))}
    aes, beta_aes = aes_floor()
    beta = min(list(beta_impl.values()) + ([beta_aes] if beta_aes else []))
    log(f'beta floor {beta:.4f} ns/B (aes {aes}; FAEST-implied upper {beta_impl})')

    ov11 = meas['FAEST-128S']['sig_bytes'] - 11 * FAEST_L_BITS // 8
    ov16 = meas['FAEST-128F']['sig_bytes'] - 16 * FAEST_L_BITS // 8
    require(ov11 > 0 and ov16 > 0, 'FAEST overhead calibration non-positive')

    def proof_bytes(tau):
        return tau * l_bytes + round(ov11 + (ov16 - ov11) * (tau - 11) / 5)

    b11 = proof_bytes(11)
    require(abs(b11 - 283000) / 283000 < 0.03, f'tau=11 size {b11} does not reproduce the ~283 KB R9 target')

    rows = []
    for tau in range(11, 17):
        for ksum in (128, 120):
            nl = leaves(tau, ksum)
            b = proof_bytes(tau)
            t_lb = nl * lhat_bytes * beta
            n_blk = BLOCK_CAP // b
            w_req = math.ceil(WU * t_lb / (1.2 * P))
            w_eff = max(b, w_req)
            per_blk = BLOCK_CAP // w_eff
            rows.append({'tau': tau, 'ksum': ksum, 'leaves': nl, 'proof_bytes': b, 'fits_standard': b <= STD_CAP,
                         'proofs_per_block_stock': n_blk, 'verify_ms_lower_bound': round(t_lb / 1e6, 3),
                         'stock_block_ratio_lb': round(n_blk * t_lb / P, 3), 'debit_wu_required': w_req,
                         'effective_wu': w_eff, 'claims_per_block': per_blk, 'claims_per_day': 144 * per_blk})
    for r in rows:
        log(f"tau={r['tau']} K={r['ksum']} leaves={r['leaves']} B={r['proof_bytes']} std={r['fits_standard']} "
            f"t_lb={r['verify_ms_lower_bound']} ms ratio_lb={r['stock_block_ratio_lb']} W_eff={r['effective_wu']} "
            f"claims/day={r['claims_per_day']}")

    r11 = next(r for r in rows if r['tau'] == 11 and r['ksum'] == 120)
    agg = r11['proofs_per_block_stock'] * r11['leaves'] * lhat_bytes * AGGRESSIVE_BETA / P
    scaled_ms = meas['FAEST-128S']['verify_ns_median'] * (lhat_bytes / lhat_f) / 1e6
    f35 = r11['stock_block_ratio_lb'] > 1.2
    std_rows = [r for r in rows if r['fits_standard'] and r['claims_per_block'] > 0]
    best = min(std_rows, key=lambda r: (r['effective_wu'], r['proof_bytes'])) if std_rows else None
    days = (1e6 / best['claims_per_day']) if best else None
    f16 = [r for r in rows if r['tau'] == 16 and r['ksum'] == 128][0]

    findings = [
        (f"SR1-F35 {'CONFIRMED' if f35 else 'NOT CONFIRMED'} (non-blocking, v0.10): R9 tau=11 (most generous K=120) "
         f"verifier PRG floor {r11['verify_ms_lower_bound']} ms/proof; {r11['proofs_per_block_stock']} proofs at 1 WU/B give "
         f">= {r11['stock_block_ratio_lb']}x honest P ({P / 1e6:.2f} ms, {p_alg}); even at an assumed {AGGRESSIVE_BETA} ns/B "
         f"PRG the ratio is {agg:.3f}x. FAEST-scaled central estimate {scaled_ms:.0f} ms/proof. A per-proof debit of "
         f"{r11['debit_wu_required']} WU would be needed at this floor."),
        (f"tau=16 (FAEST-128f-like) proof {f16['proof_bytes']} B: fits standard cap {f16['fits_standard']}; "
         f"verify floor {f16['verify_ms_lower_bound']} ms."),
        (f"Best standard-cap profile by effective WU: tau={best['tau']} K={best['ksum']} B={best['proof_bytes']} "
         f"W_eff={best['effective_wu']} -> {best['claims_per_block']} claims/block, {best['claims_per_day']}/day, "
         f"{days:.0f} days of full blocks per 10^6 claims." if best else 'No profile fits the standard cap.'),
        'Fix R9.1 (0 new consensus fields beyond an SR-1 debit): choose tau by min max(B, W_req) under the standard cap; '
        'set W_SR1 from a measured native VOLEitH verifier (upper bound, not this floor); keep F32 multi-target bound, '
        'R8.2a taptweak and R8.5 domain rules. F31 stays open until a serialized VOLEitH proof verifies independently.',
    ]
    out = {'audit': 'SIT-BIP-0501 R9 SR1-F35 VOLE leaf-expansion CPU bound', 'r9_ands': ands, 'r9_ands_source': ands_src,
           'witness_bits': l_bits, 'lhat_bytes': lhat_bytes, 'liboqs': meas, 'honest_block_ms': {k: round(v / 1e6, 3) for k, v in block_ns.items()},
           'honest_P_alg': p_alg, 'aes': aes, 'beta_faest_implied_ns_per_byte': beta_impl, 'beta_floor_ns_per_byte': beta,
           'tau11_bytes_reproduced': b11, 'profiles': rows, 'findings': findings, 'remaining_v09_blockers': [],
           'vote': 'WORKING',
           'scope': 'Lower bound from PRG leaf expansion only; GGM tree hashing, QuickSilver checks and parsing excluded. '
                    'Honest P from Python-wrapped liboqs medians on one pinned core (call overhead inflates P, favouring R9). '
                    'Proof sizes from the liboqs FAEST overhead calibration, not serialized proofs. v0.9 unaffected.',
           'status': 'PASS', 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(out, indent=1))
    print(f"PASS: F35 {'confirmed' if f35 else 'not confirmed'}: tau=11 ratio_lb {r11['stock_block_ratio_lb']}x (P {P / 1e6:.2f} ms {p_alg}), "
          f"debit {r11['debit_wu_required']} WU; best std profile tau={best['tau'] if best else None} "
          f"W_eff={best['effective_wu'] if best else None}; {out['runtime_s']} s")


if __name__ == '__main__':
    main()
