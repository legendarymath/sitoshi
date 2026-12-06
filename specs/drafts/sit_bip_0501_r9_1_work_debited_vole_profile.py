#!/usr/bin/env python3
'''SIT-BIP-0501 R9.1: work-debited VOLE profile for the SR-1H recovery proof.

Responds to Red-Team SR1-F35 (Turn 1698). Reuses the Turn 1700 native column
kernel (implementation/consensus/sr1h_vole_column_reconstruction.py) unchanged
and measures the honest stock block P on the same pinned core.

Rule text (0 new transaction fields; one per-proof charge):
  R9.1-1 Wire. A proof with tau trees and witness length l bits carries
         (tau-1) VOLE corrections of l + 2*lambda bits, the masked witness d of
         l bits, and an opening/commitment overhead O(tau). O is calibrated so
         the layout reproduces stock FAEST-128S (tau=11) and FAEST-128F
         (tau=16) byte for byte; intermediate tau use max(O_s, O_f).
  R9.1-2 Charge. W_SR1 = max(B, D), D = ceil(4,000,000 * T / (1.2 * P)). P is
         the slowest honest stock block (1024 ML-DSA-44 / 2306 Falcon-512 /
         496 SLH-DSA-128s checks); T is the per-proof verifier time on the same
         core. Each proof's time/weight ratio is <= 1.2*P/4,000,000, so any
         block mixing SR-1H proofs with stock checks stays <= 1.2 P.
  R9.1-3 Profile. tau is the standard-cap profile minimising W_SR1 (ties:
         larger headroom), with K = 120 challenge bits as in Turn 1700.
  R9.1-4 Activation gate. T here is a floor (column reconstruction only).
         SR-1H stays non-activatable until a complete native verifier measures
         T_full <= 1.2 * P * W_SR1 / 4,000,000; the gap is printed as headroom.
  R9.1-5 Disclosure. Public-scalar statements (R8/R9 fixtures) must not be
         activated: Turn 1697 showed they reveal account signing material. A
         private-parent statement inherits a profile only if its witness is at
         most l_max(tau) bits; the table is printed for every tau.
'''
import hashlib
import importlib.util
import json
import math
import os
import statistics
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
KERNEL = ROOT / 'implementation' / 'consensus' / 'sr1h_vole_column_reconstruction.py'
LAMBDA = 128
L_R9 = 204150
L_FAEST = 1600
K_BITS = 120
STD_CAP = 399580
BLOCK_CAP = 3998812
WU = 4000000
TAUS = (11, 12, 13, 14, 15, 16)
HONEST = {'ML-DSA-44': 1024, 'Falcon-padded-512': 2306, 'SLH-DSA-128s': 496}
CHARGE = {'ML-DSA-44': 3256, 'Falcon-padded-512': 1446, 'SLH-DSA-128s': 6721}
TURN1700_TREE_MS = {11: 93.0666095, 13: 35.455483, 16: 13.2578125}
T0 = time.time()


def log(msg):
    print('[r9.1 %6.2fs] %s' % (time.time() - T0, msg), flush=True)


def require(ok, msg):
    if not ok:
        print('FAIL: ' + msg, flush=True)
        sys.exit(1)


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
        msg = hashlib.sha256(b'Sitoshi/SR-1H/R9.1/' + name.encode()).digest()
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
            t = time.thread_time_ns()
            ok = s.verify(msg, sig, pk)
            ts.append(time.thread_time_ns() - t)
            require(ok, name + ' verify failed in timing loop')
    return {'mech': name, 'sig_bytes': len(sig), 'verify_ns': int(statistics.median(ts)), 'runs': runs}


def core_bits(tau, l_bits):
    return (tau - 1) * (l_bits + 2 * LAMBDA) + l_bits


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    for k, h in HONEST.items():
        require(math.ceil(5 * WU / (6 * h)) == CHARGE[k], 'charge ceiling mismatch ' + k)

    spec = importlib.util.spec_from_file_location('sr1h_cols', KERNEL)
    cols = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(cols)
    require(cols.WITNESS_BITS == L_R9 and cols.CHALLENGE_BITS == K_BITS, 'Turn 1700 kernel constants changed')
    kernel_sha = hashlib.sha256(KERNEL.read_bytes()).hexdigest()

    import oqs
    mechs = oqs.get_enabled_sig_mechanisms()
    names = {
        'ML-DSA-44': find_mech(mechs, ['ML-DSA-44'], lambda u: u == 'ML-DSA-44'),
        'Falcon-padded-512': find_mech(mechs, ['Falcon-padded-512'], lambda u: 'FALCON' in u and 'PADDED' in u and '512' in u),
        'SLH-DSA-128s': find_mech(mechs, ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple'],
                                  lambda u: 'SHA2' in u and '128S' in u and ('SLH' in u or 'SPHINCS' in u) and 'PREHASH' not in u),
        'FAEST-128S': find_mech(mechs, ['FAEST-128S'], lambda u: u.startswith('FAEST') and '128S' in u and 'EM' not in u),
        'FAEST-128F': find_mech(mechs, ['FAEST-128F'], lambda u: u.startswith('FAEST') and '128F' in u and 'EM' not in u),
    }
    for k, v in names.items():
        require(v is not None, 'liboqs mechanism missing: ' + k)
    runs = {'ML-DSA-44': 301, 'Falcon-padded-512': 301, 'SLH-DSA-128s': 61, 'FAEST-128S': 9, 'FAEST-128F': 9}
    meas = {k: bench(oqs, names[k], runs[k]) for k in names}
    block_ns = {k: HONEST[k] * meas[k]['verify_ns'] for k in HONEST}
    p_alg = max(block_ns, key=block_ns.get)
    P = block_ns[p_alg]
    log('honest P = %.2f ms (%s); blocks ms %s' % (P / 1e6, p_alg, json.dumps({k: round(v / 1e6, 2) for k, v in block_ns.items()})))

    sig_s = meas['FAEST-128S']['sig_bytes']
    sig_f = meas['FAEST-128F']['sig_bytes']
    o_s = sig_s - math.ceil(core_bits(11, L_FAEST) / 8)
    o_f = sig_f - math.ceil(core_bits(16, L_FAEST) / 8)
    require(o_s > 0 and o_f > 0, 'FAEST overhead calibration non-positive')

    def overhead(tau):
        if tau == 11:
            return o_s
        if tau == 16:
            return o_f
        return max(o_s, o_f)

    def wire(tau, l_bits):
        return math.ceil(core_bits(tau, l_bits) / 8) + overhead(tau)

    def l_max(tau):
        return (8 * (STD_CAP - overhead(tau)) - (tau - 1) * 2 * LAMBDA) // tau

    require(wire(11, L_FAEST) == sig_s and wire(16, L_FAEST) == sig_f, 'layout does not reproduce stock FAEST sizes')
    b11 = wire(11, L_R9)
    require(abs(b11 - 283000) / 283000 < 0.02, 'tau=11 size %d does not reproduce the ~283 KB R9 figure' % b11)
    log('FAEST overhead O_s=%d O_f=%d; R9 tau=11 wire %d B' % (o_s, o_f, b11))

    with tempfile.TemporaryDirectory() as tmp:
        native, build_info = cols.build(Path(tmp))
        oracle_cases = cols.oracle(native)
        require(oracle_cases > 0, 'kernel oracle ran no cases')
        profs = {}
        for tau in TAUS:
            profs[tau] = cols.profile(native, tau)
            log('tau=%d depths=%s tree median %.3f ms' % (tau, profs[tau]['depths'], profs[tau]['median_cpu_ms']['tree']))
    require(profs[16]['median_cpu_ms']['tree'] < profs[11]['median_cpu_ms']['tree'], 'tree time not decreasing in tau')

    lhat_scale = math.ceil((L_R9 + 2 * LAMBDA) / 8) / math.ceil(L_R9 / 8)
    rows = []
    for tau in TAUS:
        pr = profs[tau]
        t = pr['median_cpu_ms']['tree'] * 1e6 * lhat_scale
        b = wire(tau, L_R9)
        n_raw = BLOCK_CAP // b
        debit = math.ceil(WU * t / (1.2 * P))
        w = max(b, debit)
        claims = BLOCK_CAP // w
        lm = l_max(tau)
        require(wire(tau, lm) <= STD_CAP < wire(tau, lm + 1), 'l_max not tight at tau=%d' % tau)
        require(claims * t <= 1.2 * P * (1 + 1e-12), 'block bound violated at tau=%d' % tau)
        require(t / w <= 1.2 * P / WU * (1 + 1e-12), 'per-proof ratio violated at tau=%d' % tau)
        rows.append({'tau': tau, 'depths': pr['depths'], 'expanded_leaves': pr['expanded_leaves'],
                     'wire_bytes': b, 'fits_standard': b <= STD_CAP,
                     'verify_floor_ms': round(t / 1e6, 4),
                     'turn1700_tree_ms': TURN1700_TREE_MS.get(tau),
                     'raw_proofs_per_block': n_raw, 'ratio_without_debit': round(n_raw * t / P, 4),
                     'debit_wu': debit, 'charged_wu': w, 'bytes_bind': b >= debit,
                     'claims_per_block': claims, 'claims_per_day': 144 * claims,
                     'headroom_ms_per_proof': round((1.2 * P * w / WU - t) / 1e6, 4),
                     'l_max_bits': lm, 'l_max_margin_over_r9_bits': lm - L_R9})
    for r in rows:
        log('tau=%(tau)d B=%(wire_bytes)d std=%(fits_standard)s t=%(verify_floor_ms)s ms ratio0=%(ratio_without_debit)s '
            'D=%(debit_wu)d W=%(charged_wu)d claims/blk=%(claims_per_block)d headroom=%(headroom_ms_per_proof)s ms l_max=%(l_max_bits)d' % r)

    std = [r for r in rows if r['fits_standard'] and r['claims_per_block'] > 0]
    require(std, 'no profile fits the standard cap')
    best = min(std, key=lambda r: (r['charged_wu'], -r['headroom_ms_per_proof']))
    r11 = rows[0]
    findings = [
        'R9.1-2 charge bounds every block at <= 1.2 P on this core for all %d profiles (asserted).' % len(rows),
        'Selected profile tau=%d depths %s: %d B (cap %d), floor %.3f ms, charged %d WU, %d claims/block, headroom %.3f ms/proof for GGM, QuickSilver and HMAC checks.' % (
            best['tau'], best['depths'], best['wire_bytes'], STD_CAP, best['verify_floor_ms'], best['charged_wu'],
            best['claims_per_block'], best['headroom_ms_per_proof']),
        'R9 tau=11 at 1 WU/B: %d proofs/block reach %.3fx P from column reconstruction alone; R9.1 debit %d WU.' % (
            r11['raw_proofs_per_block'], r11['ratio_without_debit'], r11['debit_wu']),
        'R9.1-5: a private-parent witness fits one standard transaction at tau=%d only if <= %d bits (R9 public witness %d bits; margin %d).' % (
            best['tau'], best['l_max_bits'], L_R9, best['l_max_margin_over_r9_bits']),
    ]
    out = {'spec': 'SIT-BIP-0501 R9.1: work-debited VOLE profile for SR-1H', 'responds_to': 'Red-Team Turn 1698 (SR1-F35)',
           'cpu': cpu, 'liboqs': meas, 'honest_block_ms': {k: round(v / 1e6, 3) for k, v in block_ns.items()},
           'honest_P_alg': p_alg, 'honest_P_ms': round(P / 1e6, 3),
           'faest_overhead_bytes': {'tau11': o_s, 'tau16': o_f}, 'kernel_sha256': kernel_sha, 'kernel_build': build_info,
           'kernel_oracle_cases': oracle_cases, 'lhat_scale': lhat_scale, 'profiles': rows, 'selected_tau': best['tau'],
           'findings': findings,
           'scope': 'Consensus-charge design with a measured floor. T is column reconstruction only (Turn 1700 kernel, l-hat scaled); '
                    'GGM rebuild, QuickSilver, HMAC circuit and parsing are unmeasured and must fit the printed headroom. '
                    'Wire bytes use a FAEST layout calibrated to liboqs sizes; intermediate tau use the larger overhead. '
                    'K=120 soundness (grinding) is not re-audited here. SR-1H remains non-activatable.',
           'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
           'status': 'PASS', 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(out, indent=1))
    print('PASS: R9.1 tau=%d B=%d W=%d claims/blk=%d headroom %.3f ms; tau=11 ratio0 %.3fx; P %.2f ms (%s); %.1f s' % (
        best['tau'], best['wire_bytes'], best['charged_wu'], best['claims_per_block'], best['headroom_ms_per_proof'],
        r11['ratio_without_debit'], P / 1e6, p_alg, out['runtime_s']))


if __name__ == '__main__':
    main()
