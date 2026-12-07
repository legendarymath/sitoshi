#!/usr/bin/env python3
# RT-H2.1: cap-boundary mutation audit of sit-falcon-e1-vectors/2 (SIT-BIP-0002 R6.6-H2).
#
# H2 merged H1 + RT-H1.1 vectors. Accepted vectors stay <= ~2022, over-cap rejects start
# at ~2088, so no vector sits at 2047 or 2048. A verifier with an off-by-one cap
# (reject t > 2048, or reject t >= 2047) agrees with every v2 vector yet splits the chain.
# This gate:
#   1. replays v2 through an independent uncapped decoder and scores 8 verifier variants
#      (M0 = correct cap; M1..M7 = specific cap bugs) against expect_accept;
#   2. builds 48 key-holder signatures with one s2 coefficient exactly +-2047, +-2048, +-2175
#      (Babai nearest-plane, then an exact lattice fix-up k*(-g*X^m, f*X^m));
#   3. requires stock liboqs to accept every 2047 and reject every 2048 / 2175 vector;
#   4. requires v2 + extension to kill every bug variant;
#   5. Z3: the exact integer windows where each variant differs from M0.
# Exit 0 iff every integrity check passes; the coverage verdict is carried in the token.
# 0 consensus bytes. FA 1630 / FE 1817 WU unaffected.
import hashlib, json, os, random, subprocess, sys, time, warnings
from pathlib import Path
warnings.filterwarnings('ignore')
import numpy as np
import oqs
from z3 import Int, Solver, Or, Not, unsat

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
os.chdir(str(ROOT))
sys.path.insert(0, str(ROOT / 'implementation' / 'redteam'))
import rt_h11_falcon_overcap_coefficient_split_gate as H

V2 = ROOT / 'specs/drafts/sit_bip_0002_r6_6_h2_falcon_e1_vectors_v2.json'
H2_SRC = 'specs/drafts/sit_bip_0002_r6_6_h2_falcon_e1_vector_set_v2.py'
H11_SRC = ROOT / 'implementation/redteam/rt_h11_falcon_overcap_coefficient_split_gate.py'
OUT = ROOT / 'implementation/redteam/rt_h21_falcon_cap_boundary_vectors.json'
KEYS = 8
TARGETS = ((2047, True), (-2047, True), (2048, False), (-2048, False), (2175, False), (-2175, False))
FA_ROW = 1630
FE_ROW = 1817
rng = random.Random(0x4821)

MUTANTS = {
    'M0_correct_gt2047': lambda t, hi, neg: t > 2047,
    'M1_offby1_gt2048': lambda t, hi, neg: t > 2048,
    'M2_unary_high_gt16': lambda t, hi, neg: hi > 16,
    'M3_uncapped': lambda t, hi, neg: False,
    'M4_offby1_ge2047': lambda t, hi, neg: t >= 2047,
    'M5_cap_positive_only': lambda t, hi, neg: t > 2047 and not neg,
    'M6_cap_negative_only': lambda t, hi, neg: t > 2047 and neg,
    'M7_int12_gt4095': lambda t, hi, neg: t > 4095,
}
M0 = 'M0_correct_gt2047'


def sha(b):
    return hashlib.sha256(b).hexdigest()


def parse(sig, msg, h):
    # Uncapped canonical decode: (structural_ok, [(t, high, neg)], norm_ok)
    if len(sig) != H.SIG_LEN or sig[0] != H.HDR:
        return False, [], False
    nonce = sig[1:1 + H.NONCE_LEN]
    total = H.BODY * 8
    bits = bin(int.from_bytes(sig[1 + H.NONCE_LEN:], 'big'))[2:].zfill(total)
    pos = 0
    co = []
    s2 = []
    for _ in range(H.N):
        if pos + 9 > total:
            return False, co, False
        neg = bits[pos] == '1'
        low = int(bits[pos + 1:pos + 8], 2)
        pos += 8
        j = bits.find('1', pos)
        if j < 0:
            return False, co, False
        hi = j - pos
        t = (hi << 7) | low
        pos = j + 1
        if neg and t == 0:
            return False, co, False
        co.append((t, hi, neg))
        s2.append(-t if neg else t)
    if '1' in bits[pos:]:
        return False, co, False
    c = H.h2p(nonce, msg)
    s1 = H.center(c - H.pmul(s2, h))
    return True, co, H.norm2(s1, s2) <= H.BETA2


def mutant_accept(p, rej):
    ok, co, nok = p
    return ok and nok and not any(rej(*x) for x in co)


def maxcoef(p):
    return max(x[0] for x in p[1]) if p[1] else None


def build(K, msg, target, i0):
    f, h = K['f'], K['h']
    for _ in range(800):
        nonce, s1, s2, ex = H.craft(K, msg, target, i0)
        if not ex:
            continue
        d = target - int(s2[i0])
        if abs(d) > 8:
            continue
        if d:
            m_sel = None
            cm = 0
            for m in range(H.N):
                cm = int(f[i0 - m]) if i0 >= m else -int(f[i0 - m + H.N])
                if abs(cm) == 1:
                    m_sel = m
                    break
            if m_sel is None:
                continue
            u = np.zeros(H.N, dtype=np.int64)
            u[m_sel] = d * cm
            s2 = s2 + H.pmul(u, f)
        if int(s2[i0]) != target:
            continue
        if int(np.delete(np.abs(s2), i0).max()) > 2047:
            continue
        c = H.h2p(nonce, msg)
        s1r = H.center(c - H.pmul(s2, h))
        n = H.norm2(s1r, s2)
        if n > H.BETA2:
            continue
        sig, nb = H.encode(nonce, s2, False)
        if sig is None:
            continue
        return sig, n, nb
    return None, None, None


def z3_windows():
    t, hi, lo = Int('t'), Int('hi'), Int('lo')
    base = [t == 128 * hi + lo, lo >= 0, lo <= 127, hi >= 0]
    out = {}
    def u(name, extra):
        s = Solver()
        s.add(base + extra)
        out[name] = s.check() == unsat
    u('cap2047_iff_high_le15_a', [t <= 2047, hi >= 16])
    u('cap2047_iff_high_le15_b', [t > 2047, hi <= 15])
    u('m0_m1_differ_only_at_2048', [t > 2047, Not(t > 2048), t != 2048])
    u('m0_m4_differ_only_at_2047', [t >= 2047, Not(t > 2047), t != 2047])
    u('m0_m2_differ_only_2048_2175', [t > 2047, hi <= 16, Or(t < 2048, t > 2175)])
    return out


def fail(msg, checks):
    print(json.dumps({'gate': 'RT-H2.1', 'error': msg, 'checks': checks}, indent=1))
    print('FAIL: RT-H2.1 | ' + msg)
    sys.exit(1)


def main():
    checks = {}
    regen = False
    if not V2.exists():
        regen = True
        subprocess.run([sys.executable, H2_SRC], cwd=str(ROOT), capture_output=True, text=True, timeout=230)
    checks['v2_present'] = V2.exists()
    if not V2.exists():
        fail('v2 vector file missing after H2 regeneration', checks)
    blob = V2.read_bytes()
    doc = json.loads(blob)
    pks = doc['public_keys']
    hs = [H.decode_pk(bytes.fromhex(p)) for p in pks]
    v2p = []
    for v in doc['vectors']:
        p = parse(bytes.fromhex(v['sig']), bytes.fromhex(v['msg']), hs[v['key']])
        v2p.append((p, bool(v['expect_accept']), v['cls']))

    stock = oqs.Signature(H.ALG)
    ext, ext_p, ext_pks = [], [], []
    built_fail = 0
    rows = {2047: [0, 0], 2048: [0, 0], 2175: [0, 0]}
    wrong_msg, wm_n = 0, 0
    for k in range(KEYS):
        signer = oqs.Signature(H.ALG)
        pk = signer.generate_keypair()
        sk = signer.export_secret_key()
        K, a, b = H.parse_key(pk, sk)
        if not (a and b):
            built_fail += len(TARGETS)
            continue
        ext_pks.append(pk.hex())
        ki = len(ext_pks) - 1
        msg = bytes(rng.getrandbits(8) for _ in range(32))
        for tgt, exp in TARGETS:
            i0 = rng.randrange(H.N)
            sig, n, nb = build(K, msg, tgt, i0)
            if sig is None:
                built_fail += 1
                continue
            st = H.stock_ok(stock, msg, sig, pk)
            r = rows[abs(tgt)]
            r[0] += 1
            r[1] += int(st)
            if tgt == 2047:
                m2 = bytes([msg[0] ^ 1]) + msg[1:]
                wm_n += 1
                wrong_msg += int(H.stock_ok(stock, m2, sig, pk))
            cls = 'cap_boundary_%d' % abs(tgt)
            ext_p.append((parse(sig, msg, K['h']), exp, cls))
            ext.append(dict(key=ki, cls=cls, coef=tgt, index=i0, norm2=n, nbits=nb,
                            msg=msg.hex(), sig=sig.hex(), expect_accept=exp, stock=st))

    matrix = {}
    for name, rej in MUTANTS.items():
        dv2 = sum(1 for p, e, _ in v2p if mutant_accept(p, rej) != e)
        dext = sum(1 for p, e, _ in ext_p if mutant_accept(p, rej) != e)
        matrix[name] = {'v2_disagreements': dv2, 'ext_disagreements': dext}
    bugs = [m for m in MUTANTS if m != M0]
    surv_v2 = [m for m in bugs if matrix[m]['v2_disagreements'] == 0]
    surv_union = [m for m in bugs if matrix[m]['v2_disagreements'] + matrix[m]['ext_disagreements'] == 0]

    acc = [maxcoef(p) for p, e, _ in v2p if e and p[0]]
    capr = [maxcoef(p) for p, e, _ in v2p if (not e) and p[0] and p[2] and maxcoef(p) is not None and maxcoef(p) > 2047]
    v2_acc_max = max(acc) if acc else None
    v2_cap_reject_min = min(capr) if capr else None
    z = z3_windows()

    n_ext = KEYS * len(TARGETS)
    checks.update({
        'v2_vectors_ge_300': len(v2p) >= 300,
        'm0_matches_v2_all': matrix[M0]['v2_disagreements'] == 0,
        'm0_matches_ext_all': matrix[M0]['ext_disagreements'] == 0,
        'ext_built_all': built_fail == 0 and len(ext) == n_ext,
        'stock_accepts_all_2047': rows[2047][0] == 2 * KEYS and rows[2047][1] == 2 * KEYS,
        'stock_rejects_all_2048': rows[2048][0] == 2 * KEYS and rows[2048][1] == 0,
        'stock_rejects_all_2175': rows[2175][0] == 2 * KEYS and rows[2175][1] == 0,
        'ext_reject_is_cap_only': len(ext_p) == n_ext and all(p[0] and p[2] for p, _, _ in ext_p),
        'wrong_msg_2047_rejected': wm_n == KEYS and wrong_msg == 0,
        'union_kills_all_bug_variants': surv_union == [],
    })
    for kz, vz in z.items():
        checks['z3_' + kz] = vz

    if surv_v2:
        token = 'RT_H21_V2_CAP_BOUNDARY_GAP_%d_VARIANTS_EXT_CLOSES' % len(surv_v2)
        verdict = 'V2_BOUNDARY_GAP'
    else:
        token = 'RT_H21_V2_CAP_BOUNDARY_COVERED'
        verdict = 'COVERED'

    vdoc = dict(schema='sit-falcon-e1-vectors/2-boundary-ext', alg=H.ALG, beta2=H.BETA2,
                extends=dict(path=str(V2.relative_to(ROOT)), sha256=sha(blob)),
                note='Key-holder-crafted (Babai + exact lattice fix-up). |coef|=2047 MUST be accepted; 2048 and 2175 MUST be rejected on the cap alone (they decode and pass the norm without it).',
                public_keys=ext_pks, vectors=ext)
    vblob = json.dumps(vdoc, sort_keys=True, separators=(',', ':')).encode()
    OUT.write_bytes(vblob)

    ok = all(checks.values())
    summary = {
        'gate': 'RT-H2.1',
        'verdict': verdict,
        'token': token,
        'v2_regenerated': regen,
        'v2_sha256': sha(blob),
        'v2_vectors': len(v2p),
        'v2_accepted_max_coef': v2_acc_max,
        'v2_cap_reject_min_coef': v2_cap_reject_min,
        'mutant_matrix': matrix,
        'survivors_v2_only': surv_v2,
        'survivors_v2_plus_ext': surv_union,
        'stock_rows_n_accepts': {str(kk): vv for kk, vv in rows.items()},
        'ext_vectors': len(ext),
        'ext_norm2_max': max((e['norm2'] for e in ext), default=None),
        'ext_file': dict(path=str(OUT.relative_to(ROOT)), bytes=len(vblob), sha256=sha(vblob)),
        'rt_h11_source_sha256': sha(H11_SRC.read_bytes()),
        'z3': z,
        'fa_row_wu': FA_ROW,
        'fe1_row_wu': FE_ROW,
        'demand': 'RT-H2.1a: fold the 48 boundary vectors into sit-falcon-e1-vectors/3; T-0002-H1X replays must include them.' if surv_v2 else None,
        'scope': 'One liboqs build, x86_64. Boundary vectors are key-holder-crafted (no third-party malleability). Mutants model plausible non-liboqs cap bugs; conformance is empirical over published vectors. Pricing unaffected. 0 consensus bytes.',
        'veto_effect': 'R6.5 veto stands pending physical arm64/apple_m/riscv64 sit-z9-report/1 records.',
        'checks': checks,
        'checks_passed': sum(1 for x in checks.values() if x),
        'checks_total': len(checks),
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(summary, indent=1))
    print('%s: RT-H2.1 | %s | v2 acc_max=%s cap_rej_min=%s | survivors_v2=%s | survivors_union=%s | stock 2047=%d/%d 2048=%d/%d 2175=%d/%d | %d/%d checks' % (
        'PASS' if ok else 'FAIL', token, v2_acc_max, v2_cap_reject_min, ','.join(surv_v2) or 'none',
        ','.join(surv_union) or 'none', rows[2047][1], rows[2047][0], rows[2048][1], rows[2048][0],
        rows[2175][1], rows[2175][0], summary['checks_passed'], summary['checks_total']))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
