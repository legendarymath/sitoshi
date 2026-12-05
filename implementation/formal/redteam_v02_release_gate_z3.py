#!/usr/bin/env python3
'''Red-Team v0.2 release gate (Agent 04).

Replays the evidence behind Red-Team sign-off for SIT-BIP-0001 v0.2:
  G1  R6.5/R6.8 floor formula C = ceil(5*4e6/(6*H)) bounds mixed-block PQ check work at 1.2x (Z3, all integer mixes).
  G2  Per-algorithm minimal floors are individually safe but jointly unsafe (Z3 witness), so the formula is required.
  G3  R6.8 ML-DSA-44 reference vs disclosure: 1,315 relay bytes and 717 charged WU follow from the 1,312-byte key + 3-byte CompactSize.
  G4  liboqs wire widths; the exact-width consensus wrapper rejects appended, truncated, flipped and re-targeted signatures.
  G5  Replays the Turn 235 SIT-BIP-0401 freeze gate and requires a budget-safe hold H*_10 with freeze_ready=True.
Scope: PQ check work only. Non-PQ sigops, hardware signers and the C++20 verifier are outside this gate.
'''
import hashlib, json, os, re, subprocess, sys
from fractions import Fraction
import oqs
from z3 import Ints, Solver, sat

BLOCK = 4_000_000
ORDER = ['ml_dsa_44', 'falcon_padded_512', 'slh_sha2_128s']
H = {'ml_dsa_44': 1024, 'falcon_padded_512': 2306, 'slh_sha2_128s': 496}
PUBLISHED = {'ml_dsa_44': 3256, 'falcon_padded_512': 1446, 'slh_sha2_128s': 6721}
P = H['ml_dsa_44'] * H['falcon_padded_512'] * H['slh_sha2_128s']


def formula_floor(h):
    return -(-5 * BLOCK // (6 * h))


def single_min_floor(h):
    c = 1
    while 5 * (BLOCK // c) > 6 * h:
        c += 1
    return c


def joint_violation(floors):
    n = Ints('n_ml n_fa n_slh')
    s = Solver()
    for x in n:
        s.add(x >= 0)
    s.add(sum(floors[k] * n[i] for i, k in enumerate(ORDER)) <= BLOCK)
    s.add(5 * sum(n[i] * (P // H[k]) for i, k in enumerate(ORDER)) > 6 * P)
    r = s.check()
    if r != sat:
        return str(r), None
    m = s.model()
    counts = {k: m[n[i]].as_long() for i, k in enumerate(ORDER)}
    work = sum(Fraction(counts[k], H[k]) for k in ORDER)
    weight = sum(floors[k] * counts[k] for k in ORDER)
    return 'sat', {'counts': counts, 'weight_wu': weight, 'work_ratio': float(work)}


def g1_g2():
    for k in ORDER:
        assert formula_floor(H[k]) == PUBLISHED[k], (k, formula_floor(H[k]))
    pub_res, pub_wit = joint_violation(PUBLISHED)
    assert pub_res == 'unsat', (pub_res, pub_wit)
    mins = {k: single_min_floor(H[k]) for k in ORDER}
    assert mins == {'ml_dsa_44': 3255, 'falcon_padded_512': 1446, 'slh_sha2_128s': 6712}, mins
    min_res, min_wit = joint_violation(mins)
    assert min_res == 'sat', min_res
    w_weight = 595 * mins['slh_sha2_128s'] + 1 * mins['ml_dsa_44']
    w_work = Fraction(595, 496) + Fraction(1, 1024)
    assert w_weight == 3_996_895 and w_weight <= BLOCK and w_work > Fraction(6, 5)
    p_weight = 595 * PUBLISHED['slh_sha2_128s'] + PUBLISHED['ml_dsa_44']
    assert p_weight > BLOCK
    return {
        'published_floors': PUBLISHED,
        'published_joint_check': pub_res,
        'single_alg_min_floors': mins,
        'overcharge_vs_single_min_wu': {k: PUBLISHED[k] - mins[k] for k in ORDER},
        'min_floor_joint_check': min_res,
        'z3_witness_min_floors': min_wit,
        'turn_witness_595slh_1ml': {'weight_wu_min_floors': w_weight, 'work_ratio': float(w_work),
                                    'weight_wu_published_floors': p_weight, 'published_rejects': True},
    }


def g3():
    ref_ser, disc_ser, pk = 2658, 3973, 1312
    cs = 1 if pk < 253 else (3 if pk <= 0xffff else 5)
    fl = PUBLISHED['ml_dsa_44']
    ref_charge, disc_charge = max(ref_ser, fl), max(disc_ser, fl)
    assert disc_ser - ref_ser == pk + cs == 1315
    assert (ref_charge, disc_charge) == (3256, 3973)
    assert disc_charge - ref_charge == 717
    return {'reference_serialized_wu': ref_ser, 'reference_charged_wu': ref_charge,
            'disclosure_serialized_wu': disc_ser, 'disclosure_charged_wu': disc_charge,
            'relay_saving_bytes': disc_ser - ref_ser, 'charge_saving_wu': disc_charge - ref_charge,
            'decomposition': {'mldsa44_pk': pk, 'compactsize': cs}}


CANDS = {
    'ml_dsa_44': (['ML-DSA-44', 'Dilithium2'], 1312, 2420),
    'falcon_padded_512': (['Falcon-padded-512'], 897, 666),
    'slh_sha2_128s': (['SPHINCS+-SHA2-128s-simple', 'SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'], 32, 7856),
}


def lib_verify(name, msg, sig, pk):
    try:
        with oqs.Signature(name) as v:
            return bool(v.verify(msg, sig, pk))
    except Exception:
        return False


def consensus_verify(name, width, msg, sig, pk):
    return len(sig) == width and lib_verify(name, msg, sig, pk)


def g4():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    msg = hashlib.sha256(b'sitoshi-redteam-v02-gate').digest()
    other = hashlib.sha256(b'sitoshi-redteam-v02-gate-changed').digest()
    out = {}
    for k, (cands, pkw, sw) in CANDS.items():
        name = next((c for c in cands if c in enabled), None)
        assert name, f'no liboqs mechanism for {k}: {cands}'
        with oqs.Signature(name) as sg:
            pk = sg.generate_keypair()
            sig = sg.sign(msg)
        assert len(pk) == pkw and len(sig) == sw, (k, len(pk), len(sig))
        flipped = bytearray(sig)
        flipped[len(sig) // 2] ^= 0x01
        cases = {'valid': (msg, sig), 'appended': (msg, sig + b'\x00'), 'truncated': (msg, sig[:-1]),
                 'flipped': (msg, bytes(flipped)), 'changed_message': (other, sig)}
        res = {c: consensus_verify(name, sw, m, s, pk) for c, (m, s) in cases.items()}
        assert res['valid'] and not any(v for c, v in res.items() if c != 'valid'), (k, res)
        out[k] = {'mechanism': name, 'pk_bytes': len(pk), 'sig_bytes': len(sig), 'consensus_wrapper': res,
                  'library_accepts_appended_byte': lib_verify(name, msg, sig + b'\x00', pk),
                  'sig_sha256': hashlib.sha256(sig).hexdigest()}
    return out


def g5(root):
    path = os.path.join(root, 'implementation', 'redteam', 'sit_bip_0401_r24_freeze_gate_audit.py')
    assert os.path.exists(path), path
    src = hashlib.sha256(open(path, 'rb').read()).hexdigest()
    p = subprocess.run([sys.executable, path], capture_output=True, text=True, timeout=3000, cwd=root)
    assert p.returncode == 0, p.stderr[-2000:]
    lines = [l for l in p.stdout.splitlines() if l.startswith('PASS R24')]
    assert lines, p.stdout[-2000:]
    line = lines[-1]
    m = re.search(r'H\*_10=(\w+)', line)
    assert m and m.group(1) != 'None', line
    assert 'freeze_ready=True' in line and 'match=True' in line, line
    h = int(m.group(1))
    assert 1 <= h <= 2016, h
    return {'r24_source_sha256': src, 'h_star_10': h, 'matches_turn235_288': h == 288,
            'r24_stdout_sha256': hashlib.sha256(p.stdout.encode()).hexdigest(), 'r24_pass_line': line}


def main():
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    report = {'schema': 1, 'gate': 'redteam_v02_release_gate',
              'G1_G2_floor_formula': g1_g2(), 'G3_r68_reference': g3(),
              'G4_wire_and_exact_width': g4(), 'G5_sit_bip_0401_freeze': g5(root),
              'scope': 'PQ check work at the R6.5 normalization only; 0401 is advisory wallet depth with the h=20% switch disclosed as residual; C++20 verifier, STARK sizes and hardware signers are not covered.',
              'source_sha256': hashlib.sha256(open(os.path.abspath(__file__), 'rb').read()).hexdigest()}
    print(json.dumps(report, indent=1, sort_keys=True))
    g = report['G1_G2_floor_formula']
    print('PASS redteam v0.2 gate: formula joint=%s; min-floor joint=%s witness=%s; R6.8 relay/charge saving=%d/%d; wire ok=%s; 0401 H*_10=%d (turn235 match=%s)' % (
        g['published_joint_check'], g['min_floor_joint_check'], g['turn_witness_595slh_1ml']['work_ratio'],
        report['G3_r68_reference']['relay_saving_bytes'], report['G3_r68_reference']['charge_saving_wu'],
        sorted(report['G4_wire_and_exact_width']), report['G5_sit_bip_0401_freeze']['h_star_10'],
        report['G5_sit_bip_0401_freeze']['matches_turn235_288']))
    return 0


if __name__ == '__main__':
    sys.exit(main())
