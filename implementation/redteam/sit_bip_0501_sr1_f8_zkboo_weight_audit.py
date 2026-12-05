'''Red-Team SR1-F8: block-weight and round-margin audit of the 3-party HMAC seed proof.

Run from the repository root:
    python3 implementation/redteam/sit_bip_0501_sr1_f8_zkboo_weight_audit.py

Target: implementation/consensus/sr1_constant_gate_proof.py (Turn 1213), the
complete three-party (ZKBoo-style) proof of a 64-byte BIP-32 seed behind a
public master chain code. This audit imports that module unchanged, rebuilds
both circuit lowerings, generates and verifies one real proof per lowering,
and checks:
  1. Serialized size equals the verifier's own length rule, and the folded
     lowering reproduces Turn 1213's 125,241-byte saving.
  2. The smallest 1-input, 1-output transaction carrying either proof exceeds
     the 4,000,000 WU consensus block limit and the 400,000 WU standard limit.
  3. 383 rounds is the exact minimum for 2^-224 classical soundness error, so
     generic Grover search leaves zero rounds of headroom at 112-bit quantum.
Z3 then shows that no round count >= 383 lets a proof of this circuit family
fit one block. Scope: this proof family and these two lowerings only.
'''
import ctypes as ct
import importlib.util
import json
import math
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from z3 import Int, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
TARGET = ROOT / 'implementation' / 'consensus' / 'sr1_constant_gate_proof.py'
BLOCK_WU = 4_000_000
STANDARD_WU = 400_000
TURN_1213_SAVING = 125_241
HEADER_BYTES = 44          # b'S1CG' + struct '<BBHI' + 32-byte circuit id
ROUND_FIXED = 225          # e, hidden commitment, two seeds, two 64-byte shares
STRIPPED_BYTES = 4 + 1 + 41 + 1 + 43 + 4   # version, vin n, input, vout n, P2TR output, locktime
WITNESS_OVERHEAD = 2 + 1 + 5               # marker/flag, item count, 5-byte compact size


def check(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def log(msg):
    print('[f8 %7.2fs] %s' % (time.perf_counter() - T0, msg), file=sys.stderr, flush=True)


def compact_size_len(n):
    return 1 if n < 253 else 3 if n <= 0xFFFF else 5 if n <= 0xFFFFFFFF else 9


def spend_weight(proof_len):
    # Smallest segwit spend: one input, one P2TR output, a single witness item holding the proof.
    return 4 * STRIPPED_BYTES + 2 + 1 + compact_size_len(proof_len) + proof_len


def analytic_literal_ands():
    add = 63                                  # ripple-carry adder: one AND per carry, bits 0..62
    adds = 64 * 3 + 80 * 7 + 8                # message schedule, round adds, feed-forward
    per_compress = adds * add + 80 * (64 + 64)  # plus Ch and Maj
    return 2 * per_compress                   # inner and outer HMAC compressions


def min_rounds(bits=224):
    r = 1
    while 3 ** r < 2 ** (bits + r):           # need (3/2)^r >= 2^bits
        r += 1
    return r


def load_target():
    spec = importlib.util.spec_from_file_location('sr1_constant_gate_proof', TARGET)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


def build_lib(mod, tmp):
    src, so = Path(tmp) / 'views.cpp', Path(tmp) / 'views.so'
    src.write_text(mod.NATIVE)
    subprocess.run(['g++', '-O3', '-std=c++17', '-fPIC', '-shared', '-Wno-deprecated-declarations',
                    str(src), '-o', str(so), '-lcrypto'], check=True)
    lib = ct.CDLL(str(so))
    lib.pad_state.argtypes = [ct.c_ubyte, ct.POINTER(ct.c_uint64)]
    lib.pad_state.restype = None
    ptr = ct.POINTER(ct.c_uint32)
    lib.run.argtypes = [ptr, ct.c_size_t, ptr, ct.c_size_t, ct.c_uint, ct.c_char_p,
                        ct.c_char_p, ct.c_char_p, ct.c_void_p, ct.c_void_p]
    lib.run.restype = None
    return lib


def max_ands_fitting(rounds, limit):
    proof_max = limit - (4 * STRIPPED_BYTES + WITNESS_OVERHEAD)
    stride = (proof_max - HEADER_BYTES) // rounds - ROUND_FIXED
    return 8 * stride, stride


def z3_no_fit(rounds_min, ands_floor, limit):
    # For r >= rounds_min and s = ceil(A/8) > 0, r*(225+s) >= rounds_min*(225+s).
    # This linear lower bound is sound: if it cannot fit, no r >= rounds_min can.
    A, s, L = Int('A'), Int('s'), Int('L')
    solver = Solver()
    solver.set('timeout', 30000)
    solver.add(A >= ands_floor, 8 * s >= A, 8 * s < A + 8,
               L >= HEADER_BYTES + rounds_min * (ROUND_FIXED + s),
               4 * STRIPPED_BYTES + WITNESS_OVERHEAD + L <= limit)
    return solver.check()


def z3_control(rounds_min, ands_cap, limit):
    A, s, L = Int('A'), Int('s'), Int('L')
    solver = Solver()
    solver.set('timeout', 30000)
    solver.add(A >= 1, A <= ands_cap, 8 * s >= A, 8 * s < A + 8,
               L == HEADER_BYTES + rounds_min * (ROUND_FIXED + s),
               4 * STRIPPED_BYTES + WITNESS_OVERHEAD + L <= limit)
    return solver.check()


def main():
    mod = load_target()
    rounds = mod.ROUNDS
    check(rounds == 383, 'target round count changed')
    check(255 % 3 == 0, 'trit sampler would be biased')
    r_min = min_rounds()
    check(r_min == rounds, '383 is not the exact 2^-224 minimum (got %d)' % r_min)
    margin = {str(r): {'classical_bits': round(r * math.log2(1.5), 3),
                       'grover_bits': round(r * math.log2(1.5) / 2, 3)} for r in (rounds - 1, rounds)}
    check(margin[str(rounds - 1)]['grover_bits'] < 112 <= margin[str(rounds)]['grover_bits'], 'Grover margin')
    log('round margin: r_min=%d, %s' % (r_min, margin))

    profiles = {}
    with tempfile.TemporaryDirectory() as tmp:
        lib = build_lib(mod, tmp)
        constants = mod.round_constants()
        circuits = {name: mod.Circuit(lib, folded, constants)
                    for name, folded in (('literal', False), ('folded', True))}
        check(circuits['literal'].ands == analytic_literal_ands(),
              'literal AND count %d != analytic %d' % (circuits['literal'].ands, analytic_literal_ands()))
        check(circuits['folded'].ands < circuits['literal'].ands, 'folding removed no ANDs')
        secret, payment = os.urandom(64), os.urandom(32)
        claim = mod.chain_code(secret)
        for name, c in circuits.items():
            check(len(c.header) == HEADER_BYTES, 'header width')
            formula = HEADER_BYTES + rounds * (ROUND_FIXED + c.stride)
            t = time.perf_counter()
            proof = mod.prove(c, secret, claim, payment)
            prove_s = time.perf_counter() - t
            check(len(proof) == formula, '%s proof length %d != formula %d' % (name, len(proof), formula))
            check(mod.verify(c, proof, claim, payment), '%s honest proof rejected' % name)
            check(not mod.verify(c, proof, claim, bytes([payment[0] ^ 1]) + payment[1:]),
                  '%s proof not bound to payment digest' % name)
            weight = spend_weight(len(proof))
            check(weight > BLOCK_WU, '%s spend fits a block (%d WU): finding refuted' % (name, weight))
            profiles[name] = {'and_gates': c.ands, 'stride_bytes': c.stride, 'proof_bytes': len(proof),
                              'min_spend_weight_wu': weight,
                              'block_ratio': round(weight / BLOCK_WU, 4),
                              'standard_ratio': round(weight / STANDARD_WU, 3),
                              'over_30kb_target': round(len(proof) / 30_000, 1),
                              'prove_wall_s': round(prove_s, 3)}
            log('%s: %s' % (name, profiles[name]))

    saving = profiles['literal']['proof_bytes'] - profiles['folded']['proof_bytes']
    check(saving == TURN_1213_SAVING, 'folded saving %d != Turn 1213 %d' % (saving, TURN_1213_SAVING))

    fits = {}
    for label, limit in (('block_4M', BLOCK_WU), ('standard_400k', STANDARD_WU)):
        a_max, stride = max_ands_fitting(rounds, limit)
        at = HEADER_BYTES + rounds * (ROUND_FIXED + stride)
        over = HEADER_BYTES + rounds * (ROUND_FIXED + stride + 1)
        check(spend_weight(at) <= limit < spend_weight(over), '%s boundary' % label)
        fits[label] = {'max_and_gates_at_383_rounds': a_max,
                       'folded_over_max': round(profiles['folded']['and_gates'] / a_max, 3),
                       'required_and_reduction_pct': round(100 * (1 - a_max / profiles['folded']['and_gates']), 2)}
    log('fit bounds: %s' % fits)

    z3r = {'no_fit_block_any_r_ge_383': str(z3_no_fit(rounds, profiles['folded']['and_gates'], BLOCK_WU)),
           'no_fit_standard_any_r_ge_383': str(z3_no_fit(rounds, profiles['folded']['and_gates'], STANDARD_WU)),
           'control_fit_at_block_max': str(z3_control(rounds, fits['block_4M']['max_and_gates_at_383_rounds'], BLOCK_WU))}
    check(z3r['no_fit_block_any_r_ge_383'] == str(unsat), 'Z3 block no-fit')
    check(z3r['no_fit_standard_any_r_ge_383'] == str(unsat), 'Z3 standard no-fit')
    check(z3r['control_fit_at_block_max'] == str(sat), 'Z3 control')
    log('z3: %s' % z3r)

    out = {'schema': 1, 'status': 'PASS', 'finding': 'SR1-F8', 'target': str(TARGET.relative_to(ROOT)),
           'rounds': rounds, 'min_rounds_for_2^-224': r_min, 'round_margin': margin,
           'profiles': profiles, 'folded_saving_bytes': saving, 'fit_bounds': fits, 'z3': z3r,
           'scope': 'Three-party ZKBoo-style HMAC-SHA512 seed proof from Turn 1213, both lowerings, single proof per spend. '
                    'Weight assumes one input, one P2TR output and the proof as one witness item. '
                    'Does not cover KKW/many-party MPCitH, VOLE-in-the-head, STARK routes or batch receipts.'}
    print(json.dumps(out, indent=1))
    print('PASS: SR1-F8 folded proof %d B -> %d WU (%.3fx block); block fit needs <= %d ANDs vs %d; '
          '383 rounds is the exact 2^-224 minimum; Z3 no-fit unsat for all r>=383'
          % (profiles['folded']['proof_bytes'], profiles['folded']['min_spend_weight_wu'],
             profiles['folded']['block_ratio'], fits['block_4M']['max_and_gates_at_383_rounds'],
             profiles['folded']['and_gates']))


T0 = time.perf_counter()
if __name__ == '__main__':
    main()
