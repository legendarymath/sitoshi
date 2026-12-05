#!/usr/bin/env python3
'''SIT-BIP-0002 R6.23: freeze of the Falcon-padded-512 (scheme_id 2) profile under leaf version 0xc2.

Normative text (consolidates R6.21, R6.22 and R6.9.3-R6.9.5 for scheme_id 2; no new constants):

  R6.23.1 Resolution. Inputs are processed in index order. For a scheme_id 2 PQ check in a 0xc2 leaf,
          a witness [sig, key, script, control] DISCLOSES a key and [sig, script, control] REFERENCES
          a key disclosed by a strictly earlier input of the same transaction (R6.9.3).
  R6.23.2 Canonical shape. The first use of a commitment in a transaction MUST be a disclosure, and
          every later use MUST be a reference (R6.9.4). A disclosure's key item MUST be an FD-1 frame
          (R6.21.1). Exactly one witness shape is therefore valid per input.
  R6.23.3 Check order: (1) signature width 666 B; (2) canonical shape; (3) fd1_decode;
          (4) commitment TaggedHash('Sitoshi/PQKey', 0x02 || pk); (5) standard Falcon verification;
          (6) register the key only after (5) succeeds (R6.9.5). The order fixes the reported reason
          only. Validity is the conjunction of all six checks.
  R6.23.4 Charge (R6.5/R6.8, unchanged): max(serialized input weight, 1,446 WU). FD-1 first use
          weighs 1,780 WU and is charged on weight. A reference is charged 1,446 WU.
  R6.23.5 Frozen for v0.8. Changing any of R6.21-R6.23 requires a new leaf version (R6.21.5), and a
          byte-for-CPU encoding must also pass the R6.22.2 admission test.

This script reruns the committed R6.21 and R6.22 drafts and pins their outputs. It then tests
R6.23.2 by swapping each input among four shapes on real liboqs keys, runs named negative vectors,
and uses Z3 to bound every disclosure/reference mix against 1.2 x H_Falcon. The largest FD-1 CPU
ratio the bound tolerates is computed exactly over every integer mix, not taken from the all-FD-1
block, because floor effects let near-all-FD-1 blocks fit one extra reference.
'''
import hashlib
import importlib.util
import json
import math
import random
import subprocess
import sys
import time
from fractions import Fraction as F
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFTS = ROOT / 'specs' / 'drafts'
R621 = DRAFTS / 'sit_bip_0002_r6_21_fd1_falcon_key_frame.py'
R622 = DRAFTS / 'sit_bip_0002_r6_22_falcon_recovery_admission_gate.py'
T1032 = ROOT / 'implementation' / 'consensus' / 'falcon_first_disclosure_radix.py'
DATASET = ROOT / 'benchmarks' / 'falcon_first_disclosure_radix.json'
R621_SHA = 'bd514513eda38c7dfdd9be23b993b29448fe2932e735763a5421be7d8f505a54'
SEED = 1065
KEYS = 4
RANDOM_TXS = 8
SHAPES = ('fd1', 'standard', 'triples', 'reference')


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def run_json(path):
    p = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, text=True, timeout=900)
    require(p.returncode == 0, '%s exited %d: %s %s' % (path.name, p.returncode, p.stderr[-800:], p.stdout[-400:]))
    out = p.stdout
    i = out.find('{\n')
    if i < 0:
        i = out.find('{')
    return json.loads(out[i:])


def main():
    t0 = time.time()
    require(hashlib.sha256(R621.read_bytes()).hexdigest() == R621_SHA, 'R6.21 source differs from the frozen digest')
    h622 = hashlib.sha256(R622.read_bytes()).hexdigest()

    # ---- 1. Replay R6.21 and R6.22 and pin their frozen outputs ----
    r621 = run_json(R621)
    require(r621['status'] == 'PASS', 'R6.21 status')
    require(r621['accepted_encodings_per_key'] == [1], 'R6.21 encodings per key')
    require(r621['differential']['python_native_disagreements'] == 0, 'R6.21 python/native')
    require(r621['differential']['same_key_alias'] == 0, 'R6.21 alias')
    require(r621['fd1_frame_bytes']['min'] == r621['fd1_frame_bytes']['max'] == 874, 'R6.21 frame width')
    require(r621['cpu_bound']['min_charged_wu'] == 1780 and r621['cpu_bound']['fd1_checks_per_block'] == 2247, 'R6.21 charge')
    require(r621['z3_t1042_replay']['step_alias_same_digit_same_next'] == 'unsat', 'R6.21 z3')
    r622 = run_json(R622)
    require(r622['status'] == 'PASS', 'R6.22 status')
    require(r622['fd1']['charged_wu'] == 1780, 'R6.22 FD-1 charge')
    require(abs(r622['break_even']['r_star'] - 1.23071) < 1e-4, 'R6.22 break-even')
    require(r622['z3'] == {'above_break_even_beats_fd1': 'unsat', 'break_even_ratio_beats_fd1': 'sat',
                           'measured_min_ratio_beats_fd1': 'unsat'}, 'R6.22 z3')

    # ---- 2. R6.23 reference validator ----
    fd1 = load(R621, 'r621')
    m32 = load(T1032, 't1032')
    SIG, C = fd1.SIG_BYTES, fd1.FLOOR_WU
    SCRIPT, CONTROL = bytes(fd1.SCRIPT_B), bytes(fd1.CONTROL_B)

    def input_wu(items):
        return fd1.STRIPPED_INPUT_WU + 1 + sum(fd1.cs_len(len(x)) + len(x) for x in items)

    def validate_tx(inputs, verifier):
        table, charges = {}, []
        for i, inp in enumerate(inputs):
            sig, key, commit, msg = inp['sig'], inp['key'], inp['commit'], inp['msg']
            if len(sig) != SIG:
                return False, 'sig_width', i, charges
            if key is not None:
                if commit in table:
                    return False, 'must_reference', i, charges
                pk, why = fd1.fd1_decode(key)
                if pk is None:
                    return False, why, i, charges
                if fd1.key_commitment(pk) != commit:
                    return False, 'commitment', i, charges
                items = [sig, key, SCRIPT, CONTROL]
            else:
                if commit not in table:
                    return False, 'must_disclose', i, charges
                pk = table[commit]
                items = [sig, SCRIPT, CONTROL]
            if not verifier.verify(msg, sig, pk):
                return False, 'signature', i, charges
            if key is not None:
                table[commit] = pk
            charges.append(max(input_wu(items), C))
        return True, 'ok', None, charges

    rng = random.Random(SEED)
    signers, keys = [], []
    with m32.oqs.Signature(m32.MECHANISM) as verifier:
        try:
            for k in range(KEYS):
                s = m32.oqs.Signature(m32.MECHANISM)
                signers.append(s)
                pk = s.generate_keypair()
                digits = m32.unpack_key(pk)
                enc = {'fd1': m32.encode_stream(digits), 'standard': pk, 'triples': m32.encode_triples(digits)}
                require(fd1.fd1_decode(enc['fd1'])[0] == pk, 'FD-1 round trip')
                keys.append({'pk': pk, 'commit': fd1.key_commitment(pk), 'enc': enc})

            def build(pattern, tag):
                seen, out = set(), []
                for i, k in enumerate(pattern):
                    msg = hashlib.sha256(b'Sitoshi R6.23 ' + tag + i.to_bytes(2, 'big')).digest()
                    first = k not in seen
                    seen.add(k)
                    out.append({'k': k, 'msg': msg, 'sig': signers[k].sign(msg), 'commit': keys[k]['commit'],
                                'key': keys[k]['enc']['fd1'] if first else None,
                                'canonical': 'fd1' if first else 'reference'})
                return out

            def with_shape(inputs, i, shape):
                out = [dict(x) for x in inputs]
                out[i]['key'] = None if shape == 'reference' else keys[out[i]['k']]['enc'][shape]
                return out

            # 2a. Shape-uniqueness sweep
            patterns = [[0, 0, 1, 1, 0]]
            for _ in range(RANDOM_TXS):
                n = rng.randrange(2, 7)
                patterns.append([rng.randrange(KEYS) for _ in range(n)])
            sweep_inputs, accepted_counts, canonical_ok, tx_charges = 0, set(), True, []
            base_tx = None
            for t, pat in enumerate(patterns):
                tx = build(pat, b'tx%d ' % t)
                if t == 0:
                    base_tx = tx
                ok, why, at, ch = validate_tx(tx, verifier)
                require(ok, 'canonical tx %d rejected: %s at %s' % (t, why, at))
                exp = [1780 if x['canonical'] == 'fd1' else 1446 for x in tx]
                require(ch == exp, 'charge vector tx %d: %r' % (t, ch))
                tx_charges.append(sum(ch))
                for i in range(len(tx)):
                    valid = [s for s in SHAPES if validate_tx(with_shape(tx, i, s), verifier)[0]]
                    accepted_counts.add(len(valid))
                    canonical_ok &= valid == [tx[i]['canonical']]
                    sweep_inputs += 1
            require(accepted_counts == {1} and canonical_ok, 'shape uniqueness: %r' % accepted_counts)

            # 2b. Named negative vectors on base tx [A, A, B, B, A]
            b = base_tx
            A, B = 0, 1

            def mod(i, **kw):
                out = [dict(x) for x in b]
                out[i].update(kw)
                return out

            fwd = build([A, A], b'fwd ')
            fwd[0]['key'], fwd[1]['key'] = None, keys[A]['enc']['fd1']
            neg = {
                'redisclose_fd1': (mod(1, key=keys[A]['enc']['fd1']), 'must_reference', 1),
                'redisclose_standard': (mod(1, key=keys[A]['pk']), 'must_reference', 1),
                'first_use_reference': (mod(0, key=None), 'must_disclose', 0),
                'first_use_standard_key': (mod(0, key=keys[A]['enc']['standard']), 'fd1_tag', 0),
                'first_use_triples': (mod(0, key=keys[A]['enc']['triples']), 'fd1_tag', 0),
                'wrong_key_frame': (mod(0, key=keys[B]['enc']['fd1']), 'commitment', 0),
                'forward_reference': (fwd, 'must_disclose', 0),
                'disclosure_bad_signature': (mod(0, sig=b[1]['sig']), 'signature', 0),
                'reference_bad_signature': (mod(1, sig=b[0]['sig']), 'signature', 1),
                'cross_key_reference': (mod(3, commit=keys[A]['commit']), 'signature', 3),
                'short_signature': (mod(0, sig=b[0]['sig'][:-1]), 'sig_width', 0),
            }
            neg_out = {}
            for name, (tx, want, at_want) in neg.items():
                ok, why, at, _ = validate_tx(tx, verifier)
                neg_out[name] = {'reason': why, 'at': at, 'matched': (not ok) and why == want and at == at_want}
            require(all(v['matched'] for v in neg_out.values()), 'negatives: %r' % neg_out)
        finally:
            for s in signers:
                s.free() if hasattr(s, 'free') else None

    # ---- 3. Block bound over every disclosure/reference mix ----
    BLOCK, H = fd1.BLOCK_WU, fd1.H_FALCON
    K = F(BLOCK) / (F(12, 10) * H)
    require(math.ceil(K) == C, 'R6.5 constant drift')
    if DATASET.exists():
        d = json.loads(DATASET.read_text())['profiles']
        base, extra = F(d['standard']['median_cpu_ns_per_payment']), F(d['radix_stream32']['median_paired_extra_cpu_ns_per_payment'])
        src = str(DATASET.relative_to(ROOT))
    else:
        base, extra = F(37813.6328125), F(1570.4453125)
        src = 'Turn 1032 printed receipt (dataset absent)'
    r_fd1 = (base + extra) / base
    budget = F(12, 10) * H
    W_FD1, W_REF = 1780, C
    N_FD1 = BLOCK // W_FD1

    def zq(fr):
        return z3.Q(fr.numerator, fr.denominator)

    def mix(ref_charge, ratio):
        nd, nr = z3.Ints('nd nr')
        s = z3.Solver()
        s.add(nd >= 0, nr >= 0, W_FD1 * nd + ref_charge * nr <= BLOCK)
        s.add(z3.ToReal(nd) * zq(ratio) + z3.ToReal(nr) > zq(budget))
        return str(s.check())

    # Exact largest FD-1 CPU ratio under which every integer mix stays within budget.
    # For nd FD-1 inputs the most references that fit is floor((BLOCK - W_FD1*nd)/W_REF), so the
    # condition is nd*r + floor(...) <= budget for all nd in [0, N_FD1]. nd = 0 does not depend on r.
    require(F(BLOCK // W_REF) <= budget, 'all-reference block exceeds budget')
    r_star, nd_star = min((F(budget - (BLOCK - W_FD1 * nd) // W_REF) / nd, nd) for nd in range(1, N_FD1 + 1))
    naive_slack = budget / N_FD1  # all-FD-1 block only; ignores near-full blocks that fit one more reference
    require(r_fd1 < r_star, 'measured FD-1 ratio %.6f not below exact threshold %.6f' % (float(r_fd1), float(r_star)))

    zr = {'all_mixes_within_1p2x': mix(W_REF, r_fd1),
          'reference_floor_1445_breaks': mix(W_REF - 1, r_fd1),
          'fd1_ratio_at_threshold_within': mix(W_REF, r_star),
          'fd1_ratio_above_threshold_breaks': mix(W_REF, r_star + F(1, 10**6))}
    require(zr == {'all_mixes_within_1p2x': 'unsat', 'reference_floor_1445_breaks': 'sat',
                   'fd1_ratio_at_threshold_within': 'unsat', 'fd1_ratio_above_threshold_breaks': 'sat'}, 'z3 ' + json.dumps(zr))
    worst = max((nd * r_fd1 + (BLOCK - W_FD1 * nd) // W_REF) for nd in range(0, N_FD1 + 1))
    require(worst <= budget, 'enumerated worst mix exceeds budget')

    print(json.dumps({
        'status': 'PASS',
        'rule': 'R6.23: Falcon 0xc2 frozen = FD-1 first disclosure + mandatory in-transaction reference + fixed check order + 1,446 WU floor',
        'imports': {'r6_21': str(R621.relative_to(ROOT)), 'r6_21_sha256': R621_SHA,
                    'r6_22': str(R622.relative_to(ROOT)), 'r6_22_sha256': h622, 'fd1_cpu_source': src},
        'replayed': {'r6_21_frame_bytes': 874, 'r6_21_checks_per_block': r621['cpu_bound']['fd1_checks_per_block'],
                     'r6_21_mutants': r621['differential']['mutants'], 'r6_22_r_star': r622['break_even']['r_star']},
        'shape_sweep': {'transactions': len(patterns), 'inputs_swept': sweep_inputs, 'shapes_per_input': len(SHAPES),
                        'accepted_shapes_per_input': sorted(accepted_counts), 'canonical_shape_always_the_one': canonical_ok,
                        'tx_charged_wu': tx_charges},
        'charges_wu': {'fd1_first_use': W_FD1, 'reference': W_REF, 'reference_saving': W_FD1 - W_REF},
        'negatives': neg_out,
        'block_bound': {'budget_1p2x': float(budget), 'r_fd1': round(float(r_fd1), 4),
                        'worst_enumerated_check_equivalents': round(float(worst), 1),
                        'all_reference_block_check_equivalents': BLOCK // W_REF,
                        'fd1_ratio_threshold_exact': round(float(r_star), 6), 'fd1_ratio_threshold_binding_nd': nd_star,
                        'fd1_ratio_threshold_binding_refs': (BLOCK - W_FD1 * nd_star) // W_REF,
                        'naive_all_fd1_slack': round(float(naive_slack), 6),
                        'naive_slack_overstated': naive_slack > r_star,
                        'headroom_over_measured': round(float(r_star / r_fd1), 4), 'z3': zr},
        'scope': 'Real liboqs Falcon-padded-512 keys and signatures; per-input digests are labelled stand-ins for the R6 sighash; script/control are 34/33-byte placeholders. The block bound uses Turn 1032 median CPU ratios and ignores the requirement that each transaction contain a disclosure, which makes it conservative. No Bitcoin Core relay or timing in this script.',
        'seed': SEED, 'elapsed_s': round(time.time() - t0, 2),
    }, indent=1, sort_keys=True))


if __name__ == '__main__':
    main()
