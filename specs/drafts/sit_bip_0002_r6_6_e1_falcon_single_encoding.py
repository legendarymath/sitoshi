#!/usr/bin/env python3
# SIT-BIP-0002 R6.6-E1: Falcon single-encoding rule. Closes RT-TD1a/b/c (T2530).
#
# Consensus rule (tapleaf PQ checks with alg Falcon-padded-512, including FE-1 leaf 0xc4):
#   E1.1 The signature witness item MUST be exactly 666 bytes.
#   E1.2 Byte 0 MUST be 0x39 (compressed format, logn = 9).
#   E1.3 Bytes 41..665 MUST decode as canonical compressed s2: 512 coefficients, no negative
#        zero, high part <= 15, unused bits of the final used byte zero, and every byte after
#        the final used byte zero.
#   E1.4 The stock FN-DSA-512 padded verification equation MUST pass.
#   Every other length or encoding fails. The trimmed form is never a consensus encoding.
# Transport (non-consensus, optional): a peer MAY send the zero-tail trim y. The receiver
#   accepts y only if 42 <= len(y) <= 666 and y[-1] != 0, and restores y || 0^(666-len(y))
#   before wtxid, weight or policy. 0 consensus bytes. Work rows unchanged: FA 1,628, FE-1 1,817.
import hashlib, importlib.util, json, subprocess, sys, time, warnings
from pathlib import Path
warnings.filterwarnings('ignore')
import oqs
from z3 import Solver, Int, Array, IntSort, BitVecSort, BitVecVal, Select, ForAll, Implies, And

ROOT = Path(__file__).resolve().parents[2]
TD1 = ROOT / 'implementation' / 'redteam' / 'rt_td1_falcon_trim_dual_encoding_malleability_gate.py'
F1 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_6_f1_fe1_panel_intake.py'
PAD_LEN = 666
PREFIX = 41
HEADER = 0x39
KEYS = 32
PER_KEY = 8
VAR_KEYS = 8
VAR_PER_KEY = 8
ROWS = {'FA': 1628, 'FE': 1817}


def load_td1():
    spec = importlib.util.spec_from_file_location('rt_td1_gate', str(TD1))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def cs_len(n):
    return 1 if n < 253 else (3 if n <= 0xffff else 5)


def item_weight(n):
    return cs_len(n) + n


def e1_check(td1, pad_v, msg, sig, pk):
    if len(sig) != PAD_LEN:
        return 'length'
    if sig[0] != HEADER:
        return 'header'
    d = td1.decode(sig[PREFIX:])
    if d is None:
        return 'noncanonical_s2'
    coefs, pos, nbytes, pad_bits, pad_ok = d
    if not pad_ok:
        return 'pad_bits'
    if any(sig[PREFIX + nbytes:]):
        return 'nonzero_tail'
    if not td1.accepts(pad_v, msg, sig, pk):
        return 'verify'
    return 'ok'


def transport_restore(y):
    if len(y) < PREFIX + 1 or len(y) > PAD_LEN or y[-1] == 0:
        return None
    return y + bytes(PAD_LEN - len(y))


def mutants(td1, sig):
    body = sig[PREFIX:]
    coefs, pos, nbytes, pad_bits, pad_ok = td1.decode(body)
    exact = PREFIX + nbytes
    trimmed = sig[:exact]
    m = {
        'trimmed': trimmed,
        'trimmed_plus0': trimmed + bytes(1),
        'padded_plus0': sig + bytes(1),
        'padded_minus1': sig[:PAD_LEN - 1],
        'header_0x29': bytes([0x29]) + sig[1:],
        'header_0x59': bytes([0x59]) + sig[1:],
        'header_0x3a': bytes([0x3a]) + sig[1:],
        'nonce_flip': sig[:1] + bytes([sig[1] ^ 1]) + sig[2:],
    }
    if exact < PAD_LEN:
        m['tail_nonzero'] = sig[:PAD_LEN - 1] + bytes([1])
    if 0 in coefs:
        t = sig[:PREFIX] + td1.encode(coefs, neg_zero=coefs.index(0))
        if len(t) <= PAD_LEN:
            m['negzero'] = t + bytes(PAD_LEN - len(t))
    if pad_bits > 0:
        mb = bytearray(body[:nbytes])
        mb[-1] |= 1
        t = sig[:PREFIX] + bytes(mb)
        m['padbit'] = t + bytes(PAD_LEN - len(t))
    return exact, trimmed, m


def z3_lemmas(min_exact):
    out = {}
    l1, l2, w1, w2 = Int('l1'), Int('l2'), Int('w1'), Int('w2')
    s = Solver()
    s.add(l1 != l2, l1 == PAD_LEN, l2 == PAD_LEN)
    out['e1_two_lengths'] = str(s.check())
    s = Solver()
    s.add(l1 == PAD_LEN, l2 == min_exact, l1 != l2, w1 == l1 + 3, w2 == l2 + 3, w1 - w2 > 0)
    out['router_two_lengths_weight_delta'] = str(s.check())
    A = Array('A', IntSort(), BitVecSort(8))
    e1, e2, i = Int('e1'), Int('e2'), Int('i')
    zero = BitVecVal(0, 8)
    s = Solver()
    s.set('timeout', 20000)
    for e in (e1, e2):
        s.add(e >= PREFIX + 1, e <= PAD_LEN, Select(A, e - 1) != zero)
        s.add(ForAll([i], Implies(And(i >= e, i < PAD_LEN), Select(A, i) == zero)))
    s.add(e1 != e2)
    out['transport_unique_trim'] = str(s.check())
    return out


def rerun_f1():
    try:
        p = subprocess.run([sys.executable, str(F1)], capture_output=True, text=True,
                           timeout=600, cwd=str(ROOT))
        lines = p.stdout.strip().splitlines()
        tail = lines[-1] if lines else ''
        ok = (p.returncode == 0 and 'F1_FE1_PANEL_INTAKE_FROZEN' in tail
              and 'FA=1628' in tail and 'FE=1817' in tail)
        return ok, tail
    except Exception as ex:
        return False, repr(ex)


def main():
    t0 = time.time()
    td1 = load_td1()
    pad_v = oqs.Signature('Falcon-padded-512')
    var_v = oqs.Signature('Falcon-512')
    recs = []
    for k in range(KEYS):
        with oqs.Signature('Falcon-padded-512') as s:
            pk = s.generate_keypair()
            for j in range(PER_KEY):
                msg = hashlib.sha256(b'SIT-E1|' + bytes([k, j])).digest()
                recs.append((pk, msg, s.sign(msg)))

    fixture = hashlib.sha256()
    c = dict(header_ok=0, orig_ok=0, unique=0, trimmed_rejected=0, router_dual=0,
             transport_roundtrip=0, transport_rejects_zero_end=0)
    reasons, built, stock_lenient = {}, {}, {}
    superset_violations = 0
    inflation, exact_lens, e1_weights = [], [], set()
    for pk, msg, sig in recs:
        fixture.update(sig)
        if len(sig) == PAD_LEN and sig[0] == HEADER:
            c['header_ok'] += 1
        ok0 = e1_check(td1, pad_v, msg, sig, pk) == 'ok'
        c['orig_ok'] += int(ok0)
        if ok0:
            e1_weights.add(item_weight(len(sig)))
        exact, trimmed, ms = mutants(td1, sig)
        exact_lens.append(exact)
        accepted = int(ok0)
        for kind, mt in ms.items():
            built[kind] = built.get(kind, 0) + 1
            r = e1_check(td1, pad_v, msg, mt, pk)
            reasons.setdefault(kind, {})
            reasons[kind][r] = reasons[kind].get(r, 0) + 1
            stock = td1.accepts(pad_v, msg, mt, pk)
            if r == 'ok':
                accepted += 1
                if not stock:
                    superset_violations += 1
            elif stock:
                stock_lenient[kind] = stock_lenient.get(kind, 0) + 1
            if kind == 'trimmed' and r != 'ok':
                c['trimmed_rejected'] += 1
        if ok0 and accepted == 1:
            c['unique'] += 1
        if exact < PAD_LEN:
            if td1.accepts(pad_v, msg, sig, pk) and td1.accepts(var_v, msg, trimmed, pk):
                c['router_dual'] += 1
                inflation.append(item_weight(PAD_LEN) - item_weight(exact))
        if transport_restore(trimmed) == sig:
            c['transport_roundtrip'] += 1
        if transport_restore(trimmed + bytes(1)) is None and transport_restore(sig + bytes(1)) is None:
            c['transport_rejects_zero_end'] += 1
    oversize_rejected = transport_restore(bytes([HEADER]) + bytes(40) + bytes([1]) * 626) is None

    var = dict(samples=0, len_ne_666=0, len_ne_666_rejected=0, lt_666=0, gt_666=0,
               padded_to_666_accepted=0)
    for k in range(VAR_KEYS):
        with oqs.Signature('Falcon-512') as s:
            pk = s.generate_keypair()
            for j in range(VAR_PER_KEY):
                msg = hashlib.sha256(b'SIT-E1-var|' + bytes([k, j])).digest()
                sg = s.sign(msg)
                L = len(sg)
                var['samples'] += 1
                if L != PAD_LEN:
                    var['len_ne_666'] += 1
                    if e1_check(td1, pad_v, msg, sg, pk) != 'ok':
                        var['len_ne_666_rejected'] += 1
                if L < PAD_LEN:
                    var['lt_666'] += 1
                    if e1_check(td1, pad_v, msg, sg + bytes(PAD_LEN - L), pk) == 'ok':
                        var['padded_to_666_accepted'] += 1
                if L > PAD_LEN:
                    var['gt_666'] += 1

    min_exact = min(exact_lens)
    zl = z3_lemmas(min_exact)
    f1_ok, f1_tail = rerun_f1()
    total = len(recs)
    checks = {
        'fixtures_666_header_0x39': c['header_ok'] == total,
        'e1_accepts_all_originals': c['orig_ok'] == total,
        'e1_exactly_one_encoding_per_payment': c['unique'] == total,
        'e1_rejects_trimmed_all': c['trimmed_rejected'] == total,
        'all_mutant_kinds_rejected': all(v.get('ok', 0) == 0 for v in reasons.values()),
        'negzero_and_padbit_built_and_rejected': (built.get('negzero', 0) >= 1 and built.get('padbit', 0) >= 1
                                                  and reasons['negzero'].get('ok', 0) == 0
                                                  and reasons['padbit'].get('ok', 0) == 0),
        'e1_subset_of_stock_padded': superset_violations == 0,
        'either_router_baseline_malleable': c['router_dual'] > 0,
        'transport_roundtrip_all': c['transport_roundtrip'] == total,
        'transport_rejects_zero_end_and_oversize': c['transport_rejects_zero_end'] == total and oversize_rejected,
        'variable_len_ne_666_rejected': var['len_ne_666'] == var['len_ne_666_rejected'],
        'serialized_item_weight_single_value': e1_weights == {item_weight(PAD_LEN)},
        'z3_e1_single_length_unsat': zl['e1_two_lengths'] == 'unsat',
        'z3_router_two_lengths_sat': zl['router_two_lengths_weight_delta'] == 'sat',
        'z3_transport_unique_trim_unsat': zl['transport_unique_trim'] == 'unsat',
        'f1_rerun_rows_unchanged': f1_ok,
    }
    infl = dict(count=len(inflation), min=min(inflation) if inflation else 0,
                max=max(inflation) if inflation else 0,
                mean=round(sum(inflation) / len(inflation), 3) if inflation else 0)
    ok = all(checks.values())
    token = 'E1_FALCON_SINGLE_ENCODING_PADDED_ONLY' if ok else 'E1_FAILED'
    out = {
        'gate': 'SIT-BIP-0002 R6.6-E1',
        'closes': ['RT-TD1a', 'RT-TD1b', 'RT-TD1c'],
        'payments': total,
        'fixture_sha256': fixture.hexdigest(),
        'counts': c,
        'mutants_built': built,
        'e1_reasons_by_mutant': reasons,
        'stock_padded_lenient_where_e1_rejects': stock_lenient,
        'either_router_item_weight_inflation_wu': infl,
        'exact_len_range': [min_exact, max(exact_lens)],
        'e1_item_weight_wu': sorted(e1_weights),
        'variable_signer': var,
        'z3': zl,
        'rows_wu': ROWS,
        'row_basis': 'T2524 stock_padded 37.744 us vs trimmed_direct 37.804 us: consensus path is the padded path already priced; 0 WU change',
        'f1_rerun_tail': f1_tail,
        'demands': {
            'RT-TD1a': 'One accepted encoding per check: padded 666 B only; trimmed is transport-only.',
            'RT-TD1b': 'Moot for consensus (E1.1 fixes length); transport also rejects len > 666.',
            'RT-TD1c': 'Serialized item weight fixed at 669 WU; per-check charge rows unchanged.'
        },
        'scope': 'One host, liboqs stock Falcon verifiers, synthetic digests, RT-TD1 spec-derived decoder as canonical oracle. 0 consensus bytes, 0 WU change.',
        'veto_effect': 'Closes RT-TD1 encoding blockers only. R6.5 veto stands: physical arm64/apple_m/riscv64 sit-z9-report/1 records and the measured FE-1 panel remain open.',
        'checks': checks,
        'checks_passed': sum(1 for v in checks.values() if v),
        'checks_total': len(checks),
        'failures': [k for k, v in checks.items() if not v],
        'token': token,
        'runtime_s': round(time.time() - t0, 2),
    }
    print(json.dumps(out, indent=1))
    print(('PASS' if ok else 'FAIL') + ': SIT-BIP-0002 R6.6-E1 | ' + token
          + ' | payments=' + str(total) + ' unique=' + str(c['unique'])
          + ' | router_dual=' + str(c['router_dual']) + ' infl_max=' + str(infl['max']) + ' WU'
          + ' | FA=1628 FE=1817 unchanged | ' + str(out['checks_passed']) + '/' + str(out['checks_total']) + ' checks')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
