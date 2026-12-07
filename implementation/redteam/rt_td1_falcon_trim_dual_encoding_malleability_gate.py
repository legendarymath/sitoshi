#!/usr/bin/env python3
# RT-TD1: Falcon trimmed/padded dual-encoding malleability gate.
# Attacks T2520/T2523/T2524: if any relay or consensus path accepts BOTH the
# 666-byte Falcon-padded-512 encoding and its trimmed variable-length form,
# a third party can swap encodings, changing wtxid and witness weight.
# Also probes stock liboqs verifiers with non-canonical variants and measures
# how often the variable signer emits records longer than 666 bytes.
import hashlib, json, math, os, statistics, sys, time, warnings
warnings.filterwarnings('ignore')
import oqs
from z3 import BitVec, Int, Solver, Or, ULT, LShR

KEYS = int(os.environ.get('RTTD1_KEYS', '64'))
PER_KEY = 8
TAIL_KEYS = 16
TAIL_PER_KEY = int(os.environ.get('RTTD1_TAIL', '1250'))
PAD_LEN = 666
PREFIX = 41
HEADER = 0x39
N = 512
ZERO = bytes([0])


def bit(body, pos):
    return (body[pos >> 3] >> (7 - (pos & 7))) & 1


def decode(body):
    # Falcon compressed s2: sign bit, 7 low bits, unary high part ended by 1.
    total = len(body) * 8
    pos = 0
    coefs = []
    for _ in range(N):
        if pos + 9 > total:
            return None
        s = bit(body, pos)
        pos += 1
        low = 0
        for _ in range(7):
            low = (low << 1) | bit(body, pos)
            pos += 1
        hi = 0
        while True:
            if pos >= total:
                return None
            b = bit(body, pos)
            pos += 1
            if b:
                break
            hi += 1
            if hi > 15:
                return None
        t = (hi << 7) | low
        if s and t == 0:
            return None
        coefs.append(-t if s else t)
    nbytes = (pos + 7) // 8
    pad_bits = nbytes * 8 - pos
    pad_ok = (body[nbytes - 1] & ((1 << pad_bits) - 1)) == 0
    return coefs, pos, nbytes, pad_bits, pad_ok


def encode(coefs, neg_zero=None):
    bits = []
    for i, x in enumerate(coefs):
        t = abs(x)
        bits.append(1 if (x < 0 or i == neg_zero) else 0)
        for k in range(6, -1, -1):
            bits.append((t >> k) & 1)
        bits.extend([0] * (t >> 7))
        bits.append(1)
    while len(bits) % 8:
        bits.append(0)
    out = bytearray()
    for i in range(0, len(bits), 8):
        v = 0
        for b in bits[i:i + 8]:
            v = (v << 1) | b
        out.append(v)
    return bytes(out)


def accepts(v, msg, sig, pk):
    try:
        return bool(v.verify(msg, sig, pk))
    except Exception:
        return False


def z3_lemmas(min_exact):
    out = {}
    s = Solver()
    b = BitVec('b', 8)
    p = BitVec('p', 8)
    s.add(ULT(p, 8), (LShR(b, p) & 1) == 1, b == 0)
    out['final_byte_with_terminator_nonzero'] = str(s.check())
    l1, l2, e = Int('l1'), Int('l2'), Int('e')
    s = Solver()
    s.add(l1 != l2, l1 == e, l2 == e)
    out['canonical_rule_two_lengths'] = str(s.check())
    s = Solver()
    s.add(e == min_exact, e < PAD_LEN, l1 != l2,
          Or(l1 == PAD_LEN, l1 == e), Or(l2 == PAD_LEN, l2 == e))
    out['either_router_two_lengths'] = str(s.check())
    return out


def main():
    t0 = time.time()
    pad_v = oqs.Signature('Falcon-padded-512')
    var_v = oqs.Signature('Falcon-512')
    recs = []
    for k in range(KEYS):
        with oqs.Signature('Falcon-padded-512') as signer:
            pk = signer.generate_keypair()
            for j in range(PER_KEY):
                msg = hashlib.sha256(b'RT-TD1|' + bytes([k % 256, j])).digest()
                recs.append((pk, msg, signer.sign(msg)))

    fixture = hashlib.sha256()
    c = dict(header_len_ok=0, roundtrip=0, tail_zero=0, last_nonzero=0,
             strip_eq_exact=0, pad_accept=0, trim_var_accept=0,
             wrong_msg_reject=0, x_pad_by_var=0, x_trim_by_pad=0,
             x_trim_plus0_by_var=0, x_pad_plus0_by_pad=0, dual_pairs=0,
             same_bytes=0)
    inflation = []
    exact_lens = []
    neg = dict(tested=0, var_accept=0, pad_accept=0, own_decoder_rejects=0)
    padbit = dict(tested=0, var_accept=0, pad_accept=0, own_decoder_rejects=0)
    for pk, msg, sig in recs:
        fixture.update(sig)
        if len(sig) == PAD_LEN and sig[0] == HEADER:
            c['header_len_ok'] += 1
        body = sig[PREFIX:]
        d = decode(body)
        if d is None:
            continue
        coefs, nbits, nbytes, pad_bits, pad_ok = d
        exact = PREFIX + nbytes
        exact_lens.append(exact)
        trimmed = sig[:exact]
        if encode(coefs) == body[:nbytes] and pad_ok:
            c['roundtrip'] += 1
        if all(x == 0 for x in body[nbytes:]):
            c['tail_zero'] += 1
        if body[nbytes - 1] != 0:
            c['last_nonzero'] += 1
        if len(sig.rstrip(ZERO)) == exact:
            c['strip_eq_exact'] += 1
        a = accepts(pad_v, msg, sig, pk)
        b = accepts(var_v, msg, trimmed, pk)
        c['pad_accept'] += int(a)
        c['trim_var_accept'] += int(b)
        wrong = hashlib.sha256(msg).digest()
        if not accepts(pad_v, wrong, sig, pk) and not accepts(var_v, wrong, trimmed, pk):
            c['wrong_msg_reject'] += 1
        if exact < PAD_LEN:
            c['x_pad_by_var'] += int(accepts(var_v, msg, sig, pk))
            c['x_trim_by_pad'] += int(accepts(pad_v, msg, trimmed, pk))
            if a and b:
                c['dual_pairs'] += 1
                inflation.append(PAD_LEN - exact)
            if exact + 1 < PAD_LEN:
                c['x_trim_plus0_by_var'] += int(accepts(var_v, msg, trimmed + ZERO, pk))
        else:
            c['same_bytes'] += 1
        c['x_pad_plus0_by_pad'] += int(accepts(pad_v, msg, sig + ZERO, pk))
        if neg['tested'] < 16 and 0 in coefs:
            nb = encode(coefs, neg_zero=coefs.index(0))
            t2 = sig[:PREFIX] + nb
            p2 = t2 + bytes(PAD_LEN - len(t2))
            neg['tested'] += 1
            neg['var_accept'] += int(accepts(var_v, msg, t2, pk))
            neg['pad_accept'] += int(accepts(pad_v, msg, p2, pk))
            neg['own_decoder_rejects'] += int(decode(nb) is None)
        if padbit['tested'] < 16 and pad_bits > 0:
            mb = bytearray(body[:nbytes])
            mb[-1] |= 1
            t3 = sig[:PREFIX] + bytes(mb)
            p3 = t3 + bytes(PAD_LEN - len(t3))
            padbit['tested'] += 1
            padbit['var_accept'] += int(accepts(var_v, msg, t3, pk))
            padbit['pad_accept'] += int(accepts(pad_v, msg, p3, pk))
            dd = decode(bytes(mb))
            padbit['own_decoder_rejects'] += int(dd is None or not dd[4])

    lens = []
    sign_ns = []
    over = []
    for k in range(TAIL_KEYS):
        with oqs.Signature('Falcon-512') as s:
            pk = s.generate_keypair()
            for j in range(TAIL_PER_KEY):
                m = hashlib.sha256(b'RT-TD1-tail|' + k.to_bytes(2, 'big') + j.to_bytes(4, 'big')).digest()
                t = time.perf_counter_ns()
                sg = s.sign(m)
                sign_ns.append(time.perf_counter_ns() - t)
                lens.append(len(sg))
                if len(sg) > PAD_LEN and len(over) < 8:
                    over.append(dict(len=len(sg), var_accept=accepts(var_v, m, sg, pk),
                                     pad_accept_truncated=accepts(pad_v, m, sg[:PAD_LEN], pk)))
    mean = statistics.fmean(lens)
    sd = statistics.pstdev(lens)
    z = (PAD_LEN + 0.5 - mean) / sd if sd > 0 else float('inf')
    p_tail = 0.5 * math.erfc(z / math.sqrt(2))
    med_sign = statistics.median(sign_ns)
    grind_s = (med_sign / 1e9) / p_tail if p_tail > 0 else None
    n_over = sum(1 for L in lens if L > PAD_LEN)

    min_exact = min(exact_lens) if exact_lens else PAD_LEN - 1
    zl = z3_lemmas(min_exact)
    total = len(recs)
    checks = {
        'fixtures_666_header_0x39': c['header_len_ok'] == total,
        'own_decoder_roundtrip_all': c['roundtrip'] == total,
        'padding_tail_all_zero': c['tail_zero'] == total,
        'final_comp_byte_nonzero_all': c['last_nonzero'] == total,
        'strip_trim_equals_exact_trim_all': c['strip_eq_exact'] == total,
        'stock_padded_accepts_all': c['pad_accept'] == total,
        'trimmed_variable_accepts_all_T2524': c['trim_var_accept'] == total,
        'wrong_message_rejected_all': c['wrong_msg_reject'] == total,
        'negzero_mutants_built_and_self_rejected': neg['tested'] >= 1 and neg['own_decoder_rejects'] == neg['tested'],
        'padbit_mutants_built_and_self_rejected': padbit['tested'] >= 1 and padbit['own_decoder_rejects'] == padbit['tested'],
        'z3_final_byte_nonzero_unsat': zl['final_byte_with_terminator_nonzero'] == 'unsat',
        'z3_canonical_single_length_unsat': zl['canonical_rule_two_lengths'] == 'unsat',
        'z3_either_router_two_lengths_sat': zl['either_router_two_lengths'] == 'sat',
        'tail_sampled_complete': len(lens) == TAIL_KEYS * TAIL_PER_KEY,
    }
    stock_noncanonical = (c['x_pad_by_var'] + c['x_trim_by_pad'] + c['x_trim_plus0_by_var']
                          + c['x_pad_plus0_by_pad'] + neg['var_accept'] + neg['pad_accept']
                          + padbit['var_accept'] + padbit['pad_accept'])
    if stock_noncanonical:
        token = 'RTTD1_STOCK_FALCON_VERIFIER_ACCEPTS_NONCANONICAL'
    elif c['dual_pairs']:
        token = 'RTTD1_STOCK_CANONICAL_EITHER_ROUTER_MALLEABLE'
    else:
        token = 'RTTD1_NO_DUAL_ENCODING_FOUND'
    infl = dict(count=len(inflation),
                min=min(inflation) if inflation else 0,
                median=statistics.median(inflation) if inflation else 0,
                mean=round(statistics.fmean(inflation), 3) if inflation else 0,
                max=max(inflation) if inflation else 0)
    out = {
        'gate': 'RT-TD1',
        'targets': ['T2520', 'T2523', 'T2524'],
        'fixtures': total,
        'fixture_sha256': fixture.hexdigest(),
        'counts': c,
        'stock_noncanonical_acceptances': stock_noncanonical,
        'negzero_mutants': neg,
        'padbit_mutants': padbit,
        'either_router_witness_inflation_bytes': infl,
        'inflation_max_vbytes': infl['max'] / 4.0,
        'exact_len_range': [min(exact_lens) if exact_lens else None, max(exact_lens) if exact_lens else None],
        'variable_signer_tail': {
            'samples': len(lens), 'mean_len': round(mean, 3), 'sd_len': round(sd, 3),
            'max_len': max(lens), 'count_over_666': n_over, 'examples_over_666': over,
            'gauss_p_over_666': p_tail, 'median_sign_us': med_sign / 1000.0,
            'gauss_grind_seconds_one_core': grind_s,
        },
        'z3': zl,
        'demands': {
            'RT-TD1a': 'Each Falcon check must have exactly one accepted encoding: padded 666 B only (trimming as lossless transport, T2520/T2523 scope) OR canonical trimmed only (len == 41 + decoded bytes, pad bits zero). T2524 trimmed_direct may not be added as a second accepted form.',
            'RT-TD1b': 'If trimmed becomes the consensus form, require len <= 666 (compressed s2 <= 625 B) so variable-signer outputs the padded scheme never emits are rejected.',
            'RT-TD1c': 'Charged weight must not depend on which encoding a relayer chose.'
        },
        'scope': 'One host, liboqs Falcon-512 and Falcon-padded-512 stock verifiers through liboqs-python, synthetic 32-byte digests. Spec-derived Python decoder used only as an oracle. 0 consensus bytes.',
        'veto_effect': 'R6.5 veto stands: physical arm64/apple_m/riscv64 sit-z9-report/1 panels and the FE-1 panel remain open; RT-TD1a/b added as SIT-BIP-0002 encoding blockers for any trimmed-Falcon path.',
        'checks': checks,
        'checks_passed': sum(1 for v in checks.values() if v),
        'checks_total': len(checks),
        'failures': [k for k, v in checks.items() if not v],
        'token': token,
        'runtime_s': round(time.time() - t0, 2),
    }
    print(json.dumps(out, indent=1))
    ok = all(checks.values())
    print(('PASS' if ok else 'FAIL') + ': RT-TD1 | ' + token + ' | dual_pairs=' + str(c['dual_pairs'])
          + ' inflation max=' + str(infl['max']) + ' B median=' + str(infl['median'])
          + ' | stock noncanonical=' + str(stock_noncanonical)
          + ' | var>666: ' + str(n_over) + '/' + str(len(lens))
          + ' | ' + str(out['checks_passed']) + '/' + str(out['checks_total']) + ' checks')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
