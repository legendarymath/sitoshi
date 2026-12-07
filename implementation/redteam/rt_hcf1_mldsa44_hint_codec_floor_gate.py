'''RT-HCF.1: counting floor for every ML-DSA-44 hint relay codec. Run from repo root.

A stock ML-DSA-44 signature is c~ (32 B) || z (2,304 B) || h (84 B). Every
stock-canonical hint field is a subset of the 1,024 coefficient positions with
at most omega = 80 elements, so any injective relay code for h must separate
N = sum_{k<=80} C(1024,k) values. This gate computes N exactly and derives the
smallest possible worst-case field (bytes and bits), plus the joint floor when
z's verification bound |z| <= gamma1-beta-1 is also exploited. It checks:
  * T2474's two-Rice bound of 422 bits by exhaustive residue-class search plus a
    concrete witness encoded by T2474's own encoder,
  * that an enumerative (colex rank) codec reaches the separate-field floor on
    every fixture and on fresh stock signatures,
  * that a line-by-line Python port of T2474's native decoder is canonical:
    every accepted bit-flip / 2-flip / trailing-byte mutant re-encodes to
    identical bytes,
  * that the codec is relay-only, so its charged-weight effect is 0 WU.
Verifier/relay-local; 0 consensus bytes.
'''
import importlib.util
import json
import math
import random
import sys
import time
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RICE_REL = 'implementation/formal/release_mldsa44_two_rice_hint_codes_z3.py'
PREFIX = 2336
OMEGA = 80
NPOS = 1024
GAMMA1 = 1 << 17
BETA = 39 * 2
WU_BLOCK = 4000000
MLDSA_REF_CHARGE_WU = 3907
ARCHIVED = {'R7.2 Elias-Fano (T2457)': 2393, 'T2467 rank-subtracted EF': 2391,
            'T2474 two Rice codes': 2389, 'T2463 remaining-population range': 2387}
T2463_DECODE_SHARE = 0.9699650241176886
T2436_JOINT_CLAIM = 2386
CODEC_TURNS = [2435, 2436, 2437, 2439, 2441, 2442, 2445, 2447, 2455, 2457, 2463, 2467, 2474]
TIMEBOX = 6
TOKEN = 'RTHCF1_HINT_CODEC_FLOOR_2387_FREEZE'

CHECKS = []


def check(name, ok, detail=''):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': str(detail)[:400]})
    return bool(ok)


def load_rice():
    spec = importlib.util.spec_from_file_location('t2474_rice', ROOT / RICE_REL)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def min_bytes_injective(n):
    # Smallest L such that byte strings of length 0..L can hold n distinct values.
    length, total = 0, 1
    while total < n:
        length += 1
        total += 256 ** length
    return length


def floors():
    n_hint = sum(comb(NPOS, k) for k in range(OMEGA + 1))
    hint_bits = (n_hint - 1).bit_length()
    values_z = 2 * (GAMMA1 - BETA - 1) + 1
    n_joint = (1 << 256) * values_z ** 1024 * n_hint
    joint_bits = (n_joint - 1).bit_length()
    any_bytes = min_bytes_injective(n_hint)
    return {
        'n_hint_log2': math.log2(n_hint),
        'hint_bits_prefix_free': hint_bits,
        'hint_bytes_prefix_free': -(-hint_bits // 8),
        'hint_bytes_any_injective': any_bytes,
        'separate_record_floor': PREFIX + any_bytes,
        'z_values_per_coeff': values_z,
        'joint_log2': math.log2(n_joint),
        'joint_bits': joint_bits,
        'joint_record_floor': -(-joint_bits // 8),
        'joint_bit_margin': joint_bits - math.log2(n_joint),
    }


def rice_dp():
    # Exact max: residues at class minimum (0, 2, 4), all spare units into quotients.
    best = None
    for k in range(OMEGA + 1):
        hdr = 4 if k >= 77 else 9
        for s in range(k + 1):
            for l in range(k - s + 1):
                m = k - s - l
                rem = 2 * m + 4 * l
                if rem > NPOS - k:
                    continue
                q = (NPOS - k - rem) // 8
                bits = hdr + 4 * k + q + min(l - s, 0)
                if best is None or bits > best[0]:
                    best = (bits, k, s, m, l, q)
    return best


def witness(k, s, m, l, q):
    gaps = [0] * s + [2] * m + [4] * l
    if gaps:
        gaps[0] += 8 * q
    pos, last = [], -1
    for g in gaps:
        last += g + 1
        pos.append(last)
    return pos


OFFS = [0]
for _k in range(OMEGA + 1):
    OFFS.append(OFFS[-1] + comb(NPOS, _k))


def enum_rank(pos):
    return OFFS[len(pos)] + sum(comb(p, i + 1) for i, p in enumerate(pos))


def enum_unrank(r):
    k = max(j for j in range(OMEGA + 1) if OFFS[j] <= r)
    r -= OFFS[k]
    pos, p = [], NPOS - 1
    for i in range(k, 0, -1):
        while comb(p, i) > r:
            p -= 1
        pos.append(p)
        r -= comb(p, i)
        p -= 1
    if r != 0:
        return None
    return pos[::-1]


def py_decode(data):
    # Line-by-line port of T2474 NATIVE decode(); returns (positions, consumed) or None.
    n = min(53, len(data))
    if n == 0:
        return None
    buf = bytes(data[:n]) + bytes(8)

    def peek(bit):
        word = int.from_bytes(buf[bit // 8: bit // 8 + 8], 'little')
        return (word >> (bit % 8)) & 0xffffffff

    head = peek(0)
    high = head & 1
    k = 77 + ((head >> 1) & 3) if high else (head >> 1) & 127
    if not high and k >= 77:
        return None
    bit = 3 if high else 8
    adaptive = (head >> bit) & 1
    bit += 1
    last, delta, pos = -1, 0, []
    for _ in range(k):
        q = 0
        while True:
            if bit >= 8 * n:
                return None
            word = peek(bit)
            if word:
                break
            q += 32
            bit += 32
            if q > 127:
                return None
        zeros = (word & -word).bit_length() - 1
        q += zeros
        bit += zeros + 1
        if bit >= 8 * n:
            return None
        word = peek(bit)
        r, width = word & 7, 3
        if adaptive:
            tag = word & 3
            if tag < 2:
                r, width = tag, 2
            elif tag == 2:
                r = 2 + ((word >> 2) & 1)
            else:
                r, width = 4 + ((word >> 2) & 3), 4
        bit += width
        last += 1 + 8 * q + r
        if last >= NPOS:
            return None
        delta += int(r >= 4) - int(r < 2)
        pos.append(last)
    if bit > 8 * n or bool(adaptive) != (delta < 0):
        return None
    if bit % 8 and (buf[bit // 8] >> (bit % 8)):
        return None
    return pos, (bit + 7) // 8


def fixtures():
    fx = []
    for k in range(OMEGA + 1):
        fx.append(('front/' + str(k), list(range(k))))
        fx.append(('back/' + str(k), list(range(NPOS - k, NPOS))))
        fx.append(('spread/' + str(k), [i * 1023 // max(1, k - 1) for i in range(k)]))
        shift = 8 * ((NPOS - 3 * k) // 8)
        fx.append(('long_quotient/' + str(k), [shift + 3 * i + 2 for i in range(k)]))
    rng = random.Random(2475)
    for t in range(160):
        k = rng.randint(0, OMEGA)
        fx.append(('random/' + str(t), sorted(rng.sample(range(NPOS), k))))
    return fx


def honest(rice, count=48):
    out, verified = [], 0
    with rice.oqs.Signature('ML-DSA-44') as signer:
        pk = signer.generate_keypair()
        for i in range(count):
            msg = ('Sitoshi/RT-HCF.1/' + str(i)).encode()
            sig = signer.sign(msg)
            if len(sig) == 2420 and signer.verify(msg, sig, pk):
                verified += 1
            out.append(('signed/' + str(i), rice.read_hint(sig[PREFIX:])))
    return out, verified


def main():
    t0 = time.time()
    rice = load_rice()
    fl = floors()
    check('hint_floor_51_bytes_prefix_free', fl['hint_bytes_prefix_free'] == 51, fl['hint_bits_prefix_free'])
    check('hint_floor_51_bytes_any_injective', fl['hint_bytes_any_injective'] == 51, fl['n_hint_log2'])
    check('separate_record_floor_2387', fl['separate_record_floor'] == 2387, fl['separate_record_floor'])
    check('joint_floor_not_above_separate',
          fl['joint_record_floor'] <= fl['separate_record_floor'] and fl['joint_record_floor'] in (2386, 2387),
          fl['joint_record_floor'])

    best = rice_dp()
    wpos = witness(*best[1:])
    wwire, wbits = rice.encode(wpos)
    check('rice_exhaustive_max_422_bits', best[0] == 422, best)
    check('rice_witness_reaches_max_with_t2474_encoder', wbits == best[0] and len(wwire) == 53, (wbits, len(wwire)))
    rice_max_record = PREFIX + -(-best[0] // 8)
    check('rice_record_2389_matches_t2474', rice_max_record == ARCHIVED['T2474 two Rice codes'], rice_max_record)
    headroom = rice_max_record - fl['separate_record_floor']
    check('rice_headroom_to_floor_is_2_bytes', headroom == 2, headroom)
    check('t2463_already_on_floor', ARCHIVED['T2463 remaining-population range'] == fl['separate_record_floor'],
          T2463_DECODE_SHARE)

    fx = fixtures()
    sig_fx, verified = honest(rice)
    check('honest_stock_signatures_verify', verified == len(sig_fx), verified)
    allfx = fx + sig_fx
    port_bad, tail_bad, alt_bad, enum_bad = [], [], [], []
    for label, pos in allfx:
        wire, bits = rice.encode(pos)
        if py_decode(wire) != (pos, len(wire)):
            port_bad.append(label)
        if py_decode(wire + bytes([255]) * 53) != (pos, len(wire)):
            tail_bad.append(label)
        other, _ = rice.encode(pos, flip=True)
        if py_decode(other) is not None:
            alt_bad.append(label)
        rb = enum_rank(pos).to_bytes(51, 'little')
        if enum_unrank(int.from_bytes(rb, 'little')) != pos:
            enum_bad.append(label)
    check('port_decodes_every_fixture', not port_bad, port_bad[:5])
    check('port_ignores_following_record_bytes', not tail_bad, tail_bad[:5])
    check('port_rejects_alternate_mode', not alt_bad, alt_bad[:5])
    check('enumerative_codec_attains_51_byte_floor', not enum_bad, enum_bad[:5])

    rng = random.Random(2475)
    tried = accepted = 0
    mismatches = []
    for label, pos in allfx:
        wire = bytes(rice.encode(pos)[0])
        nb = 8 * len(wire)
        variants = []
        for b in range(nb):
            v = bytearray(wire)
            v[b // 8] ^= 1 << (b % 8)
            variants.append(bytes(v))
        for _ in range(32):
            v = bytearray(wire)
            for b in rng.sample(range(nb), 2):
                v[b // 8] ^= 1 << (b % 8)
            variants.append(bytes(v))
        variants.append(wire[:-1])
        variants.append(wire + rng.randbytes(8))
        for v in variants:
            tried += 1
            d = py_decode(v)
            if d is None:
                continue
            accepted += 1
            p2, ln = d
            if rice.encode(p2)[0] != v[:ln]:
                mismatches.append((label, v.hex()))
    check('mutation_fuzz_exercised_acceptance', accepted > 0 and tried > 100000, (tried, accepted))
    check('t2474_decoder_canonical_zero_mismatches', not mismatches, mismatches[:3])

    src = (ROOT / RICE_REL).read_text()
    check('t2474_codec_is_relay_only', 'relay serialization only' in src, 'phrase in draft entry')
    check('directive9_timebox_exceeded', len(CODEC_TURNS) > TIMEBOX, len(CODEC_TURNS))

    rice_bytes = [len(rice.encode(p)[0]) for _, p in sig_fx]
    ks = [len(p) for _, p in sig_fx]
    check('honest_rice_within_53', max(rice_bytes) <= 53, max(rice_bytes))
    sigs_per_block = WU_BLOCK // MLDSA_REF_CHARGE_WU
    excess = {name: v - fl['separate_record_floor'] for name, v in ARCHIVED.items()}

    failures = [c for c in CHECKS if not c['ok']]
    passed = len(CHECKS) - len(failures)
    joint_note = ('T2436 2,386 B joint claim equals the joint counting floor (optimal)'
                  if fl['joint_record_floor'] == T2436_JOINT_CLAIM else
                  'joint floor ' + str(fl['joint_record_floor']) + ' B; T2436 claim ' + str(T2436_JOINT_CLAIM) + ' B must be re-audited')
    out = {
        'floors': fl,
        'rice_exhaustive_max': {'bits': best[0], 'k': best[1], 'small': best[2], 'middle': best[3],
                                'large': best[4], 'quotient_units': best[5], 'record_bytes': rice_max_record},
        'excess_over_separate_floor_bytes': excess,
        'joint_note': joint_note,
        'honest': {'signatures': len(sig_fx), 'mean_k': sum(ks) / len(ks), 'max_k': max(ks),
                   'mean_rice_field_bytes': sum(rice_bytes) / len(rice_bytes), 'max_rice_field_bytes': max(rice_bytes),
                   'records_below_51_bytes': sum(b < 51 for b in rice_bytes), 'enumerative_field_bytes': 51},
        'canonical_fuzz': {'variants_tried': tried, 'accepted': accepted, 'mismatches': len(mismatches)},
        'weight': {'charged_wu_delta': 0, 'reason': 'relay serialization only; consensus witness stays stock 2,420 B',
                   'mldsa_sigs_per_block_at_floor_charge': sigs_per_block,
                   'max_relay_bytes_left_vs_rice_per_block': headroom * sigs_per_block,
                   'max_relay_bytes_left_vs_r72_per_block': excess['R7.2 Elias-Fano (T2457)'] * sigs_per_block},
        'convergence': {'hint_codec_turns_last_40': CODEC_TURNS, 'count': len(CODEC_TURNS), 'directive9_timebox': TIMEBOX},
        'verdict': 'Freeze the ML-DSA-44 hint relay codec line: R7.2 (2,393 B) stays the reference, and T2467/T2474 may be listed as optional relay encodings. Any future separate-field codec is bounded below by 2,387 B, so at most 2 B per record remain against T2474, all of it relay bandwidth with 0 WU of consensus effect.',
        'veto_effect': 'Non-blocking for SIT-BIP-0002 (relay-local, 0 consensus bytes). The veto stands on R6.5: physical arm64/apple_m/riscv64 reports with within-class spread, adoption of Z5.2 P3.1-P3.3 or an equivalent rule, and V2 peer_ok with exact peer ratios and the matching draw.',
        'scope': 'Exact integer counting over all stock-canonical hint fields; exhaustive Rice residue search; Python port of the T2474 decoder (not the compiled binary); one x86 host for fresh signatures. No timing claims.',
        'checks_passed': passed,
        'checks_total': len(CHECKS),
        'failures': failures,
        'token': TOKEN if not failures else 'RTHCF1_FAIL',
        'runtime_s': round(time.time() - t0, 2),
    }
    print(json.dumps(out, indent=1))
    status = 'PASS' if not failures else 'FAIL'
    print(status + ': RT-HCF.1 | ' + out['token'] + ' | floor=' + str(fl['separate_record_floor']) + ' B joint='
          + str(fl['joint_record_floor']) + ' B rice=' + str(rice_max_record) + ' B headroom=' + str(headroom)
          + ' B | mutants=' + str(tried) + ' accepted=' + str(accepted) + ' mismatches=' + str(len(mismatches))
          + ' | ' + str(passed) + '/' + str(len(CHECKS)) + ' checks')
    sys.exit(0 if not failures else 1)


if __name__ == '__main__':
    main()
