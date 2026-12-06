"""Red-Team FN-2: cross-codec ambiguity and silent corruption in 870-byte Falcon-512 key records.

Targets, imported unmodified:
  A = implementation/crypto/falcon_versioned_group_key_record.py    (Turn 1415, selector 6, mixed-radix groups)
  B = implementation/formal/release_falcon_interval_archive_z3.py  (Turn 1424, selector 13, interval coder, native decoder)
  S = stock 897-byte liboqs Falcon-512 public key (0x09 header + 512 x 14-bit coefficients), the baseline.

Questions
 1. Can one record be accepted by both codecs (the FN-1 class of ambiguity)?
 2. If a later profile gave both codecs the same selector, how many records would decode to two different keys?
 3. When a backup is corrupted, how often does each format silently return a different valid key?
    Without the funded-key SHA-256 pin, a restored watch-only wallet would issue receive addresses for a key
    nobody can sign for. With the pin, every such record must be rejected.
 4. Canonicity: does every accepted random record re-encode to itself (so records cannot be malleated)?

Proposed fix FN-2a: append a 4-byte SHA-256(stock key) check (874 B), and issue no address until the full pin or
that check passes.
"""
import hashlib
import importlib.util
import json
import math
import random
import statistics
import sys
import tempfile
import time
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
T0 = time.time()
SCHEME = 'Falcon-padded-512'
KEYS = 6
BIT_TRIALS = 768
BURST_TRIALS = 384
RANDOM_RECORDS = 4096
SYNTH_VECTORS = 256


def log(msg):
    print(f'[rt-fn2 {time.time() - T0:7.2f}s] {msg}', file=sys.stderr, flush=True)


def load(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


A = load('fn2_codec_a', 'implementation/crypto/falcon_versioned_group_key_record.py')
B = load('fn2_codec_b', 'implementation/formal/release_falcon_interval_archive_z3.py')
import oqs  # noqa: E402

Q, N, WIRE, STOCK = 12289, 512, 870, 897
PAYLOAD_BITS = 8 * WIRE - 4
assert A.Q == B.Q == Q and A.N == B.N == N and A.SIZE == B.WIRE == WIRE and B.STOCK == STOCK


def sha(b):
    return hashlib.sha256(b).digest()


def relabel(w, nib):
    return bytes([(nib << 4) | (w[0] & 15)]) + w[1:]


def flip(buf, bit):
    b = bytearray(buf)
    b[bit // 8] ^= 0x80 >> (bit % 8)
    return bytes(b)


def burst(buf, rng, length):
    # Byte 0 (stock header / codec selector) is never touched, so only payload redundancy is compared.
    start = rng.randrange(1, len(buf) - length + 1)
    b = bytearray(buf)
    old = bytes(b[start:start + length])
    new = old
    while new == old:
        new = rng.getrandbits(8 * length).to_bytes(length, 'big')
    b[start:start + length] = new
    return bytes(b)


def dec_a(w):
    try:
        return A.decode(w)
    except ValueError:
        return None


def dec_s(raw):
    try:
        A.stock_digits(raw)
    except ValueError:
        return None
    return raw


def panel(wire, truth, dec, rng, digits_truth):
    pin = sha(truth)
    models = [('single_bit', BIT_TRIALS, lambda: flip(wire, rng.randrange(8, 8 * len(wire)))),
              ('burst_8B', BURST_TRIALS, lambda: burst(wire, rng, 8)),
              ('burst_64B', BURST_TRIALS, lambda: burst(wire, rng, 64))]
    out = {}
    for name, trials, make in models:
        acc_diff = acc_same = pin_rej = chk4_acc = 0
        coeff = []
        for _ in range(trials):
            bad = make()
            assert bad != wire
            got = dec(bad)
            if got is None:
                continue
            if got == truth:
                acc_same += 1
                continue
            acc_diff += 1
            d = sha(got)
            pin_rej += d != pin
            chk4_acc += d[:4] == pin[:4]
            if len(coeff) < 96:
                g = B.stock_digits(got)
                coeff.append(sum(x != y for x, y in zip(g, digits_truth)))
        out[name] = {'trials': trials, 'accepted_wrong_key': acc_diff, 'accepted_same_key': acc_same,
                     'pin_rejects': pin_rej, 'check4_accepts': chk4_acc, 'coeff_changed': coeff}
    return out


def z3_checks():
    res = {}
    n = z3.BitVec('n', 4)
    s = z3.Solver()
    s.add(n == A.SELECTOR, n == B.SELECTOR)
    res['selectors_overlap'] = str(s.check())
    q512, payload = Q ** N, 2 ** PAYLOAD_BITS
    a = z3.Int('a')
    s = z3.Solver()
    s.add(a == q512, a * 100 < 70 * payload)
    res['codec_accept_below_70pct'] = str(s.check())
    s = z3.Solver()
    s.add(a == q512, a * 4 >= 3 * payload)
    res['codec_accept_at_least_75pct'] = str(s.check())
    s = z3.Solver()
    s.add(a == q512, a > payload)
    res['q512_exceeds_payload'] = str(s.check())
    c = z3.Int('c')
    s = z3.Solver()
    s.add(c == q512 * 2 ** 212, c > 16384 ** N)
    res['stock_random_accept_above_2^-212'] = str(s.check())
    d, j = z3.BitVecs('d j', 16)
    one = z3.BitVecVal(1, 16)
    s = z3.Solver()
    s.add(z3.ULT(d, Q), z3.ULT(j, 14), z3.ULT(d ^ (one << j), Q))
    res['stock_single_flip_stays_valid'] = str(s.check())
    return res


Z3_EXPECTED = {'selectors_overlap': 'unsat', 'codec_accept_below_70pct': 'unsat',
               'codec_accept_at_least_75pct': 'unsat', 'q512_exceeds_payload': 'unsat',
               'stock_random_accept_above_2^-212': 'unsat', 'stock_single_flip_stays_valid': 'sat'}


def main():
    failures = []
    rows, _terminal = B.schedule()
    rng = random.Random(0xF2F2)
    exact_log2_codec = N * math.log2(Q) - PAYLOAD_BITS
    exact_log2_stock = N * (math.log2(Q) - 14)
    exact_codec = 2 ** exact_log2_codec
    report = {'target_a': 'implementation/crypto/falcon_versioned_group_key_record.py',
              'target_b': 'implementation/formal/release_falcon_interval_archive_z3.py',
              'a_selector': A.SELECTOR, 'b_selector': B.SELECTOR, 'a_padding_bits': A.PADDING,
              'a_groups': len(A.GROUPS), 'a_max_group': max(A.GROUPS),
              'exact_log2_random_accept': {'codec_870': round(exact_log2_codec, 4), 'stock_897': round(exact_log2_stock, 3)},
              'exact_random_accept_codec_870': round(exact_codec, 5)}
    with tempfile.TemporaryDirectory() as tmp:
        dec_b = B.build_decoder(rows, Path(tmp))
        log('fresh liboqs keys')
        keys = []
        with oqs.Signature(SCHEME) as verifier:
            for i in range(KEYS):
                msg = sha(b'Sitoshi/RT/FN-2/' + bytes([i]))
                with oqs.Signature(SCHEME) as signer:
                    pk = bytes(signer.generate_keypair())
                    sig = signer.sign(msg)
                assert len(pk) == STOCK and verifier.verify(msg, sig, pk)
                keys.append((pk, msg, sig))

            log('1 selector disjointness')
            sel_a, sel_b, cross = set(), set(), 0
            for pk, _, _ in keys:
                digits = B.stock_digits(pk)
                wa, wb = A.encode(pk), B.encode(digits, rows)
                assert dec_a(wa) == pk and dec_b(wb) == pk
                cross += (dec_a(wb) is not None) + (dec_b(wa) is not None)
                for nib in range(16):
                    if dec_a(relabel(wa, nib)) is not None:
                        sel_a.add(nib)
                    if dec_b(relabel(wb, nib)) is not None:
                        sel_b.add(nib)
            report['disjoint'] = {'a_accepts_selectors': sorted(sel_a), 'b_accepts_selectors': sorted(sel_b),
                                  'cross_decodes_as_deployed': cross, 'records_tested': 2 * KEYS}
            if sel_a != {A.SELECTOR} or sel_b != {B.SELECTOR} or cross:
                failures.append('selector_disjointness')

            log('2 shared-selector counterfactual')
            vectors = [B.stock_digits(pk) for pk, _, _ in keys]
            vectors += [[rng.randrange(Q) for _ in range(N)] for _ in range(SYNTH_VECTORS)]
            cf = {'b_record_read_by_a': [0, 0], 'a_record_read_by_b': [0, 0]}
            cf_pin = 0
            for digits in vectors:
                truth = B.standard_key(digits)
                wa, wb = A.encode(truth), B.encode(digits, rows)
                for name, w, dec, nib in (('b_record_read_by_a', wb, dec_a, A.SELECTOR),
                                          ('a_record_read_by_b', wa, dec_b, B.SELECTOR)):
                    got = dec(relabel(w, nib))
                    if got is not None:
                        cf[name][0] += 1
                        if got != truth:
                            cf[name][1] += 1
                            cf_pin += sha(got) != sha(truth)
            report['shared_selector_counterfactual'] = {
                'records': len(vectors),
                **{k: {'accepted': v[0], 'different_key': v[1], 'rate': round(v[0] / len(vectors), 4)} for k, v in cf.items()},
                'pin_rejects': cf_pin}
            if any(v[0] != v[1] for v in cf.values()) or cf_pin != sum(v[1] for v in cf.values()):
                failures.append('counterfactual')

            log('3 random-record acceptance and canonicity')
            acc = {'a': 0, 'b': 0, 'both': 0}
            canon = {'a': 0, 'b': 0}
            for _ in range(RANDOM_RECORDS):
                body = rng.getrandbits(8 * WIRE).to_bytes(WIRE, 'big')
                ra, rb = relabel(body, A.SELECTOR), relabel(body, B.SELECTOR)
                ga, gb = dec_a(ra), dec_b(rb)
                if ga is not None:
                    acc['a'] += 1
                    canon['a'] += A.encode(ga) == ra
                if gb is not None:
                    acc['b'] += 1
                    canon['b'] += B.encode(B.stock_digits(gb), rows) == rb
                if ga is not None and gb is not None:
                    acc['both'] += 1
            rate_a, rate_b = acc['a'] / RANDOM_RECORDS, acc['b'] / RANDOM_RECORDS
            report['random_records'] = {'samples': RANDOM_RECORDS, 'a_accept_rate': round(rate_a, 4),
                                        'b_accept_rate': round(rate_b, 4), 'both_accept_rate': round(acc['both'] / RANDOM_RECORDS, 4),
                                        'a_canonical': f"{canon['a']}/{acc['a']}", 'b_canonical': f"{canon['b']}/{acc['b']}"}
            if canon['a'] != acc['a'] or canon['b'] != acc['b']:
                failures.append('canonicity')
            if abs(rate_a - exact_codec) > 0.05 or abs(rate_b - exact_codec) > 0.05:
                failures.append('random_accept_rate')

            log('4 corruption panels')
            codecs = ('stock_897', 'a_870_groups', 'b_870_interval')
            totals = {c: {} for c in codecs}
            for idx, (pk, _, _) in enumerate(keys):
                digits = B.stock_digits(pk)
                for codec, wire, dec in (('stock_897', pk, dec_s), ('a_870_groups', A.encode(pk), dec_a),
                                         ('b_870_interval', B.encode(digits, rows), dec_b)):
                    st = panel(wire, pk, dec, rng, digits)
                    for model, v in st.items():
                        t = totals[codec].setdefault(model, {'trials': 0, 'accepted_wrong_key': 0, 'accepted_same_key': 0,
                                                             'pin_rejects': 0, 'check4_accepts': 0, 'coeff_changed': []})
                        for k in ('trials', 'accepted_wrong_key', 'accepted_same_key', 'pin_rejects', 'check4_accepts'):
                            t[k] += v[k]
                        t['coeff_changed'] += v['coeff_changed']
                log(f'   key {idx} done')
            corruption = {}
            for codec in codecs:
                corruption[codec] = {}
                for model, t in totals[codec].items():
                    if t['accepted_same_key'] or t['pin_rejects'] != t['accepted_wrong_key'] or t['check4_accepts']:
                        failures.append(f'corruption_{codec}_{model}')
                    corruption[codec][model] = {
                        'trials': t['trials'], 'silent_wrong_key_unpinned': t['accepted_wrong_key'],
                        'silent_wrong_key_rate_unpinned': round(t['accepted_wrong_key'] / t['trials'], 4),
                        'wrong_key_with_32B_pin': t['accepted_wrong_key'] - t['pin_rejects'],
                        'wrong_key_with_4B_check': t['check4_accepts'],
                        'median_coefficients_changed': statistics.median(t['coeff_changed']) if t['coeff_changed'] else None}
            report['corruption'] = corruption

            log('5 live footgun: restored key cannot verify the owner signature')
            pk, msg, sig = keys[0]
            demo = {}
            for codec, wire, dec in (('a_870_groups', A.encode(pk), dec_a),
                                     ('b_870_interval', B.encode(B.stock_digits(pk), rows), dec_b)):
                found = None
                for bit in range(8 * WIRE - 1, 7, -1):
                    got = dec(flip(wire, bit))
                    if got is not None and got != pk:
                        found = (bit, got)
                        break
                assert found is not None
                bit, got = found
                ok = bool(verifier.verify(msg, sig, got))
                demo[codec] = {'flipped_bit': bit, 'true_key_digest': sha(pk).hex()[:16],
                               'restored_key_digest': sha(got).hex()[:16],
                               'owner_signature_verifies_under_restored_key': ok,
                               'pin_rejects': sha(got) != sha(pk)}
                if ok or not demo[codec]['pin_rejects']:
                    failures.append(f'demo_{codec}')
                if codec == 'a_870_groups':
                    A.must_reject(A.restore, flip(wire, bit), sha(pk))
            report['live_footgun'] = demo

    log('6 z3')
    z = z3_checks()
    report['z3'], report['z3_expected'] = z, Z3_EXPECTED
    if z != Z3_EXPECTED:
        failures.append('z3')

    report['bytes'] = {'stock_key': STOCK, 'codec_record': WIRE, 'record_plus_32B_pin': WIRE + 32,
                       'fn2a_record_plus_4B_check': WIRE + 4, 'fn2a_saving_vs_stock': STOCK - (WIRE + 4)}
    sb = report['corruption']['b_870_interval']['single_bit']['silent_wrong_key_rate_unpinned']
    sa = report['corruption']['a_870_groups']['single_bit']['silent_wrong_key_rate_unpinned']
    ss = report['corruption']['stock_897']['single_bit']['silent_wrong_key_rate_unpinned']
    b64 = {c: report['corruption'][c]['burst_64B']['silent_wrong_key_rate_unpinned'] for c in codecs}
    report['verdict'] = (
        f'FN-2: selectors {A.SELECTOR} and {B.SELECTOR} are disjoint (Z3 unsat, 0 cross-decodes), so FN-1 ambiguity is closed '
        f'only while the selectors stay distinct; a shared selector would decode '
        f"{report['shared_selector_counterfactual']['b_record_read_by_a']['rate']:.1%}/{report['shared_selector_counterfactual']['a_record_read_by_b']['rate']:.1%} "
        f'of records to a second key. Both 870-byte codecs accept 2^{exact_log2_codec:.3f} = {exact_codec:.1%} of random payloads '
        f'(stock 897 B: 2^{exact_log2_stock:.1f}). Unpinned silent wrong-key rate: single bit S/A/B = {ss:.3f}/{sa:.3f}/{sb:.3f}; '
        f"64-byte burst S/A/B = {b64['stock_897']:.4f}/{b64['a_870_groups']:.4f}/{b64['b_870_interval']:.4f}. "
        'The 32-byte pin and the FN-2a 4-byte check rejected every wrong key. FN-2a: 874-byte record, issue no address before the pin or the check passes.')
    report['runtime_s'] = round(time.time() - T0, 3)
    report['weight_units'] = 0
    report['scope'] = ('Wallet backup records only; consensus bytes unchanged. Imports Turn 1415 and Turn 1424 codecs unmodified; '
                       'fresh liboqs Falcon-padded-512 keys; accidental corruption models (bit flip, 8 B and 64 B random bursts, '
                       'byte 0 untouched). Adversarial tampering still requires the full 32-byte pin.')
    report['status'] = 'FAIL' if failures else 'PASS'
    report['failures'] = failures
    print(json.dumps(report, indent=1, sort_keys=True))
    if failures:
        print('FAIL: ' + ', '.join(failures))
        sys.exit(1)
    print('PASS: ' + report['verdict'])


if __name__ == '__main__':
    main()
