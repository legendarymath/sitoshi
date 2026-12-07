"""Measure the signer/transport tradeoff for one offline payment approval.

The input is a synthetic Bitcoin transaction plus the ordered spent outputs.
The approval digest and fixed-size report format are research fixtures. No
Bitcoin signature opcode, USB polling rate or device timing is assumed.
"""
import hashlib
import itertools
import json
import os
import platform
import statistics
import struct
import time
import warnings

import oqs


REPORT_BYTES = 64
PAYLOAD_BYTES = REPORT_BYTES - 2
INPUTS = 64
ROUNDS = 16
PROFILES = ('slh_s', 'slh_f', 'ml44', 'falcon')
PROFILE_ID = {name: i + 1 for i, name in enumerate(PROFILES)}
# Only pure SLH-DSA aliases are accepted. A prehash or historical SPHINCS+
# mechanism would change the measured operation.
ALIASES = {
    'slh_s': {'slhdsasha2128s', 'slhdsapuresha2128s', 'slhdsasha2128spure'},
    'slh_f': {'slhdsasha2128f', 'slhdsapuresha2128f', 'slhdsasha2128fpure'},
    'ml44': {'mldsa44'},
    'falcon': {'falconpadded512'},
}


def mechanism(profile):
    def normalized(name):
        return ''.join(c for c in name.lower() if c.isalnum())
    matches = sorted(name for name in oqs.get_enabled_sig_mechanisms()
                     if normalized(name) in ALIASES[profile])
    if len(matches) != 1:
        raise RuntimeError(f'Expected one enabled {profile} mechanism, found {matches}')
    return matches[0]


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    if n <= 65535 and n >= 253:
        return b'\xfd' + struct.pack('<H', n)
    raise ValueError('length outside fixture range')


def field(data):
    return compact(len(data)) + data


def h(data):
    return hashlib.sha256(data).digest()


def payment_digest(trial):
    """Commit the complete unsigned transaction and every input amount/script."""
    inputs = bytearray()
    prevouts = bytearray()
    for i in range(INPUTS):
        label = struct.pack('<II', trial, i)
        inputs.extend(h(b'outpoint' + label) + struct.pack('<I', 0) + b'\x00' + struct.pack('<I', 0xfffffffd))
        script = b'\x51\x20' + h(b'funding' + label)
        prevouts.extend(struct.pack('<Q', 100000) + field(script))
    output_script = b'\x51\x20' + h(b'recipient' + struct.pack('<I', trial))
    output = struct.pack('<Q', INPUTS * 100000 - 1000) + field(output_script)
    tx = struct.pack('<I', 2) + compact(INPUTS) + inputs + b'\x01' + output + struct.pack('<I', 0)
    tag = h(b'Sitoshi/lab/offline-approval/v1')
    return h(tag + tag + field(tx) + compact(INPUTS) + prevouts)


def encode_reply(profile, public, signature, disclose):
    # The receiver already knows the enrolled profile and key. In disclosure
    # mode the returned public key must match that enrollment byte for byte.
    header = bytes([1, PROFILE_ID[profile], int(disclose)])
    body = header + (field(public) if disclose else b'') + field(signature)
    payload = field(body)
    reports = []
    for seq, offset in enumerate(range(0, len(payload), PAYLOAD_BYTES)):
        part = payload[offset:offset + PAYLOAD_BYTES]
        reports.append(struct.pack('<H', seq) + part.ljust(PAYLOAD_BYTES, b'\x00'))
    return reports, len(payload)


def decode_reply(profile, public, sig_size, disclose, reports):
    header = bytes([1, PROFILE_ID[profile], int(disclose)])
    expected_prefix = header + (field(public) if disclose else b'') + compact(sig_size)
    body_size = len(expected_prefix) + sig_size
    prefix = compact(body_size) + expected_prefix
    size = len(prefix) + sig_size
    count = (size + PAYLOAD_BYTES - 1) // PAYLOAD_BYTES
    if len(reports) != count:
        raise ValueError('wrong report count')
    payload = bytearray()
    for seq, report in enumerate(reports):
        if len(report) != REPORT_BYTES or struct.unpack_from('<H', report)[0] != seq:
            raise ValueError('invalid report framing')
        payload.extend(report[2:])
    if payload[:len(prefix)] != prefix or any(payload[size:]):
        raise ValueError('invalid envelope, enrollment or padding')
    return bytes(payload[len(prefix):size])


def timed(fn, *args):
    start = time.perf_counter_ns()
    result = fn(*args)
    return result, time.perf_counter_ns() - start


def rejection_check(profile, public, size, reports):
    for invalid in (reports[:-1], [reports[1], reports[0], *reports[2:]]):
        try:
            decode_reply(profile, public, size, True, invalid)
        except ValueError:
            continue
        raise AssertionError('incomplete or reordered disclosure reply accepted')


def crossover(rows, disclose):
    # Compare paired host times for the same request. The link adds one
    # unknown service interval for each complete report, with no overlap.
    mode = 'disclosed' if disclose else 'enrolled'
    saved_host_ns = []
    extra_reports = set()
    for row in rows:
        small = row['slh_s'][mode]
        fast = row['slh_f'][mode]
        saved_host_ns.append(small['host_ns'] - fast['host_ns'])
        extra_reports.add(fast['reports'] - small['reports'])
    if len(extra_reports) != 1 or min(extra_reports) <= 0:
        raise AssertionError('unexpected SLH report widths')
    delta = extra_reports.pop()
    med = statistics.median(saved_host_ns)
    return {'extra_reports_128f': delta, 'paired_host_ns_saved_by_128f': saved_host_ns,
            'median_host_ns_saved_by_128f': med,
            'positive_host_savings_pairs': sum(v > 0 for v in saved_host_ns),
            'break_even_us_per_additional_report': med / (1000 * delta) if med > 0 else None,
            'interpretation': ('128f wins below the crossover in the serial median model' if med > 0
                               else '128f has no positive-delay crossover in the serial median model')}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    assert os.sched_getaffinity(0) == {cpu}
    names = {p: mechanism(p) for p in PROFILES}
    assert len(set(names.values())) == len(PROFILES)
    rows = []
    metadata = {}
    from contextlib import ExitStack
    with ExitStack() as contexts:
        signers = {p: contexts.enter_context(oqs.Signature(names[p])) for p in PROFILES}
        verifiers = {p: contexts.enter_context(oqs.Signature(names[p])) for p in PROFILES}
        keys = {p: signers[p].generate_keypair() for p in PROFILES}
        warm = payment_digest(0)
        for p in PROFILES:
            signature = signers[p].sign(warm)
            assert verifiers[p].verify(warm, signature, keys[p])
            assert not verifiers[p].verify(payment_digest(1), signature, keys[p])
            size = len(signature)
            metadata[p] = {'mechanism': names[p], 'public_B': len(keys[p]), 'signature_B': size}
            for disclose in (False, True):
                reports, _ = encode_reply(p, keys[p], signature, disclose)
                assert decode_reply(p, keys[p], size, disclose, reports) == signature
                if disclose:
                    rejection_check(p, keys[p], size, reports)
        # Balanced four-treatment order. Each profile appears equally often
        # in each position and follows each other profile equally often.
        base = (0, 1, 3, 2)
        orders = [tuple(PROFILES[(j + shift) % 4] for j in base) for shift in range(4)]
        for trial in range(ROUNDS):
            digest = payment_digest(trial + 1)
            row = {}
            for p in orders[trial % len(orders)]:
                signature, sign_ns = timed(signers[p].sign, digest)
                size = metadata[p]['signature_B']
                assert len(signature) == size
                sample = {'sign_ns': sign_ns}
                for disclose in ((False, True) if (trial // 4) % 2 == 0 else (True, False)):
                    (reports, payload_B), pack_ns = timed(encode_reply, p, keys[p], signature, disclose)
                    recovered, unpack_ns = timed(decode_reply, p, keys[p], size, disclose, reports)
                    ok, verify_ns = timed(verifiers[p].verify, digest, recovered, keys[p])
                    assert ok and recovered == signature
                    sample['disclosed' if disclose else 'enrolled'] = {
                        'payload_B': payload_B, 'reports': len(reports), 'report_B': len(reports) * REPORT_BYTES,
                        'pack_ns': pack_ns, 'unpack_ns': unpack_ns, 'verify_ns': verify_ns,
                        'host_ns': sign_ns + pack_ns + unpack_ns + verify_ns}
                row[p] = sample
            rows.append(row)
    summary = {}
    for p, mode in itertools.product(PROFILES, ('enrolled', 'disclosed')):
        cells = [row[p][mode] for row in rows]
        widths = {(v['payload_B'], v['reports'], v['report_B']) for v in cells}
        assert len(widths) == 1
        payload_B, reports, report_B = widths.pop()
        summary.setdefault(p, {})[mode] = {
            'payload_B': payload_B, 'reports': reports, 'report_B': report_B,
            'median_sign_ns': statistics.median(row[p]['sign_ns'] for row in rows),
            **{'median_' + col: statistics.median(v[col] for v in cells)
               for col in ('pack_ns', 'unpack_ns', 'verify_ns', 'host_ns')}}
    version = getattr(oqs, 'oqs_version', None)
    print(json.dumps({'status': 'passed', 'schema': 'sitoshi-wallet-approval-link/1',
                      'cpu': cpu, 'machine': platform.machine(), 'liboqs': version() if callable(version) else None,
                      'requests_per_profile': ROUNDS, 'inputs_per_request': INPUTS,
                      'profiles': metadata, 'summary': summary,
                      'slh_paired_crossover': {mode: crossover(rows, mode == 'disclosed')
                                               for mode in ('enrolled', 'disclosed')},
                      'scope': 'One warm pinned Linux host. Each scheme signs the same lab payment digest. Host time covers one signature, packing, unpacking and independent verification. Key generation, digest preparation, request upload, user interaction and physical I/O are excluded. The service-time crossover assumes sequential equal-cost reports. These bytes describe the wallet link.'}))


if __name__ == '__main__':
    main()
