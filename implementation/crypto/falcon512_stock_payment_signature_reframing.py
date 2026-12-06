import argparse
import hashlib
import json
import platform
import statistics
from collections import Counter
from contextlib import ExitStack
from pathlib import Path

import oqs


VARIABLE = 'Falcon-512'
PADDED = 'Falcon-padded-512'
SCHEMES = (VARIABLE, PADDED)
FIELD_BYTES = 666
KEYS_PER_SCHEME = 16
PAYMENTS_PER_KEY = 16
DOMAIN = b'Sitoshi/Falcon512/payment-reframing/v1\x00'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def payment(scheme, key_index, payment_index):
    coordinates = bytes((SCHEMES.index(scheme), key_index, payment_index))
    return hashlib.sha256(DOMAIN + coordinates).digest()


def reframe_verified(signature, target):
    # Precondition: the source verifier accepted this signature for the payment.
    # The last coefficient ends in a unary stop bit. Its last byte is nonzero,
    # even when zero alignment bits follow it. Only whole padding bytes follow.
    shortest = signature.rstrip(b'\x00')
    if target == VARIABLE:
        return shortest
    require(target == PADDED, 'unknown destination format')
    if len(shortest) > FIELD_BYTES:
        return None
    return shortest.ljust(FIELD_BYTES, b'\x00')


def parsed_end(signature):
    # Independent length oracle: consume the sign/low-7 field and the unary
    # high part of each coefficient, starting after the header and nonce.
    require(len(signature) >= 41 and signature[0] == 0x39, 'unexpected Falcon header')
    pos = 41 * 8
    limit = len(signature) * 8

    def read_bit():
        nonlocal pos
        require(pos < limit, 'incomplete coefficient')
        value = (signature[pos // 8] >> (7 - pos % 8)) & 1
        pos += 1
        return value

    for _ in range(512):
        sign = read_bit()
        low = 0
        for _ in range(7):
            low = (low << 1) | read_bit()
        high = 0
        while read_bit() == 0:
            high += 1
            require(high <= 15, 'coefficient exceeds 2047')
        require(not (sign and high == 0 and low == 0), 'negative zero')
    end = (pos + 7) // 8
    while pos % 8:
        require(read_bit() == 0, 'nonzero alignment bit')
    require(not any(signature[end:]), 'nonzero trailing byte')
    return end


def enroll():
    rows = []
    for scheme in SCHEMES:
        for key_index in range(KEYS_PER_SCHEME):
            with oqs.Signature(scheme) as signer:
                pk = bytes(signer.generate_keypair())
                signatures = [bytes(signer.sign(payment(scheme, key_index, j))).hex()
                              for j in range(PAYMENTS_PER_KEY)]
            rows.append({'scheme': scheme, 'index': key_index,
                         'pk': pk.hex(), 'signatures': signatures})
    return rows


def check(rows):
    expected = {(s, k) for s in SCHEMES for k in range(KEYS_PER_SCHEME)}
    require(len(rows) == len(expected), 'unexpected corpus size')
    require({(r['scheme'], r['index']) for r in rows} == expected, 'key coordinates differ')
    require(len({bytes.fromhex(r['pk']) for r in rows}) == len(rows), 'duplicate public key')
    counts = {s: Counter() for s in SCHEMES}
    lengths = {s: [] for s in SCHEMES}
    first_gap = {}
    with ExitStack() as stack:
        verifiers = {s: stack.enter_context(oqs.Signature(s)) for s in SCHEMES}
        require(verifiers[PADDED].details['length_signature'] == FIELD_BYTES,
                'loaded padded mechanism has a different signature size')
        for row in rows:
            source = row['scheme']
            target = PADDED if source == VARIABLE else VARIABLE
            index = row['index']
            pk = bytes.fromhex(row['pk'])
            require(len(pk) == 897, 'unexpected receiving-key size')
            require(len(row['signatures']) == PAYMENTS_PER_KEY, 'incomplete payment group')
            tally = counts[source]
            for j, encoded in enumerate(row['signatures']):
                sig = bytes.fromhex(encoded)
                digest = payment(source, index, j)
                require(verifiers[source].verify(digest, sig, pk), 'source payment failed')
                if source == PADDED:
                    require(len(sig) == FIELD_BYTES, 'padded source width changed')
                end = parsed_end(sig)
                shortest = reframe_verified(sig, VARIABLE)
                require(shortest == sig[:end], 'adapter disagrees with coefficient parser')
                lengths[source].append(end)
                tally['source_verified'] += 1
                bucket = 'shorter' if end < FIELD_BYTES else 'oversize' if end > FIELD_BYTES else 'exact_fit'
                tally[bucket] += 1
                converted = reframe_verified(sig, target)
                if converted is None:
                    require(target == PADDED and end > FIELD_BYTES, 'incorrect refusal')
                    tally['needs_another_signature_for_padded_field'] += 1
                    continue
                if target == PADDED:
                    require(len(converted) == FIELD_BYTES, 'incorrect destination width')
                require(parsed_end(converted) == end and converted[:end] == sig[:end],
                        'conversion changed signed coefficients, header or nonce')
                if not verifiers[target].verify(digest, converted, pk):
                    tally['destination_rejected'] += 1
                    first_gap.setdefault(source, {'key_index': index, 'payment_index': j,
                                                  'pk': pk.hex(), 'source_signature': sig.hex()})
                    continue
                changed = bytes((digest[0] ^ 1,)) + digest[1:]
                require(not verifiers[target].verify(changed, converted, pk),
                        'converted signature accepted a changed payment')
                tally['destination_verified'] += 1
                tally['changed_digest_rejected'] += 1
    results = {}
    for scheme in SCHEMES:
        tally = counts[scheme]
        require(tally['source_verified'] == tally['destination_verified'] +
                tally['destination_rejected'] + tally['needs_another_signature_for_padded_field'],
                'unaccounted payment')
        results[scheme] = {'counts': {k: tally[k] for k in (
            'source_verified', 'shorter', 'exact_fit', 'oversize', 'destination_verified',
            'destination_rejected', 'changed_digest_rejected', 'needs_another_signature_for_padded_field')},
            'shortest_bytes_min_median_max': [min(lengths[scheme]), statistics.median(lengths[scheme]),
                                              max(lengths[scheme])]}
    return results, first_gap


def main():
    parser = argparse.ArgumentParser()
    corpus = parser.add_mutually_exclusive_group()
    corpus.add_argument('--save', type=Path, help='save public keys and stock signatures for exact replay')
    corpus.add_argument('--replay', type=Path, help='verify an existing public corpus without a signer')
    args = parser.parse_args()
    require(set(SCHEMES) <= set(oqs.get_enabled_sig_mechanisms()), 'both stock Falcon mechanisms required')
    rows = json.loads(args.replay.read_text(encoding='utf-8')) if args.replay else enroll()
    wire = json.dumps(rows, sort_keys=True, separators=(',', ':')).encode('ascii')
    results, gaps = check(json.loads(wire))
    if args.save:
        args.save.write_bytes(wire)
    print(json.dumps({'stock_format_interop': 'DESTINATION_REJECTION_OBSERVED' if gaps else 'ALL_FITTING_PAYMENTS_VERIFIED',
                      'arch': platform.machine(), 'liboqs': oqs.oqs_version(),
                      'corpus_sha256': hashlib.sha256(wire).hexdigest(), 'source_formats': results,
                      'first_rejection_by_source': gaps,
                      'scope': 'Stock liboqs Falcon encodings. Payment digest and receiving key stay fixed. '
                               'No wallet-device timing, FIPS conformance or consensus admission claim.'}, sort_keys=True))


if __name__ == '__main__':
    main()
