"""Measure an opt-in byte transport for already serialized SLH-DSA signatures.

A receiver may retain 16 upper branches from earlier payments. A delta can
reference a 16-byte word at the same position in any retained branch. All
references are resolved before ordinary signature verification. The cold case
charges the serialized request and dictionary response once per batch. This
is a signature-field experiment, with keys and messages already known at both
ends. Bitcoin transaction framing, peer negotiation and network RTT are outside
the measurement. Run from the repository root on Linux with liboqs-python.
"""

import hashlib
import json
import os
import platform
import statistics
import tempfile
import time
from pathlib import Path

import oqs

SIG = 7856
TAIL = 704
WORD = 16
WORDS = TAIL // WORD
HISTORY = 16
MASK = (WORDS + 7) // 8
DATASET = Path('benchmarks/slh128s_prior_payment_relay.json')


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def mechanism():
    aliases = ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple')
    available = set(oqs.get_enabled_sig_mechanisms())
    for name in aliases[:2]:
        if name in available:
            return name
    raise RuntimeError('FIPS 205 pure SHA2-128s mechanism unavailable')


def payment(signer, public, label, index):
    msg = hashlib.sha256(b'Sitoshi/relay-fixture/v1/' + label + index.to_bytes(4, 'big')).digest()
    signature = signer.sign(msg)
    require(len(signature) == SIG and len(public) == 32, 'unexpected SLH parameter set')
    return public, msg, signature


def history_response(signatures):
    require(len(signatures) == HISTORY, 'wrong history size')
    return b'D' + bytes([HISTORY]) + b''.join(s[-TAIL:] for s in signatures)


class Dictionary:
    def __init__(self, response):
        require(response[:2] == b'D' + bytes([HISTORY]) and len(response) == 2 + HISTORY * TAIL, 'invalid dictionary response')
        self.identity = hashlib.sha256(b'Sitoshi/prior-SLH-tail/v1\x00' + response).digest()
        self.rows = [response[2 + i * TAIL:2 + (i + 1) * TAIL] for i in range(HISTORY)]

    def sender_index(self):
        positions = [{} for _ in range(WORDS)]
        for row_id, row in enumerate(self.rows):
            for pos, lookup in enumerate(positions):
                start = pos * WORD
                lookup.setdefault(row[start:start + WORD], row_id)
        return positions


def raw_packet(sigs):
    return b'R' + len(sigs).to_bytes(2, 'big') + b''.join(sigs)


def encode_record(sig, positions):
    mask = 0
    fields = bytearray()
    for pos, lookup in enumerate(positions):
        start = SIG - TAIL + pos * WORD
        word = sig[start:start + WORD]
        reference = lookup.get(word)
        if reference is None:
            fields.extend(word)
        else:
            fields.append(reference)
            mask |= 1 << pos
    delta = b'\x01' + sig[:-TAIL] + mask.to_bytes(MASK, 'little') + fields
    return delta if len(delta) < SIG + 1 else b'\x00' + sig


def encode(sigs, identity, positions):
    records = b''.join(encode_record(sig, positions) for sig in sigs)
    packed = b'P' + len(sigs).to_bytes(2, 'big') + identity + records
    if len(packed) < 3 + SIG * len(sigs):
        return packed
    return raw_packet(sigs)


class Reader:
    def __init__(self, data):
        self.data = data
        self.offset = 0

    def take(self, count):
        end = self.offset + count
        require(end <= len(self.data), 'truncated packet')
        value = self.data[self.offset:end]
        self.offset = end
        return value


def decode(packet, dictionary=None):
    r = Reader(packet)
    mode = r.take(1)
    count = int.from_bytes(r.take(2), 'big')
    require(mode in (b'R', b'P') and 1 <= count <= 32, 'invalid header')
    if mode == b'P':
        identity = r.take(32)
        require(dictionary is not None and dictionary.identity == identity, 'wrong or missing dictionary')
    result = []
    for _ in range(count):
        kind = r.take(1) if mode == b'P' else b'\x00'
        if kind == b'\x00':
            result.append(r.take(SIG))
            continue
        require(kind == b'\x01', 'unknown record type')
        sig = bytearray(r.take(SIG - TAIL))
        mask = int.from_bytes(r.take(MASK), 'little')
        require(mask < (1 << WORDS), 'invalid bitmap')
        for pos in range(WORDS):
            if mask & (1 << pos):
                row = r.take(1)[0]
                require(row < HISTORY, 'invalid history reference')
                sig.extend(dictionary.rows[row][pos * WORD:(pos + 1) * WORD])
            else:
                sig.extend(r.take(WORD))
        result.append(bytes(sig))
    require(r.offset == len(packet), 'trailing bytes')
    return result


def serve(request, identity, response):
    require(request == b'Q' + identity, 'unknown dictionary')
    return response


def reject(operation):
    try:
        operation()
    except ValueError:
        return
    raise RuntimeError('negative control accepted')


def timed(function):
    start = time.thread_time_ns()
    value = function()
    return value, time.thread_time_ns() - start


def verify_all(verifier, payments, decoded):
    require(len(payments) == len(decoded), 'payment count mismatch')
    for (pk, msg, original), restored in zip(payments, decoded):
        require(restored == original, 'signature mismatch')
        require(verifier.verify(msg, restored, pk), 'liboqs rejected reconstructed signature')


def measure(panel, offset, payments, dictionary, positions, response, verifier):
    signatures = [p[2] for p in payments]
    raw = raw_packet(signatures)
    require(decode(raw) == signatures, 'raw baseline failed')
    packet = encode(signatures, dictionary.identity, positions)
    warm = decode(packet, dictionary)
    verify_all(verifier, payments, warm)
    request = b''
    reply = b''
    if packet[:1] == b'P':
        reject(lambda: decode(packet))
        request = b'Q' + packet[3:35]
        reply = serve(request, dictionary.identity, response)
        cold = decode(packet, Dictionary(reply))
    else:
        cold = decode(packet)
    require(cold == warm, 'cold reconstruction mismatch')
    reject(lambda: decode(packet[:-1], dictionary))
    reject(lambda: decode(packet + b'\x00', dictionary))
    costs = {key: [] for key in ('encode', 'decode', 'raw_encode', 'raw_decode')}
    actions = [('encode', lambda: encode(signatures, dictionary.identity, positions)), ('decode', lambda: decode(packet, dictionary)), ('raw_encode', lambda: raw_packet(signatures)), ('raw_decode', lambda: decode(raw))]
    for trial in range(9):
        for key, fn in (actions if trial % 2 == 0 else reversed(actions)):
            _, ns = timed(fn)
            costs[key].append(ns)
    cold_bytes = len(packet) + len(request) + len(reply)
    return {'panel': panel, 'first_payment': offset, 'n': len(payments), 'encoding': packet[:1].decode(), 'raw_B': len(raw), 'warm_B': len(packet), 'cold_request_B': len(request), 'cold_response_B': len(reply), 'cold_total_B': cold_bytes, 'warm_saved_B': len(raw) - len(packet), 'cold_saved_B': len(raw) - cold_bytes, 'cpu_samples_ns': costs}


def controls(training, dictionary, positions, response, verifier):
    # Exercise both record types even if the held-out sample selects only raw packets.
    original = training[0][2]
    packed = encode([original], dictionary.identity, positions)
    require(packed[:1] == b'P' and decode(packed, dictionary) == [original], 'forced delta failed')
    changed = response[:-1] + bytes([response[-1] ^ 1])
    reject(lambda: decode(packed, Dictionary(changed)))
    mixed = b'P\x00\x02' + dictionary.identity + packed[35:] + b'\x00' + original
    require(decode(mixed, dictionary) == [original, original], 'mixed frame failed')
    pk, msg, sig = training[0]
    require(not verifier.verify(bytes([msg[0] ^ 1]) + msg[1:], sig, pk), 'message-binding control failed')


def save(report):
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, delete=False, encoding='utf-8') as f:
        path = Path(f.name)
        try:
            json.dump(report, f, indent=2, allow_nan=False)
            f.write('\n')
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            path.unlink(missing_ok=True)
            raise
    try:
        os.replace(path, DATASET)
    finally:
        path.unlink(missing_ok=True)


def main():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    name = mechanism()
    with oqs.Signature(name) as shared, oqs.Signature(name) as verifier:
        pk = shared.generate_keypair()
        training = [payment(shared, pk, b'history', i) for i in range(HISTORY)]
        verify_all(verifier, training, [p[2] for p in training])
        response = history_response([p[2] for p in training])
        dictionary, receiver_setup_ns = timed(lambda: Dictionary(response))
        positions, sender_index_ns = timed(dictionary.sender_index)
        controls(training, dictionary, positions, response, verifier)
        panels = {'shared': [], 'distinct': []}
        for i in range(32):
            panels['shared'].append(payment(shared, pk, b'held-out', i))
            with oqs.Signature(name) as other:
                panels['distinct'].append(payment(other, other.generate_keypair(), b'held-out', i))
        distinct_keys = {p[0] for p in panels['distinct']}
        require(len(distinct_keys) == 32 and pk not in distinct_keys, 'distinct-key panel mismatch')
        rows = []
        summary = []
        for n in (1, 8, 32):
            for label, payments in panels.items():
                group = [measure(label, start, payments[start:start + n], dictionary, positions, response, verifier) for start in range(0, len(payments), n)]
                rows.extend(group)
                summary.append({'panel': label, 'n': n, 'batches': len(group), 'packed_batches': sum(r['encoding'] == 'P' for r in group), 'total_raw_B': sum(r['raw_B'] for r in group), 'total_warm_saved_B': sum(r['warm_saved_B'] for r in group), 'total_cold_saved_B_reset_each_batch': sum(r['cold_saved_B'] for r in group), 'median_decode_cpu_ns_per_batch': statistics.median(statistics.median(r['cpu_samples_ns']['decode']) for r in group)})
    version = getattr(oqs, 'oqs_version', None)
    report = {'status': 'PASS', 'scheme': name, 'liboqs': version() if callable(version) else str(version), 'host': platform.platform(), 'cpu_affinity': [core], 'training_payments': HISTORY, 'held_out_per_panel': 32, 'dictionary_response_B': len(response), 'dictionary_sha256_domain_separated': dictionary.identity.hex(), 'receiver_dictionary_setup_ns_single_sample': receiver_setup_ns, 'sender_index_setup_ns_single_sample': sender_index_ns, 'summary': summary, 'rows': rows, 'scope': 'Fixed dictionary trained before either held-out panel. Batch sizes repartition the same 32 payments. Cold resets state each batch and requests the dictionary only for packed packets. A receiver known to be cold can be sent the raw baseline directly. CPU timings cover the Python codec. Prior traffic, message and key delivery, transaction framing, RTT, and signature verification CPU are excluded. No block-weight or aggregate-proof claim.'}
    save(report)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET), 'summary': summary}, allow_nan=False))


if __name__ == '__main__':
    main()
