"""Measure repair of an SLH-DSA wallet reply while the original signing session is live."""
import hashlib
import json
import os
import statistics
import struct
import time
from collections import OrderedDict

import oqs


CHUNK = 608
SIG_BYTES = 17088
REPORT = 64
DATA = REPORT - 2
TAG = 16
PAYMENTS = 96
DOMAIN = b'Sitoshi/SLH-wallet-repair/v1\x00'


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).digest()


def label(index, chunk):
    return digest(DOMAIN + b'L' + bytes([index]) + chunk)[:TAG]


def receipt(pk, message, signature):
    require(len(pk) == 32 and len(message) == 32 and len(signature) == SIG_BYTES, 'receipt widths')
    return digest(DOMAIN + b'S' + pk + message + signature)


def exchange(payload):
    """Serialize and read one message as numbered, zero-padded 64-byte lab reports."""
    body = struct.pack('>I', len(payload)) + payload
    reports = [struct.pack('>H', seq) + body[pos:pos + DATA].ljust(DATA, b'\x00')
               for seq, pos in enumerate(range(0, len(body), DATA))]
    for seq, report in enumerate(reports):
        require(len(report) == REPORT and int.from_bytes(report[:2], 'big') == seq, 'report framing')
    rebuilt = b''.join(report[2:] for report in reports)
    size = int.from_bytes(rebuilt[:4], 'big')
    require(len(reports) == (4 + size + DATA - 1) // DATA and not any(rebuilt[4 + size:]), 'padding')
    return rebuilt[4:4 + size], len(reports)


class SignerReply:
    """One active reply. A repair lookup has no key or signing API."""
    def __init__(self):
        self.close()

    def close(self):
        self.token = None
        self.tail = b''

    def begin(self, pk, message, signature):
        self.token = receipt(pk, message, signature)
        self.tail = signature[-2 * CHUNK:]
        tags = label(0, self.tail[:CHUNK]) + label(1, self.tail[CHUNK:])
        return b'P' + self.token + tags + signature[:-2 * CHUNK]

    def repair(self, query):
        require(len(query) == 34 and query[:1] == b'R', 'repair request framing')
        require(self.token is not None and query[1:33] == self.token, 'inactive reply')
        mask = query[-1]
        require(mask in (1, 2, 3), 'repair mask')
        parts = [self.tail[i * CHUNK:(i + 1) * CHUNK] for i in range(2) if mask & (1 << i)]
        return b'D' + self.token + bytes([mask]) + b''.join(parts)


def parse_first(packet):
    require(packet[:1] == b'P' and len(packet) == 65 + SIG_BYTES - 2 * CHUNK, 'partial reply')
    return packet[1:33], (packet[33:49], packet[49:65]), packet[65:]


def reconstruct(packet, cache, sender, pk, message, verifier):
    token, tags, prefix = parse_first(packet)
    parts = [cache.get(tag) for tag in tags]
    mask = 0
    for i, part in enumerate(parts):
        if part is None or len(part) != CHUNK or label(i, part) != tags[i]:
            mask |= 1 << i
    repair_reports = 0
    if mask:
        query, sent = exchange(b'R' + token + bytes([mask]))
        reply, received = exchange(sender.repair(query))
        require(reply[:34] == b'D' + token + bytes([mask]), 'repair receipt')
        require(len(reply) == 34 + mask.bit_count() * CHUNK, 'repair length')
        pos = 34
        for i in range(2):
            if mask & (1 << i):
                parts[i] = reply[pos:pos + CHUNK]
                require(label(i, parts[i]) == tags[i], 'repair label')
                pos += CHUNK
        repair_reports = sent + received
    signature = prefix + b''.join(parts)
    require(receipt(pk, message, signature) == token, 'complete reply digest')
    require(verifier.verify(message, signature, pk), 'stock verification')
    return signature, mask, repair_reports, list(zip(tags, parts))


def expect_rejected(action):
    try:
        action()
    except ValueError:
        return
    raise AssertionError('invalid reply or request accepted')


def algorithm():
    names = [name for name in oqs.get_enabled_sig_mechanisms()
             if ''.join(c for c in name.lower() if c.isalnum()) in
             ('slhdsapuresha2128f', 'slhdsasha2128f')]
    require(len(names) == 1, 'expected one enabled pure SHA2-128f implementation: ' + repr(names))
    return names[0]


def totals():
    return {'full_reports': 0, 'partial_and_repair_reports': 0, 'extra_round_trips': 0,
            'masks_0_1_2_3': [0, 0, 0, 0], 'largest_report_penalty_one_payment': 0,
            'peak_cached_entries': 0}


def run_key(name, key_index):
    modes = {'warm': (72, 0), 'clear_every_16': (72, 16), 'empty': (0, 0)}
    caches = {mode: OrderedDict() for mode in modes}
    rows = {mode: totals() for mode in modes}
    session = SignerReply()
    corpus = hashlib.sha256()
    sign_ns = []
    previous_query = None
    with oqs.Signature(name) as signer, oqs.Signature(name) as verifier:
        pk = signer.generate_keypair()
        for index in range(PAYMENTS):
            message = digest(DOMAIN + b'M' + struct.pack('>II', key_index, index))
            req, request_reports = exchange(b'A' + message)
            require(req == b'A' + message, 'approval request')
            start = time.thread_time_ns()
            original = signer.sign(req[1:])
            sign_ns.append(time.thread_time_ns() - start)
            corpus.update(digest(original))
            full, full_reports = exchange(b'F' + original)
            require(full[:1] == b'F' and verifier.verify(message, full[1:], pk), 'full control')
            packet, first_reports = exchange(session.begin(pk, message, original))
            require(len(session.tail) == 2 * CHUNK and len(session.token) == 32, 'retained fields')
            token, tags, _ = parse_first(packet)
            if previous_query is not None:
                expect_rejected(lambda: session.repair(previous_query))
            for mode, (capacity, clear_period) in modes.items():
                cache = caches[mode]
                if clear_period and index % clear_period == 0:
                    cache.clear()
                restored, mask, recovery_cost, entries = reconstruct(packet, cache, session, pk, message, verifier)
                require(restored == original, 'signature identity')
                if capacity:
                    for tag, part in entries:
                        cache[tag] = part
                        cache.move_to_end(tag)
                    while len(cache) > capacity:
                        cache.popitem(last=False)
                row = rows[mode]
                row['full_reports'] += request_reports + full_reports
                row['partial_and_repair_reports'] += request_reports + first_reports + recovery_cost
                row['extra_round_trips'] += int(bool(mask))
                row['masks_0_1_2_3'][mask] += 1
                row['largest_report_penalty_one_payment'] = max(row['largest_report_penalty_one_payment'], first_reports + recovery_cost - full_reports)
                row['peak_cached_entries'] = max(row['peak_cached_entries'], len(cache))
            previous_query = b'R' + token + b'\x03'
            if index == 0:
                # Forced erasures are controls only and never enter the traffic totals.
                chunks = (original[-2 * CHUNK:-CHUNK], original[-CHUNK:])
                for forced in range(4):
                    known = {tags[i]: chunks[i] for i in range(2) if not forced & (1 << i)}
                    got, used, _, _ = reconstruct(packet, known, session, pk, message, verifier)
                    require(got == original and used == forced, 'forced erasure')
                corrupt = {tags[0]: bytes([chunks[0][0] ^ 1]) + chunks[0][1:], tags[1]: chunks[1]}
                got, used, _, _ = reconstruct(packet, corrupt, session, pk, message, verifier)
                require(got == original and used == 1, 'damaged cache entry')
                require(session.repair(previous_query) == session.repair(previous_query), 'duplicate repair')
                expect_rejected(lambda: session.repair(b'R' + token + b'\x04'))
                damaged = packet[:-1] + bytes([packet[-1] ^ 1])
                expect_rejected(lambda: reconstruct(damaged, {}, session, pk, message, verifier))
            session.close()
            expect_rejected(lambda: session.repair(previous_query))
    for row in rows.values():
        require(sum(row['masks_0_1_2_3']) == PAYMENTS, 'missing payment')
        row['net_reports_saved'] = row['full_reports'] - row['partial_and_repair_reports']
    require(rows['empty']['masks_0_1_2_3'][3] == PAYMENTS, 'empty cache control')
    return {'pk_hex': pk.hex(), 'corpus_sha256': corpus.hexdigest(), 'sign_calls': len(sign_ns),
            'median_sign_thread_ns': statistics.median(sign_ns), 'traffic': rows}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    name = algorithm()
    results = [run_key(name, i) for i in range(2)]
    print(json.dumps({'status': 'passed', 'algorithm': name, 'cpu': cpu, 'keys': results,
                      'retained_signer_protocol_bytes_after_first_reply': 2 * CHUNK + 32,
                      'scope': 'Matched synthetic approvals on a Linux host. Traffic includes framed requests, replies and repairs. Host retains the first reply. Session close or signer restart ends the repair window. Retained fields exclude runtime overhead, signing workspace and I/O buffers. Report counts do not measure physical latency, Bitcoin weight or block verification work.'}))


if __name__ == '__main__':
    main()
