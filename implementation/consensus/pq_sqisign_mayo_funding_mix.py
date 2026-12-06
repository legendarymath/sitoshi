"""Measure authorization relay bytes and committed-key checks on independent funding keys.

Funding fixes the algorithm and SHA256(public key) for each input. The receiver
already has those commitments, the input order and the payment digests. A cache
hit supplies the full public key. The sender sends ordered fixed-width signatures.
On a miss, one request bitmap selects ordered full keys in a single reply.
The experimental frames share an existing transport stream. Counts exclude that
transport, transaction bodies and funding outputs. This is a relay experiment.
"""
import hashlib
import itertools
import json
import os
import platform
import statistics
import struct
import tempfile
import time
from contextlib import ExitStack
from pathlib import Path
from typing import NamedTuple

import oqs


N = 256
BUDGET = 50_000
MISSES = (0, 8, 32, 64, 128, 256)
MAYO = 'MAYO-2'
SQI = 'SQIsign-p324-3'
ML = 'ML-DSA-44'
ALGS = (MAYO, SQI, ML)
OUT = Path(__file__).resolve().parents[2] / 'benchmarks/pq_sqisign_mayo_funding_mix.json'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


class Entry(NamedTuple):
    alg: str
    digest: bytes
    commitment: bytes
    pk: bytes
    sig: bytes


def fixtures():
    data = {}
    for alg in ALGS:
        rows = []
        for i in range(N):
            digest = sha(b'Sitoshi/independent-payment-fixture/v1' + struct.pack('<I', i))
            with oqs.Signature(alg) as signer:
                pk = bytes(signer.generate_keypair())
                sig = bytes(signer.sign(digest))
            rows.append(Entry(alg, digest, sha(pk), pk, sig))
        require(len({r.commitment for r in rows}) == N, 'duplicate funding key')
        require(len({(len(r.pk), len(r.sig)) for r in rows}) == 1, 'variable-width scheme')
        data[alg] = rows
    return data


def request_for(funding, cache):
    bitmap = bytearray((len(funding) + 7) // 8)
    for i, key_id in enumerate(funding):
        if key_id not in cache:
            bitmap[i // 8] |= 1 << (i % 8)
    return b'KQ' + bitmap if any(bitmap) else b''


def frames(rows, missing):
    funding = [(r.alg, r.commitment) for r in rows]
    cache = {key: r.pk for i, (key, r) in enumerate(zip(funding, rows)) if i not in missing}
    body = b'SG' + struct.pack('<H', len(rows)) + b''.join(r.sig for r in rows)
    request = request_for(funding, cache)
    reply = b''
    if request:
        reply = b'KR' + b''.join(r.pk for i, r in enumerate(rows) if request[2 + i // 8] & (1 << (i % 8)))
    return funding, cache, body, request, reply


def restore(funding, cache, body, request, reply, sizes):
    require(body[:4] == b'SG' + struct.pack('<H', len(funding)), 'signature frame header')
    require(request == request_for(funding, cache), 'key request mismatch')
    require(reply[:2] == b'KR' if request else reply == b'', 'key reply header')
    sp = 4
    kp = 2 if request else 0
    result = []
    for alg, commitment in funding:
        pk_len, sig_len = sizes[alg]
        sig = body[sp:sp + sig_len]
        sp += sig_len
        pk = cache.get((alg, commitment))
        if pk is None:
            pk = reply[kp:kp + pk_len]
            kp += pk_len
        require(len(pk) == pk_len and sha(pk) == commitment, 'funding key mismatch')
        require(len(sig) == sig_len, 'short signature')
        result.append((pk, sig))
    require(sp == len(body) and kp == len(reply), 'trailing frame bytes')
    return result


def byte_count(n, mayo_count, missing, mayo_missing, sizes):
    mayo_pk, mayo_sig = sizes[MAYO]
    sqi_pk, sqi_sig = sizes[SQI]
    body = 4 + mayo_count * mayo_sig + (n - mayo_count) * sqi_sig
    repair = 0
    if missing:
        repair = 4 + (n + 7) // 8 + mayo_missing * mayo_pk + (missing - mayo_missing) * sqi_pk
    return body + repair


def endpoints(n, mayo_count, missing, sizes):
    low = max(0, missing - (n - mayo_count))
    high = min(missing, mayo_count)
    # Within these inclusive limits the byte count is affine in MAYO misses.
    pairs = [(byte_count(n, mayo_count, missing, x, sizes), x) for x in {low, high}]
    return min(pairs), max(pairs)


def small_exhaustive(data, sizes):
    checked = 0
    for m in range(8):
        rows = data[MAYO][:m] + data[SQI][m:7]
        for k in range(8):
            observed = []
            for indices in itertools.combinations(range(7), k):
                f, c, b, q, r = frames(rows, set(indices))
                require(restore(f, c, b, q, r, sizes) == [(e.pk, e.sig) for e in rows], 'small restore')
                observed.append(len(b) + len(q) + len(r))
                checked += 1
            a, z = endpoints(7, m, k, sizes)
            require((min(observed), max(observed)) == (a[0], z[0]), 'placement extrema')
    return checked


def check_packet(rows, m, k, endpoint, sizes):
    predicted, mayo_missing = endpoint
    missing = set(range(mayo_missing)) | set(range(m, m + k - mayo_missing))
    f, c, b, q, r = frames(rows, missing)
    expected = [(e.pk, e.sig) for e in rows]
    require(restore(f, c, b, q, r, sizes) == expected, 'public witness reconstruction')
    require(len(b) + len(q) + len(r) == predicted, 'byte model disagrees with serialization')
    return {'mayo_inputs': m, 'mayo_misses': mayo_missing, 'sqi_misses': k - mayo_missing,
            'signature_frame_B': len(b), 'request_B': len(q), 'reply_B': len(r), 'total_B': predicted}


def cutoffs(data, sizes):
    summary = []
    surface = []
    panels = {0, N}
    for k in MISSES:
        row = {'missing_keys': k}
        candidates = []
        for m in range(N + 1):
            lo, hi = endpoints(N, m, k, sizes)
            candidates.append((m, lo, hi))
            surface.append([k, m, lo[0], hi[0]])
        for pos, label in ((1, 'favorable'), (2, 'guaranteed')):
            fits = [cell for cell in candidates if cell[pos][0] <= BUDGET]
            # When nothing fits, serialize the smallest attainable total for this criterion.
            chosen = max(fits, key=lambda x: x[0]) if fits else min(candidates, key=lambda x: x[pos][0])
            m = chosen[0]
            packet = check_packet(data[MAYO][:m] + data[SQI][m:], m, k, chosen[pos], sizes)
            row[label] = {'largest_mayo_count_within_budget': m if fits else None,
                          'fits_mix_count': len(fits), 'serialized_example': packet}
            if fits:
                panels.add(m)
        summary.append(row)
    return summary, surface, panels


def reject_bad_repairs(rows, sizes):
    f, c, b, q, r = frames(rows, {0, 1})
    key_len = sizes[rows[0].alg][0]
    swapped = r[:2] + r[2 + key_len:] + r[2:2 + key_len]
    for bad_b, bad_q, bad_r in ((b, q, swapped), (b, q, r[:-1]), (b, q, r + b'x'),
                                (b[:-1], q, r), (b, q[:-1], r)):
        try:
            restore(f, c, bad_b, bad_q, bad_r, sizes)
        except ValueError:
            continue
        raise ValueError('invalid repair accepted')


def check_panel(rows, verifiers):
    for alg, digest, commitment, pk, sig in rows:
        if sha(pk) != commitment or not verifiers[alg].verify(digest, sig, pk):
            raise ValueError('positive committed-key verification failed')


def timing(data, panels, verifiers):
    cases = {'ML-DSA-44': data[ML]}
    for m in sorted(panels):
        cases[f'mayo_{m}_sqi_{N-m}'] = data[MAYO][:m] + data[SQI][m:]
    samples = {key: [] for key in cases}
    labels = list(cases)
    for rows in cases.values():
        check_panel(rows, verifiers)
    # Each candidate is bracketed by the matched ML panel in alternating order
    # across repeats; store the individual reference readings for paired ratios.
    pairs = {}
    order_log = []
    for repeat in range(4):
        candidates = labels[1:] if repeat % 2 == 0 else list(reversed(labels[1:]))
        for label in candidates:
            order = [ML, label] if repeat % 2 == 0 else [label, ML]
            readings = {}
            for name in order:
                start = time.thread_time_ns()
                check_panel(cases[name], verifiers)
                elapsed = time.thread_time_ns() - start
                require(elapsed > 0, 'thread CPU clock')
                samples[name].append(elapsed)
                readings[name] = elapsed
            pairs.setdefault(label, []).append(readings[label] / readings[ML])
            order_log.append({'order': order, 'thread_cpu_ns': readings})
    return {'orders': order_log,
            'median_us_per_input': {key: statistics.median(v) / (N * 1000) for key, v in samples.items()},
            'median_paired_ratio_to_ml': {key: statistics.median(v) for key, v in pairs.items()}}


def run():
    allowed = os.sched_getaffinity(0)
    cpu = min(allowed)
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    enabled = set(oqs.get_enabled_sig_mechanisms())
    require(set(ALGS) <= enabled, 'missing liboqs algorithms ' + str(sorted(set(ALGS) - enabled)))
    data = fixtures()
    sizes = {alg: (len(rows[0].pk), len(rows[0].sig)) for alg, rows in data.items()}
    exhaustive = small_exhaustive(data, sizes)
    reject_bad_repairs(data[SQI], sizes)
    bounds, surface, panels = cutoffs(data, sizes)
    with ExitStack() as stack:
        verifiers = {alg: stack.enter_context(oqs.Signature(alg)) for alg in ALGS}
        wrong = {}
        for alg, rows in data.items():
            check_panel(rows, verifiers)
            wrong[alg] = sum(not verifiers[alg].verify(rows[(i + 1) % N].digest, e.sig, e.pk)
                             for i, e in enumerate(rows))
            require(wrong[alg] == N, 'changed payment accepted')
        cpu_times = timing(data, panels, verifiers)
    fingerprint = {alg: hashlib.sha256(b''.join(e.digest + e.pk + e.sig for e in rows)).hexdigest()
                   for alg, rows in data.items()}
    receipt = {'schema': 1, 'status': 'PASS', 'inputs': N, 'authorization_budget_B': BUDGET,
               'key_and_signature_B': sizes, 'fixture_sha256_by_scheme': fingerprint,
               'exhaustive_small_packets': exhaustive, 'wrong_payment_rejections': wrong,
               'bounds': bounds, 'surface_columns': ['misses', 'mayo_inputs', 'minimum_B', 'maximum_B'],
               'surface': surface, 'committed_key_verify': cpu_times,
               'environment': {'logical_cpu': cpu, 'machine': platform.machine(), 'kernel': platform.release(),
                               'python': platform.python_version(), 'liboqs': oqs.oqs_version()},
               'scope': 'Independent fresh keys on each run. Funding selects the algorithm before spending. Timed work includes Python/liboqs calls and SHA256 of each key on fixed synthetic digests. Frame reconstruction, signature generation and sighash construction are outside the timer. Byte results cover application authorization traffic only. This benchmark does not establish a consensus charge, STARK proof size or Core acceptance.'}
    OUT.parent.mkdir(parents=True, exist_ok=True)
    tmp = None
    try:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=OUT.parent, delete=False) as handle:
            tmp = Path(handle.name)
            json.dump(receipt, handle, separators=(',', ':'), allow_nan=False)
            handle.write('\n')
        require(json.loads(tmp.read_text(encoding='utf-8'))['surface'] == surface, 'dataset readback')
        os.replace(tmp, OUT)
    finally:
        if tmp is not None:
            tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': 'benchmarks/' + OUT.name,
                      'dataset_sha256': hashlib.sha256(OUT.read_bytes()).hexdigest(),
                      'widths_pk_sig_B': sizes, 'bounds': bounds,
                      'median_us_per_input': cpu_times['median_us_per_input'],
                      'paired_ratio_to_ml': cpu_times['median_paired_ratio_to_ml']}))


if __name__ == '__main__':
    run()
