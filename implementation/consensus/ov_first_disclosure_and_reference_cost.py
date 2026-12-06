"""Measure OV public-key transport and receiver CPU with transaction-local references.

Run from the repository root. The experimental operand frame starts with a
CompactSize input count. Input zero carries 0x00, varbytes(pk), varbytes(sig).
Later inputs carry 0x01, CompactSize(defining input), varbytes(sig). The caller
supplies the scheme, ordered payment digests and expected prevout commitments.
The frame omits Bitcoin transaction envelopes and consensus execution charges.
"""

import datetime
import hashlib
import hmac
import io
import json
import os
import platform
import random
import re
import statistics
import tempfile
import time
from contextlib import ExitStack
from pathlib import Path

import oqs


OUT = Path('benchmarks/ov_first_disclosure_and_reference_cost.json')
PANELS = (1, 16, 64, 256)
OWNERS = 3
ROUNDS = 7
FALCON = 'Falcon-padded-512'
ML = 'ML-DSA-44'
DOMAIN = b'Sitoshi/OV-first-disclosure/v1\x00'


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    for tag, width in ((253, 2), (254, 4), (255, 8)):
        if 0 <= n < 1 << (8 * width):
            return bytes([tag]) + n.to_bytes(width, 'little')
    raise ValueError('CompactSize range')


def varbytes(data):
    return compact(len(data)) + data


def take(stream, n):
    value = stream.read(n)
    check(len(value) == n, 'short field')
    return value


def read_count(stream):
    tag = take(stream, 1)[0]
    if tag < 253:
        return tag
    width = {253: 2, 254: 4, 255: 8}[tag]
    raw = take(stream, width)
    value = int.from_bytes(raw, 'little')
    check(compact(value) == bytes([tag]) + raw, 'nonminimal CompactSize')
    return value


def schemes():
    enabled = sorted(oqs.get_enabled_sig_mechanisms())
    check(FALCON in enabled and ML in enabled, 'missing Falcon or ML-DSA control')
    families = {}
    for name in enabled:
        normalized = name.lower().replace('_', '-')
        match = re.fullmatch(r'(?:uov|ov)-(is|ip)(-pkc)?', normalized)
        if match:
            family, compressed = match.groups()
            families.setdefault(family, {})['pkc' if compressed else 'classic'] = name
    pairs = {family: modes for family, modes in families.items() if set(modes) == {'classic', 'pkc'}}
    check(pairs, 'no paired OV-Is or OV-Ip classic/pkc build: ' + repr([n for n in enabled if 'ov' in n.lower()]))
    names = [FALCON, ML] + [modes[mode] for _, modes in sorted(pairs.items()) for mode in ('classic', 'pkc')]
    return names, pairs


def receive(verifier, frame, expected, messages, pk_size, sig_limit):
    stream = io.BytesIO(frame)
    n = read_count(stream)
    check(n == len(messages) == len(expected) and n > 0, 'wrong input count')
    identity = None
    pk = None
    for i, msg in enumerate(messages):
        tag = take(stream, 1)
        if i == 0:
            check(tag == b'\x00' and read_count(stream) == pk_size, 'invalid disclosure')
            pk = take(stream, pk_size)
            identity = sha(pk)
        else:
            check(tag == b'\x01' and read_count(stream) == 0, 'invalid defining input')
        check(hmac.compare_digest(expected[i], identity), 'wrong prevout commitment')
        length = read_count(stream)
        check(0 < length <= sig_limit, 'signature length')
        check(verifier.verify(msg, take(stream, length), pk), 'signature failed')
    check(stream.read(1) == b'', 'trailing frame data')
    return n


def reject(call, reason):
    try:
        call()
    except ValueError as exc:
        check(str(exc) == reason, f'expected {reason}, got {exc}')
    else:
        raise ValueError('negative control accepted: ' + reason)


def prepared(verifier, pk, messages, signatures):
    for msg, sig in zip(messages, signatures, strict=True):
        check(verifier.verify(msg, sig, pk), 'prepared verification failed')


def timed(fn, *args):
    start = time.thread_time_ns()
    fn(*args)
    return time.thread_time_ns() - start


def first_smaller(left, right):
    return next((n for n, (a, b) in enumerate(zip(left, right, strict=True), 1) if a < b), None)


def version(name):
    value = getattr(oqs, name, None)
    return str(value()) if callable(value) else None


def main():
    for n in (0, 1, 252, 253, 65535, 65536, 2**32):
        check(read_count(io.BytesIO(compact(n))) == n, 'CompactSize self-test')
    reject(lambda: read_count(io.BytesIO(b'\xfd\x01\x00')), 'nonminimal CompactSize')
    names, pairs = schemes()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    check(os.sched_getaffinity(0) == {cpu}, 'CPU pin failed')
    order = random.Random(2111003)
    rows = {name: [] for name in names}
    comparisons = []
    details = {}
    for owner in range(OWNERS):
        messages = tuple(sha(DOMAIN + owner.to_bytes(4, 'little') + i.to_bytes(4, 'little')) for i in range(max(PANELS)))
        check(len(set(messages)) == len(messages), 'duplicate payment digest')
        fixtures = {}
        with ExitStack() as stack:
            for name in names:
                signer = stack.enter_context(oqs.Signature(name))
                verifier = stack.enter_context(oqs.Signature(name))
                pk = signer.generate_keypair()
                pk_size = int(signer.details['length_public_key'])
                sig_limit = int(signer.details['length_signature'])
                check(len(pk) == pk_size, 'public key length')
                sigs = tuple(signer.sign(m) for m in messages)
                identity = sha(pk)
                expected = (identity,) * len(sigs)
                parts = [(b'\x00' + varbytes(pk) if i == 0 else b'\x01\x00') + varbytes(sig) for i, sig in enumerate(sigs)]
                sizes = []
                accumulated = 0
                for i, part in enumerate(parts, 1):
                    accumulated += len(part)
                    sizes.append(len(compact(i)) + accumulated)
                frames = {n: compact(n) + b''.join(parts[:n]) for n in PANELS}
                for n, frame in frames.items():
                    check(len(frame) == sizes[n - 1], 'prefix size disagrees with serialized frame')
                check(receive(verifier, frames[256], expected, messages, pk_size, sig_limit) == 256, 'full replay')
                two = compact(2) + parts[0] + parts[1]
                def replay_two(frame, commitments=expected[:2], digests=messages[:2]):
                    return receive(verifier, frame, commitments, digests, pk_size, sig_limit)
                reject(lambda: replay_two(two, (identity, sha(identity))), 'wrong prevout commitment')
                reject(lambda: replay_two(two, digests=(messages[0], messages[2])), 'signature failed')
                reject(lambda: replay_two(compact(2) + parts[0] + b'\x01\x01' + parts[1][2:]), 'invalid defining input')
                reject(lambda: replay_two(two + b'\x00'), 'trailing frame data')
                row = {'owner': owner, 'public_key_sha256': identity.hex(), 'prefix_frame_bytes': sizes,
                       'signature_bytes': [len(s) for s in sigs], 'panels': {}}
                rows[name].append(row)
                details[name] = {'public_key_bytes': pk_size, 'signature_limit_bytes': sig_limit}
                fixtures[name] = (verifier, pk, sigs, expected, frames, pk_size, sig_limit)
            for n in PANELS:
                msgs = messages[:n]
                jobs = {}
                for name, (verifier, pk, sigs, expected, frames, pk_size, sig_limit) in fixtures.items():
                    frame = frames[n]
                    jobs[name, 'prepared'] = (prepared, verifier, pk, msgs, sigs[:n])
                    jobs[name, 'receiver'] = (receive, verifier, frame, expected[:n], msgs, pk_size, sig_limit)
                    rows[name][-1]['panels'][n] = {'frame_bytes': len(frame), 'frame_sha256': sha(frame).hex(),
                                                    'prepared_cpu_ns': [], 'receiver_cpu_ns': []}
                for fn, *args in jobs.values():
                    fn(*args)
                for _ in range(ROUNDS):
                    keys = list(jobs)
                    order.shuffle(keys)
                    for name, mode in keys:
                        elapsed = timed(*jobs[name, mode])
                        rows[name][-1]['panels'][n][mode + '_cpu_ns'].append(elapsed)
            matchups = [(name, FALCON) for name in names if name != FALCON]
            matchups += [(modes['pkc'], modes['classic']) for modes in pairs.values()]
            for left, right in matchups:
                a, b = (rows[name][-1]['prefix_frame_bytes'] for name in (left, right))
                comparisons.append({'owner': owner, 'candidate': left, 'baseline': right,
                                    'first_strictly_smaller_prefix': first_smaller(a, b),
                                    'candidate_minus_baseline_bytes': {n: a[n-1] - b[n-1] for n in PANELS}})
    summary = {}
    for name in names:
        summary[name] = {}
        for n in PANELS:
            panels = [row['panels'][n] for row in rows[name]]
            summary[name][n] = {'frame_bytes_by_owner': [p['frame_bytes'] for p in panels]}
            for mode in ('prepared', 'receiver'):
                counter = mode + '_cpu_ns'
                summary[name][n]['median_' + mode + '_cpu_ms'] = statistics.median(statistics.median(p[counter]) for p in panels) / 1e6
    dataset = {'schema': 1, 'status': 'PASS', 'utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
               'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'host': platform.uname()._asdict(),
               'cpu_affinity': [cpu], 'python': platform.python_version(), 'liboqs': version('oqs_version'),
               'liboqs_python': version('oqs_python_version'), 'rounds': ROUNDS, 'owners': OWNERS,
               'payment_domain_hex': DOMAIN.hex(), 'scheme_parameters': details, 'ov_pairs': pairs,
               'scope': 'Same ordered synthetic digests across schemes. Independently generated keys for each mode and owner. One definition per frame. Prepared time includes Python/liboqs calls. Receiver time also includes parsing and commitment checks. No signing time, transaction envelopes, relay policy or block charge in these figures. Null crossover means none through 256 inputs.',
               'summary': summary, 'comparisons': comparisons, 'rows': rows}
    OUT.parent.mkdir(parents=True, exist_ok=True)
    encoded = (json.dumps(dataset, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()
    tmp = None
    try:
        with tempfile.NamedTemporaryFile(dir=OUT.parent, delete=False) as f:
            tmp = Path(f.name)
            f.write(encoded)
        check(json.loads(tmp.read_bytes())['status'] == 'PASS', 'dataset readback')
        os.replace(tmp, OUT)
    finally:
        if tmp is not None:
            tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(OUT), 'sha256': sha(encoded).hex(),
                      'owner_zero_crossovers': [c for c in comparisons if c['owner'] == 0],
                      'panel_256': {name: result[256] for name, result in summary.items()}}, sort_keys=True))


if __name__ == '__main__':
    main()
