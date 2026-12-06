"""Measure cold-key authorization stacks. Run with the Sitoshi liboqs Python environment.

Each payment has two independently funded research fixtures, one per algorithm.
The payment intent is identical in both. Each verifier receives a 32-byte key
commitment and the payment intent as public input. The measured stack contains
one signature and one key. No script path, transaction body, key registry,
consensus opcode, or recovery proof is included in the reported stack bytes.
"""
import gc
import hashlib
import json
import os
import platform
import random
import statistics
import struct
import tempfile
import time
from contextlib import ExitStack
from dataclasses import dataclass
from pathlib import Path

import oqs


COUNT = 64
LIMIT = 50_000
REPEATS = 9
DOMAIN = b'Sitoshi/first-use-auth-benchmark/v1\x00'
ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'first_use_sqisign_falcon_frontier.json'
NAMES = {
    'falcon': ('Falcon-padded-512',),
    'sqi': ('SQIsign-p324-3',),
    'ml': ('ML-DSA-44',),
    'slh': ('SLH-DSA-SHA2-128s', 'SLH-DSA-PURE-SHA2-128s', 'SLH-DSA-SHA2-128s-PURE'),
}
TAGS = {'falcon': b'F', 'sqi': b'Q', 'ml': b'M', 'slh': b'S'}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def mechanism_names():
    def normalize(name):
        return ''.join(c for c in name.lower() if c.isalnum())
    enabled = {normalize(name): name for name in oqs.get_enabled_sig_mechanisms()}
    selected = {}
    for kind, aliases in NAMES.items():
        matches = [enabled[normalize(a)] for a in aliases if normalize(a) in enabled]
        require(matches, f'Missing mechanism {aliases}. Installed related names: {[n for n in enabled.values() if n.lower().startswith(("slh", "sqi", "falcon", "ml-dsa"))]}')
        selected[kind] = matches[0]
    return selected


def compact(n):
    require(0 <= n < 1 << 64, 'CompactSize out of range')
    if n < 253:
        return bytes([n])
    for prefix, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([prefix]) + n.to_bytes(width, 'little')


def read_count(buf, pos):
    require(pos < len(buf), 'missing CompactSize')
    prefix = buf[pos]
    if prefix < 253:
        return prefix, pos + 1
    width = {253: 2, 254: 4, 255: 8}[prefix]
    end = pos + 1 + width
    require(end <= len(buf), 'truncated CompactSize')
    value = int.from_bytes(buf[pos + 1:end], 'little')
    require(value >= {2: 253, 4: 65536, 8: 1 << 32}[width], 'noncanonical CompactSize')
    return value, end


def encode_stack(sig, key):
    return b'\x02' + compact(len(sig)) + sig + compact(len(key)) + key


def decode_stack(buf):
    count, pos = read_count(buf, 0)
    require(count == 2, 'wrong item count')
    items = []
    for _ in range(count):
        size, pos = read_count(buf, pos)
        end = pos + size
        require(size and end <= len(buf), 'empty or truncated item')
        items.append(buf[pos:end])
        pos = end
    require(pos == len(buf), 'trailing data')
    return items


def framing_tests():
    for n in (0, 1, 252, 253, 65535, 65536, (1 << 32) - 1, 1 << 32):
        encoded = compact(n)
        require(read_count(encoded, 0) == (n, len(encoded)), 'integer round trip')
    for bad in (b'', b'\x01', b'\x02\xfd\x01\x00a\x01b', b'\x02\x02a', b'\x02\x01a\x01bc'):
        try:
            decode_stack(bad)
        except ValueError:
            continue
        raise AssertionError('accepted malformed stack')


def commitment(kind, pk):
    return sha(DOMAIN + b'key' + TAGS[kind] + pk)


def signing_digest(kind, intent, committed_key):
    return sha(DOMAIN + b'spend' + TAGS[kind] + committed_key + intent)


@dataclass(frozen=True)
class Row:
    kind: str
    intent: bytes
    commitment: bytes
    digest: bytes
    pk: bytes
    sig: bytes
    wire: bytes


def build_rows(kind, name, verifier, intents):
    rows = []
    for intent in intents:
        with oqs.Signature(name) as signer:
            pk = bytes(signer.generate_keypair())
            bound = commitment(kind, pk)
            digest = signing_digest(kind, intent, bound)
            sig = bytes(signer.sign(digest))
        require(verifier.verify(digest, sig, pk), f'{kind} fixture verification')
        wire = encode_stack(sig, pk)
        require(decode_stack(wire) == [sig, pk], 'stack round trip')
        rows.append(Row(kind, intent, bound, digest, pk, sig, wire))
    require(len({r.commitment for r in rows}) == COUNT, 'repeated signing key')
    return rows


def verify_stack(row, wire, verifiers):
    sig, pk = decode_stack(wire)
    if commitment(row.kind, pk) != row.commitment:
        return False
    message = signing_digest(row.kind, row.intent, row.commitment)
    return verifiers[row.kind].verify(message, sig, pk)


def verify_profile(rows, verifiers):
    return all(verify_stack(row, row.wire, verifiers) for row in rows)


def verify_native(rows, verifier):
    return all(verifier.verify(row.digest, row.sig, row.pk) for row in rows)


def measure(fn, *args):
    start = time.thread_time_ns()
    accepted = fn(*args)
    elapsed = time.thread_time_ns() - start
    require(accepted and elapsed > 0, 'timed verification failed')
    return elapsed


def substitutions(rows, verifiers):
    for kind, group in rows.items():
        a, b = group[:2]
        require(not verify_stack(a, encode_stack(a.sig, b.pk), verifiers), 'accepted wrong commitment')
        require(not verify_stack(a, encode_stack(b.sig, a.pk), verifiers), 'accepted another signature')
        wrong_message = signing_digest(kind, b.intent, a.commitment)
        require(not verifiers[kind].verify(wrong_message, a.sig, a.pk), 'accepted another payment')


def make_profiles(rows):
    # At each count choose the most profitable substitutions. Since stacks are
    # independent, the k largest individual savings minimize bytes at that k.
    f, q = rows['falcon'], rows['sqi']
    savings = [len(a.wire) - len(b.wire) for a, b in zip(f, q)]
    order = sorted(range(COUNT), key=lambda i: (-savings[i], i))
    profiles, sizes = {}, []
    for k in range(COUNT + 1):
        use_sqi = set(order[:k])
        panel = tuple(q[i] if i in use_sqi else f[i] for i in range(COUNT))
        wire = b''.join(row.wire for row in panel)
        sig_bytes = sum(len(row.sig) for row in panel)
        key_bytes = sum(len(row.pk) for row in panel)
        framing = sum(1 + len(compact(len(row.sig))) + len(compact(len(row.pk))) for row in panel)
        require(len(wire) == sig_bytes + key_bytes + framing, 'component accounting')
        require(len(wire) == sum(len(r.wire) for r in f) - sum(savings[i] for i in order[:k]), 'prefix accounting')
        profiles[k] = panel
        sizes.append({'sqisign_count': k, 'stack_bytes': len(wire), 'signature_bytes': sig_bytes,
                      'key_bytes': key_bytes, 'framing_bytes': framing, 'stack_panel_sha256': sha(wire).hex()})
    return profiles, sizes, order


def run():
    framing_tests()
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    require(os.sched_getaffinity(0) == {core}, 'single-core affinity failed')
    names = mechanism_names()
    intents = [sha(DOMAIN + b'outpoint' + struct.pack('<I', i)) + struct.pack('<IQ', 0, 50000 + i)
               + sha(DOMAIN + b'recipient' + struct.pack('<I', i)) for i in range(COUNT)]
    with ExitStack() as contexts:
        verifiers = {k: contexts.enter_context(oqs.Signature(n)) for k, n in names.items()}
        rows = {k: build_rows(k, n, verifiers[k], intents) for k, n in names.items()}
        substitutions(rows, verifiers)
        profiles, sizes, order = make_profiles(rows)
        qualifying = [s['sqisign_count'] for s in sizes if s['stack_bytes'] < LIMIT]
        first = min(qualifying, default=None)
        timed = {0, COUNT // 4, COUNT // 2, 3 * COUNT // 4, COUNT}
        if first is not None:
            timed.update(k for k in (first - 1, first, first + 1) if 0 <= k <= COUNT)
        timed = sorted(timed)
        costs = {k: [] for k in timed}
        native = {k: [] for k in names}
        jobs = [('stack', k) for k in timed] + [('native', k) for k in names]
        # Warm each measured path before the randomized repeated panel.
        for k in timed:
            require(verify_profile(profiles[k], verifiers), 'stack warmup')
        for k in native:
            require(verify_native(rows[k], verifiers[k]), 'native warmup')
        sequence = []
        was_enabled = gc.isenabled()
        gc.disable()
        try:
            for rep in range(REPEATS):
                schedule = jobs.copy()
                random.Random(74019 + rep).shuffle(schedule)
                sequence.append(schedule)
                for mode, k in schedule:
                    if mode == 'stack':
                        costs[k].append(measure(verify_profile, profiles[k], verifiers))
                    else:
                        native[k].append(measure(verify_native, rows[k], verifiers[k]))
        finally:
            if was_enabled:
                gc.enable()
    ratio = [a / b for a, b in zip(native['ml'], native['slh'])]
    timing = [{'sqisign_count': k, 'panel_cpu_ns': costs[k], 'median_panel_cpu_ns': statistics.median(costs[k]),
               'paired_delta_vs_falcon_ns': [v - ref for v, ref in zip(costs[k], costs[0])]} for k in timed]
    version = getattr(oqs, 'oqs_version', None)
    return {'schema': 1, 'scope': 'Detached synthetic payment authorizations, all keys disclosed. Timing includes Python/liboqs binding overhead. No Bitcoin script execution or block CPU bound.',
            'reference_control': 'R6.26.1 stock SLH anchor, same installed liboqs and core. The binding-level ratio is diagnostic. No consensus charge is calibrated by this run.',
            'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'host': platform.platform(),
            'cpu_model': next((s.split(':', 1)[1].strip() for s in Path('/proc/cpuinfo').read_text().splitlines() if s.startswith('model name')), platform.machine()),
            'core': core, 'python': platform.python_version(), 'liboqs': str(version()) if callable(version) else None,
            'mechanisms': names, 'payments': COUNT, 'strict_limit_bytes': LIMIT, 'first_qualifying_sqisign_count': first,
            'substitution_order_by_payment_index': order, 'sizes': sizes, 'stack_timing': timing,
            'stock_calls_panel_cpu_ns': native, 'timing_order_by_rep': sequence,
            'ml_over_slh_paired_ratios': ratio, 'ml_over_slh_median_ratio': statistics.median(ratio),
            'catalog_ml_review_trigger': 0.386, 'wrong_key_signature_and_payment_controls_passed': True}


def main():
    result = run()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as f:
        temp_path = Path(f.name)
        try:
            json.dump(result, f, indent=2, allow_nan=False)
            f.write('\n')
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            temp_path.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(temp_path.read_text())['sizes'] == result['sizes'], 'dataset round trip')
        os.replace(temp_path, DATASET)
    finally:
        temp_path.unlink(missing_ok=True)
    first = result['first_qualifying_sqisign_count']
    report = {0, COUNT}
    if first is not None:
        report.update(k for k in (first - 1, first) if k >= 0)
    medians = {r['sqisign_count']: r['median_panel_cpu_ns'] for r in result['stack_timing']}
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'first_under_limit': first,
                      'panels': [{'sqisign_count': k, 'stack_bytes': result['sizes'][k]['stack_bytes'],
                                  'median_panel_cpu_ns': medians[k]} for k in sorted(report)],
                      'stock_ml_over_slh': result['ml_over_slh_median_ratio']}))


if __name__ == '__main__':
    main()
