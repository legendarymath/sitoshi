"""Measure delivery to one receiver across independently funded sweeps by returning owners."""
import hashlib
import json
import os
import platform
import statistics
import struct
import sys
import time

import oqs


OWNERS = 256
LIMIT = 50_000
PASSES = 7
ALGS = ('MAYO-2', 'Falcon-padded-512')
FIELD = 2**256 - 2**32 - 977
GENERATOR = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def cs(n):
    if 0 <= n < 253:
        return bytes([n])
    if 253 <= n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    raise ValueError('fixture length outside supported CompactSize range')


def u32(n):
    return struct.pack('<I', n)


def u64(n):
    return struct.pack('<Q', n)


def wallet_scripts():
    # Known test keys 1G through OWNERS*G. These keys are public fixtures.
    gx, gy = GENERATOR
    x, y = GENERATOR
    scripts = []
    for i in range(OWNERS):
        pub = bytes([2 + (y & 1)]) + x.to_bytes(32, 'big')
        scripts.append(b'\x00\x14' + hashlib.new('ripemd160', sha(pub)).digest())
        if i == 0:
            slope = 3 * x * x * pow(2 * y, -1, FIELD) % FIELD
        else:
            slope = (gy - y) * pow(gx - x, -1, FIELD) % FIELD
        nx = (slope * slope - x - gx) % FIELD
        x, y = nx, (slope * (x - nx) - y) % FIELD
    check(len(set(scripts)) == OWNERS, 'repeated classical funding script')
    return scripts


def key_id(suite, pk):
    return sha(b'Sitoshi/sweep-delivery/key/v1\x00' + suite + pk)


def fixture(epoch, ids, scripts):
    # The caller authenticates each (outpoint, amount, script, approval-key ID).
    records = []
    txins = []
    total = 0
    for i, (ident, script) in enumerate(zip(ids, scripts, strict=True)):
        outpoint = sha(b'fixture funding' + u32(epoch) + u32(i) + script) + u32(0)
        amount = 100_000 + i
        total += amount
        records.append(outpoint + u64(amount) + cs(len(script)) + script + ident)
        txins.append(outpoint + b'\x00' + u32(0xfffffffd))
    dest = scripts[(epoch + 1) % len(scripts)]
    tx = (u32(2) + cs(len(txins)) + b''.join(txins) + b'\x01' + u64(total - 5000)
          + cs(len(dest)) + dest + u32(0))
    return tx, tuple(records)


def signed_message(suite, tx, records):
    return sha(b'Sitoshi/sweep-delivery/approval/v1\x00' + suite + cs(len(tx)) + tx
               + cs(len(records)) + b''.join(records))


def header(suite, cold, tx, n):
    return b'SWD1' + suite + bytes([int(cold)]) + cs(n) + cs(len(tx)) + tx


def encode(suite, cold, tx, keys, signatures):
    items = (pk + sig if cold else sig for pk, sig in zip(keys, signatures, strict=True))
    return header(suite, cold, tx, len(keys)) + b''.join(items)


def verify(verifier, suite, cold, packet, tx, records, cache, pk_bytes, sig_bytes):
    prefix = header(suite, cold, tx, len(records))
    stride = sig_bytes + (pk_bytes if cold else 0)
    if len(packet) != len(prefix) + len(records) * stride or not packet.startswith(prefix):
        return None
    message = signed_message(suite, tx, records)
    pos = len(prefix)
    # Publish learned keys only after the complete approval passes.
    learned = {}
    for record in records:
        ident = record[-32:]
        if cold:
            pk = packet[pos:pos + pk_bytes]
            pos += pk_bytes
        else:
            pk = cache.get(ident)
        if pk is None or len(pk) != pk_bytes or key_id(suite, pk) != ident:
            return None
        sig = packet[pos:pos + sig_bytes]
        pos += sig_bytes
        if not verifier.verify(message, sig, pk):
            return None
        if cold:
            learned[ident] = pk
    return learned


def compact_uov():
    enabled = oqs.get_enabled_sig_mechanisms()
    normalized = {''.join(c for c in name.lower() if c.isalnum()): name for name in enabled}
    for variant in ('ovispkc', 'uovispkc', 'ovispkcskc', 'uovispkcskc'):
        if variant in normalized:
            return normalized[variant]
    raise RuntimeError('compact-key UOV-Is unavailable. Enabled OV names: ' + repr([s for s in enabled if 'ov' in s.lower()]))


def measure(alg, scripts):
    name = alg.encode('ascii')
    suite = cs(len(name)) + name
    keys, secrets = [], []
    for _ in scripts:
        with oqs.Signature(alg) as signer:
            keys.append(signer.generate_keypair())
            secrets.append(signer.export_secret_key())
    ids = [key_id(suite, pk) for pk in keys]
    check(len(set(ids)) == OWNERS, 'repeated approval key')
    rounds = [fixture(i, ids, scripts) for i in range(2)]
    check(all(a[:36] != b[:36] for a, b in zip(rounds[0][1], rounds[1][1])), 'funding reused')
    messages = [signed_message(suite, tx, records) for tx, records in rounds]
    signatures = [[], []]
    signing_ns = []
    for sk in secrets:
        with oqs.Signature(alg, secret_key=sk) as signer:
            for i, message in enumerate(messages):
                start = time.thread_time_ns()
                sig = signer.sign(message)
                signing_ns.append(time.thread_time_ns() - start)
                signatures[i].append(sig)
    del secrets
    pk_bytes = len(keys[0])
    sig_bytes = len(signatures[0][0])
    check(all(len(k) == pk_bytes for k in keys), 'variable key lengths require framing')
    check(all(len(s) == sig_bytes for row in signatures for s in row), 'variable signatures require framing')
    packets = [{mode: encode(suite, mode, tx, keys, signatures[i]) for mode in (False, True)}
               for i, (tx, _) in enumerate(rounds)]
    for mode in (True, False):
        check(len(packets[0][mode]) == len(packets[1][mode]), 'round size changed')
    cold, warm = packets[0][True], packets[1][False]
    check(len(cold) - len(warm) == sum(map(len, keys)), 'unaccounted delivery bytes')
    with oqs.Signature(alg) as verifier:
        def read(i, mode, packet, cache, records=None):
            tx, original = rounds[i]
            return verify(verifier, suite, mode, packet, tx, original if records is None else records,
                          cache, pk_bytes, sig_bytes)

        cache = read(0, True, cold, {})
        check(cache == dict(zip(ids, keys)), 'cold delivery failed')
        check(read(1, False, warm, cache) == {}, 'returning owners failed')
        partial = cache.copy()
        del partial[ids[-1]]
        wrong_cache = cache.copy()
        wrong_cache[ids[0]] = keys[1]
        changed = list(rounds[1][1])
        changed[0] = changed[0][:36] + u64(100_001) + changed[0][44:]
        old_sigs = encode(suite, False, rounds[1][0], keys, signatures[0])
        swapped = signatures[1].copy()
        swapped[0], swapped[1] = swapped[1], swapped[0]
        swapped_packet = encode(suite, False, rounds[1][0], keys, swapped)
        rehydrated = read(1, True, packets[1][True], {})
        check(rehydrated == cache, 'cache restoration using second-round signatures failed')
        controls = {
            'last_key_missing': read(1, False, warm, partial) is None,
            'wrong_cached_key': read(1, False, warm, wrong_cache) is None,
            'changed_prevout_amount': read(1, False, warm, cache, changed) is None,
            'prior_signatures_on_new_funding': read(1, False, old_sigs, cache) is None,
            'two_owners_swapped': read(1, False, swapped_packet, cache) is None,
            'truncated_cold': read(0, True, cold[:-1], {}) is None,
            'trailing_warm_byte': read(1, False, warm + b'\x00', cache) is None,
        }
        check(all(controls.values()), repr(controls))
        times = {'cold': [], 'warm': []}
        for j in range(PASSES):
            for mode in ((True, False) if j % 2 == 0 else (False, True)):
                # Both timings in a pair use identical keys, signatures and transaction.
                i = j % 2
                start = time.thread_time_ns()
                result = read(i, mode, packets[i][mode], {} if mode else cache)
                elapsed = time.thread_time_ns() - start
                check(result is not None, 'timed verification failed')
                times['cold' if mode else 'warm'].append(elapsed)
                del result
    return {
        'algorithm': alg, 'owners': OWNERS, 'pk_bytes': pk_bytes, 'signature_bytes': sig_bytes,
        'unsigned_tx_bytes': len(rounds[0][0]), 'cold_total_bytes': len(cold),
        'warm_total_bytes': len(warm), 'cold_below_50000': len(cold) < LIMIT,
        'warm_below_50000': len(warm) < LIMIT, 'two_sweep_delivery_bytes': len(cold) + len(warm),
        'extra_bytes_per_complete_cache_loss': len(cold) - len(warm),
        'authenticated_record_bytes_per_round': sum(map(len, rounds[0][1])),
        'enrollment_id_bytes_within_records': sum(map(len, ids)),
        'packet_sha256': [sha(cold).hex(), sha(warm).hex()], 'controls': controls,
        'thread_cpu_ns': times, 'median_verify_ms': {k: statistics.median(v) / 1e6 for k, v in times.items()},
        'host_median_sign_ms': statistics.median(signing_ns) / 1e6,
    }


def crossover(candidate, baseline):
    # Difference at n sweeps equals initial_difference + (n-1)*marginal_difference.
    initial = candidate['cold_total_bytes'] - baseline['cold_total_bytes']
    marginal = candidate['warm_total_bytes'] - baseline['warm_total_bytes']
    def diff(n):
        return initial + (n - 1) * marginal
    if marginal < 0:
        first = max(1, initial // (-marginal) + 2)
        check(diff(first) < 0 and (first == 1 or diff(first - 1) >= 0), 'crossover boundary')
        interval = [first, None]
    elif initial >= 0:
        interval = []
    elif marginal == 0:
        interval = [1, None]
    else:
        last = 1 + (-initial - 1) // marginal
        check(diff(last) < 0 <= diff(last + 1), 'reverse crossover boundary')
        interval = [1, last]
    return {'baseline': baseline['algorithm'], 'cold_difference_bytes': initial,
            'warm_difference_bytes': marginal, 'strict_saving_sweep_count_interval': interval}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    scripts = wallet_scripts()
    results = []
    for alg in (*ALGS, compact_uov()):
        print('Measuring ' + alg, file=sys.stderr, flush=True)
        results.append(measure(alg, scripts))
    print(json.dumps({
        'status': 'PASS', 'cpu': cpu, 'machine': platform.machine(), 'liboqs': oqs.oqs_version(),
        'results': results, 'uov_delivery_crossovers': [crossover(results[-1], row) for row in results[:-1]],
        'interpretation': 'Intervals project total delivered bytes for one initially empty receiver, one unchanged owner set, fixed-length payments and no intervening eviction. [] means no strict saving and a null upper endpoint means unbounded. Each complete cache loss incurs the reported refill cost. Repeated enrollment and funding scripts link the rounds.',
        'scope': 'Synthetic disjoint P2WPKH prevouts and separately authenticated owner bindings. Packets include the complete unsigned transaction, envelope and detached approvals. Funding traffic, authentication of enrollment records, ordinary Bitcoin witnesses and network IO are excluded. Verification includes context hashing, key binding, stock signature checks and cold cache construction. Signer timings describe the host CPU.'
    }, sort_keys=True))


if __name__ == '__main__':
    main()
