import hashlib
import json
import os
import statistics
import struct
import time
from collections import Counter
from contextlib import ExitStack

import oqs
import z3


OWNERS = 256
MASK_BYTES = OWNERS // 8
CAP = 49999
MAGIC = b'SRB1'
DOMAIN = b'Sitoshi/Survey/roster-bitmap/v1\x00'
EARLIER = {'Falcon-padded-512', 'MAYO-2', 'OV-Is-pkc', 'SQIsign-p324-3'} | {
    f'QRUOV-1q{q}L{degree}-{backend}' for q, degree in
    [(127, 10), (127, 3), (31, 10), (31, 3), (7, 10)] for backend in ('aes', 'shake')}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + struct.pack('<I', n)


def field(data):
    return compact(len(data)) + data


def fixture():
    coins = []
    for i in range(OWNERS):
        outpoint = sha(b'funding' + struct.pack('<I', i)) + bytes(4)
        script = b'\x00\x14' + sha(b'owner script' + outpoint)[:20]
        coins.append((outpoint, 20000 + i, script))
    inputs = b''.join(outpoint + b'\x00\xfd\xff\xff\xff' for outpoint, _, _ in coins)
    payout = struct.pack('<Q', sum(v for _, v, _ in coins) - 2000)
    output_script = b'\x00\x14' + sha(b'destination')[:20]
    tx = struct.pack('<I', 2) + compact(OWNERS) + inputs + b'\x01' + payout + field(output_script) + bytes(4)
    return coins, tx


def inventory():
    rows = {}
    excluded = {}
    for name in sorted(oqs.get_enabled_sig_mechanisms()):
        if any(word in name.upper() for word in ('XMSS', 'LMS', 'HSS')):
            excluded[name] = 'stateful family'
            continue
        with oqs.Signature(name) as verifier:
            d = verifier.details
            if int(d['claimed_nist_level']) < 1 or not d['is_euf_cma']:
                excluded[name] = 'outside metadata filter'
                continue
            rows[name] = (int(d['length_public_key']), int(d['length_signature']))
    require(EARLIER.issubset(rows), 'missing baseline suites: ' + str(sorted(EARLIER - rows.keys())))
    return rows, excluded


def choices(rows):
    # A cached key costs its raw length in prior storage. An inline key costs wire bytes.
    # For equal cost pairs retain the first name in lexical order, for reproducibility.
    unique = {}
    for name, (pk, sig) in sorted(rows.items()):
        for inline in (False, True):
            prior, wire = (0, pk + sig) if inline else (pk, sig)
            unique.setdefault((prior, wire), (name, inline))
    best_wire = None
    kept = []
    for (prior, wire), (name, inline) in sorted(unique.items()):
        if best_wire is None or wire < best_wire:
            kept.append((name, inline, prior, wire))
            best_wire = wire
    return kept


def solve(rows, tx_size):
    options = choices(rows)
    counts = [z3.Int(f'count_{i}') for i in range(len(options))]
    prior = z3.Sum([n * opt[2] for n, opt in zip(counts, options)])
    fixed = len(MAGIC) + tx_size + 2 * MASK_BYTES
    wire = fixed + z3.Sum([n * opt[3] for n, opt in zip(counts, options)])
    rules = [z3.Sum(counts) == OWNERS, wire <= CAP] + [n >= 0 for n in counts]
    opt = z3.Optimize()
    opt.add(*rules)
    opt.minimize(prior)
    opt.minimize(wire)
    require(opt.check() == z3.sat, 'no feasible allocation')
    model = opt.model()
    minimum = model.eval(prior).as_long()
    size = model.eval(wire).as_long()
    check = z3.Solver()
    check.add(*rules, prior < minimum)
    require(check.check() == z3.unsat, 'strictly smaller storage was not ruled out')
    plan = []
    for n, (name, inline, _, _) in zip(counts, options):
        plan.extend([(name, inline)] * model.eval(n).as_long())
    return plan, {'prior_raw_key_bytes': minimum, 'packet_bytes': size,
                  'strictly_lower_storage_query': 'unsat', 'eligible_suite_count': len(rows),
                  'allocation': [{'suite': name, 'inline': inline, 'owners': count}
                                 for (name, inline), count in Counter(plan).items()]}


def mask(flags):
    require(len(flags) == OWNERS, 'bitmap arity')
    return sum(int(flag) << i for i, flag in enumerate(flags)).to_bytes(MASK_BYTES, 'little')


def slot(signature, capacity):
    require(0 < len(signature) <= capacity, 'signature capacity')
    if len(signature) == capacity:
        return signature
    return signature + b'\x01' + bytes(capacity - len(signature) - 1)


def unslot(data, short):
    if not short:
        return data
    marked = data.rstrip(b'\x00')
    if len(marked) < 2 or marked[-1] != 1:
        raise ValueError('short signature delimiter')
    return marked[:-1]


def signed_context(tx, records):
    h = hashlib.sha256(DOMAIN + field(tx) + compact(len(records)))
    for outpoint, amount, script, suite, key_id in records:
        h.update(outpoint + struct.pack('<Q', amount) + field(script) + field(suite.encode('ascii')) + key_id)
    return h.digest()


def verify(packet, tx, records, cache, suites, verifiers):
    # Caller supplies its expected transaction and its authenticated records in input order.
    # The two maps describe transport only. They confer no authority to select a different key.
    if len(records) != OWNERS or not packet.startswith(MAGIC + tx):
        return False
    pos = len(MAGIC) + len(tx)
    if len(packet) < pos + 2 * MASK_BYTES:
        return False
    inline_map = int.from_bytes(packet[pos:pos + MASK_BYTES], 'little')
    pos += MASK_BYTES
    short_map = int.from_bytes(packet[pos:pos + MASK_BYTES], 'little')
    pos += MASK_BYTES
    digest = signed_context(tx, records)
    for i, (_, _, _, name, key_id) in enumerate(records):
        pk_len, capacity = suites[name]
        if inline_map >> i & 1:
            key = packet[pos:pos + pk_len]
            pos += pk_len
        else:
            key = cache.get((name, key_id), b'')
        if len(key) != pk_len or sha(key) != key_id or pos + capacity > len(packet):
            return False
        try:
            sig = unslot(packet[pos:pos + capacity], short_map >> i & 1)
        except ValueError:
            return False
        pos += capacity
        if not verifiers[name].verify(digest, sig, key):
            return False
    return pos == len(packet)


def codec_checks():
    for cap in (2, 17, 256):
        for length in range(1, cap + 1):
            for last in (0, 1, 255):
                raw = bytes(length - 1) + bytes([last])
                encoded = slot(raw, cap)
                require(len(encoded) == cap and unslot(encoded, length < cap) == raw, 'codec round trip')
    for malformed in (bytes(8), b'\x01' + bytes(7), b'abc\x02' + bytes(4)):
        try:
            unslot(malformed, True)
        except ValueError:
            continue
        raise RuntimeError('invalid delimiter accepted')


def measure(plan, result, suites, coins, tx):
    records, keys, signatures, cache = [], [], [], {}
    with ExitStack() as stack:
        signers = []
        verifiers = {name: stack.enter_context(oqs.Signature(name)) for name, _ in sorted(set(plan))}
        for (outpoint, amount, script), (name, inline) in zip(coins, plan):
            signer = stack.enter_context(oqs.Signature(name))
            key = signer.generate_keypair()
            require(len(key) == suites[name][0], 'unexpected public key width')
            key_id = sha(key)
            keys.append(key)
            signers.append(signer)
            records.append((outpoint, amount, script, name, key_id))
            if not inline:
                cache[name, key_id] = key
        require(len(set(keys)) == OWNERS, 'repeated key')
        digest = signed_context(tx, records)
        signatures = [signer.sign(digest) for signer in signers]
        short = [len(sig) < suites[name][1] for sig, (name, _) in zip(signatures, plan)]
        packet = bytearray(MAGIC + tx + mask([inline for _, inline in plan]) + mask(short))
        for key, sig, (name, inline) in zip(keys, signatures, plan):
            if inline:
                packet.extend(key)
            packet.extend(slot(sig, suites[name][1]))
        packet = bytes(packet)
        require(len(packet) == result['packet_bytes'] <= CAP, 'wire count')
        require(sum(map(len, cache.values())) == result['prior_raw_key_bytes'], 'cache count')
        def valid(data=packet, expected=tx, roster=records, stored=cache):
            return verify(data, expected, roster, stored, suites, verifiers)
        require(valid(), 'stock signature verification')
        samples = []
        for _ in range(5):
            start = time.thread_time_ns()
            ok = valid()
            elapsed = time.thread_time_ns() - start
            require(ok, 'timed verification')
            samples.append(elapsed)
        first = records[0]
        wrong_amount = [(first[0], first[1] + 1, *first[2:]), *records[1:]]
        changed_tx = tx[:-4] + b'\x01\x00\x00\x00'
        changed_packet = MAGIC + changed_tx + packet[len(MAGIC) + len(tx):]
        controls = {'new_locktime_with_same_signatures': not valid(changed_packet, changed_tx),
                    'changed_amount': not valid(roster=wrong_amount), 'truncated': not valid(packet[:-1]),
                    'trailing': not valid(packet + b'\x00'),
                    'swapped_owner_records': not valid(roster=[records[1], records[0], *records[2:]])}
        broken = bytearray(packet)
        broken[len(MAGIC) + len(tx)] ^= 1
        controls['changed_delivery_bit'] = not valid(bytes(broken))
        key_cache = dict(cache)
        if key_cache:
            entry = next(iter(key_cache))
            key_cache[entry] = bytes(len(key_cache[entry]))
            controls['wrong_cached_key'] = not valid(stored=key_cache)
        require(all(controls.values()), str(controls))
        result.update({'packet_sha256': sha(packet).hex(), 'one_core_thread_ns': samples,
                       'median_verify_ms': statistics.median(samples) / 1e6, 'short_signatures': sum(short),
                       'signature_capacity_padding_bytes': sum(suites[name][1] - len(sig) for (name, _), sig in zip(plan, signatures)),
                       'actual_raw_signature_bytes': sum(map(len, signatures)), 'negative_controls': controls,
                       'roster_bytes_in_signed_context': sum(36 + 8 + len(field(s)) + len(field(n.encode('ascii'))) + 32 for _, _, s, n, _ in records)})


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    codec_checks()
    suites, excluded = inventory()
    coins, tx = fixture()
    earlier_plan, earlier = solve({name: suites[name] for name in EARLIER}, len(tx))
    plan, expanded = solve(suites, len(tx))
    require(expanded['prior_raw_key_bytes'] <= earlier['prior_raw_key_bytes'] < 6973108, 'matched storage improvement gate')
    print(json.dumps({'stage': 'allocations', 'earlier': earlier, 'expanded': expanded}), flush=True)
    measure(earlier_plan, earlier, suites, coins, tx)
    if plan == earlier_plan:
        expanded['same_verified_allocation_as_earlier_suite_list'] = True
    else:
        measure(plan, expanded, suites, coins, tx)
    print(json.dumps({'status': 'PASS', 'cpu': cpu, 'unsigned_transaction_bytes': len(tx),
                      'earlier_suites_with_new_encoding': earlier, 'expanded_catalog_with_new_encoding': expanded,
                      'prior_bytes_saved_by_encoding_vs_turn_1129': 6973108 - earlier['prior_raw_key_bytes'],
                      'additional_prior_bytes_saved_by_expanded_catalog': earlier['prior_raw_key_bytes'] - expanded['prior_raw_key_bytes'],
                      'eligible_suite_key_and_capacity_bytes': suites, 'excluded': excluded,
                      'scope': 'Detached benchmark at 256 independent owners. Each owner relies on its own enrolled suite. The optimizer counts raw cached public keys and the complete unsigned transaction plus packet. The receiver separately authenticates the ordered funding records. Measurements exclude enrollment delivery, signing, ordinary Bitcoin witnesses and network I/O. Library security metadata is a selection filter. Security review and device suitability remain separate.'}, sort_keys=True))


if __name__ == '__main__':
    main()
