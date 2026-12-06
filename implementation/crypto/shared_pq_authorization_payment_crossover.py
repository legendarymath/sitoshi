"""Measure transaction-local PQ key disclosure with one authorization per input or key.

Research witness fixture only. The v16 programs, sighashes and witness grammar below
have no deployed Bitcoin validation rule. We omit per-deposit Schnorr checks and
measure serialized weight separately from any proposed consensus verification charge.
"""
import hashlib
import io
import json
import os
import platform
import re
import statistics
import struct
import time
from contextlib import ExitStack

import oqs


SCHEMES = {
    'MAYO-2': ('MAYO-2',),
    'MAYO-1': ('MAYO-1',),
    'Falcon-padded-512': ('Falcon-padded-512',),
    'ML-DSA-44': ('ML-DSA-44',),
    'SLH-DSA-SHA2-128s': ('SLH-DSA-SHA2-128s', 'SLH-DSA-PURE-SHA2-128s',
                          'SLH-DSA-SHA2-128s-PURE'),
}
SHAPES = ((5, 1), (9, 2), (10, 2), (12, 2), (13, 2), (3, 3))
MODES = ('input', 'key')
VERSION = struct.pack('<I', 2)
LOCKTIME = bytes(4)
SEQUENCE = bytes.fromhex('fdffffff')
DEST = b'\x00\x14' + hashlib.sha256(b'payee').digest()[:20]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def resolve():
    def norm(name):
        return re.sub('[^a-z0-9]', '', name.lower())
    available = tuple(oqs.get_enabled_sig_mechanisms())
    chosen = {}
    for label, aliases in SCHEMES.items():
        allowed = {norm(name) for name in aliases}
        matches = [name for name in available if norm(name) in allowed]
        if not matches:
            hints = [name for name in available if any(token in name.lower() for token in ('128s', 'mayo', 'falcon', 'ml-dsa-44'))]
            raise RuntimeError(f'{label} unavailable; related installed names: {hints}')
        chosen[label] = next((name for name in aliases if name in matches), sorted(matches)[0])
    return chosen


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 0xffffffff:
        return b'\xfe' + struct.pack('<I', n)
    return b'\xff' + struct.pack('<Q', n)


def field(data):
    return compact(len(data)) + data


def take(reader, n):
    data = reader.read(n)
    require(len(data) == n, 'truncated witness')
    return data


def read_size(reader, limit):
    first = take(reader, 1)[0]
    if first < 253:
        value = first
    else:
        encoded = take(reader, {253: 2, 254: 4, 255: 8}[first])
        value = int.from_bytes(encoded, 'little')
        require(compact(value) == bytes([first]) + encoded, 'noncanonical length')
    require(value <= limit, 'fixture size limit')
    return value


def tag(label, data):
    domain = hashlib.sha256(('Sitoshi/Survey/shared-auth/' + label).encode()).digest()
    return hashlib.sha256(domain + domain + data).digest()


def program(scheme, pk):
    return b'\x60\x20' + tag('key', field(scheme.encode()) + field(pk))


def body(points, dest):
    vin = b''.join(p + b'\x00' + SEQUENCE for p in points)
    output_value = len(points) * 100000 - 1000
    return compact(len(points)) + vin + b'\x01' + struct.pack('<Q', output_value) + field(dest)


def payment_digest(scheme, mode, txbody, points, coins):
    prevouts = b''.join(struct.pack('<Q', coins[p][0]) + field(coins[p][1]) for p in points)
    return tag('payment', field(scheme.encode()) + field(mode.encode()) + VERSION + txbody + LOCKTIME + prevouts)


def message(root, mode, script, i):
    return tag('authorization', root + field(script) + (struct.pack('<I', i) if mode == 'input' else b''))


def encode(stacks):
    return b''.join(compact(len(stack)) + b''.join(field(item) for item in stack) for stack in stacks)


def make_stacks(scheme, mode, points, coins, txbody, keys, signers, assignments):
    root = payment_digest(scheme, mode, txbody, points, coins)
    seen = set()
    stacks = []
    for i, k in enumerate(assignments):
        stack = []
        if k not in seen:
            stack.append(keys[k])
        if mode == 'input' or k not in seen:
            stack.append(signers[k].sign(message(root, mode, coins[points[i]][1], i)))
        seen.add(k)
        stacks.append(stack)
    return stacks


def verify(scheme, mode, points, coins, txbody, witness, verifier):
    reader = io.BytesIO(witness)
    disclosed = {}
    root = payment_digest(scheme, mode, txbody, points, coins)
    try:
        for i, p in enumerate(points):
            script = coins[p][1]
            first = script not in disclosed
            needs_sig = first or mode == 'input'
            if read_size(reader, 2) != int(first) + int(needs_sig):
                return False
            if first:
                pk = take(reader, read_size(reader, 16384))
                if len(pk) != verifier.details['length_public_key'] or program(scheme, pk) != script:
                    return False
                disclosed[script] = pk
            if needs_sig:
                sig = take(reader, read_size(reader, 16384))
                if len(sig) != verifier.details['length_signature']:
                    return False
                if not verifier.verify(message(root, mode, script, i), sig, disclosed[script]):
                    return False
        return reader.read(1) == b''
    except ValueError:
        return False


def run_scheme(scheme, native):
    rows = []
    with ExitStack() as active:
        verifier = active.enter_context(oqs.Signature(native))
        signers = [active.enter_context(oqs.Signature(native)) for _ in range(3)]
        keys = [signer.generate_keypair() for signer in signers]
        scripts = [program(scheme, pk) for pk in keys]
        require(len(set(scripts)) == 3, 'fixture key generation')
        for n, d in SHAPES:
            assignments = [i % d for i in range(n)]
            points = [tag('fixture-txid', struct.pack('<III', n, d, i)) + bytes(4) for i in range(n)]
            coins = {p: (100000, scripts[k]) for p, k in zip(points, assignments)}
            txbody = body(points, DEST)
            stripped = VERSION + txbody + LOCKTIME
            packets = {}
            for mode in MODES:
                stacks = make_stacks(scheme, mode, points, coins, txbody, keys, signers, assignments)
                witness = encode(stacks)
                check = lambda w, c, b: verify(scheme, mode, points, c, b, w, verifier)
                require(check(witness, coins, txbody), 'honest payment rejected')
                wrong_amount = dict(coins)
                wrong_amount[points[-1]] = (99999, coins[points[-1]][1])
                wrong_key = dict(coins)
                wrong_key[points[0]] = (100000, scripts[1])
                moved = [list(stack) for stack in stacks]
                moved[-1].append(moved[0].pop())
                other_mode = 'input' if mode == 'key' else 'key'
                controls = {
                    'amount': check(witness, wrong_amount, txbody),
                    'destination': check(witness, coins, body(points, DEST[:-1] + bytes([DEST[-1] ^ 1]))),
                    'assignment': check(witness, wrong_key, txbody),
                    'signature_placement': check(encode(moved), coins, txbody),
                    'trailing_item': check(witness + b'\x00', coins, txbody),
                    'policy_domain': verify(scheme, other_mode, points, coins, txbody, witness, verifier),
                }
                require(not any(controls.values()), f'negative control accepted: {controls}')
                sigs = n if mode == 'input' else d
                # Each input contributes one stack-count byte, including empty stacks.
                pk_field = len(field(keys[0]))
                sig_field = len(field(stacks[0][-1]))
                require(len(witness) == n + d * pk_field + sigs * sig_field, 'wire length decomposition')
                full = VERSION + b'\x00\x01' + txbody + witness + LOCKTIME
                packets[mode] = (witness, {'inputs': n, 'distinct_keys': d, 'mode': mode,
                    'signatures': sigs, 'key_field_B': pk_field, 'signature_field_B': sig_field,
                    'stripped_B': len(stripped), 'total_B': len(full), 'wire_WU': 3 * len(stripped) + len(full),
                    'verify_cpu_ns': [], 'rejected_controls': list(controls)})
            for r in range(9):
                for mode in (MODES if r % 2 == 0 else MODES[::-1]):
                    witness, row = packets[mode]
                    start = time.process_time_ns()
                    passed = verify(scheme, mode, points, coins, txbody, witness, verifier)
                    elapsed = time.process_time_ns() - start
                    require(passed, 'timed replay failed')
                    row['verify_cpu_ns'].append(elapsed)
            for _, row in packets.values():
                row['median_verify_us'] = statistics.median(row['verify_cpu_ns']) / 1000
                rows.append(row)
    return rows


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    mechanisms = resolve()
    print(json.dumps({'resolved': mechanisms}), flush=True)
    report = {label: run_scheme(label, native) for label, native in mechanisms.items()}
    differences = []
    for other in ('Falcon-padded-512', 'MAYO-1', 'ML-DSA-44', 'SLH-DSA-SHA2-128s'):
        for m, ref in zip(report['MAYO-2'], report[other], strict=True):
            n, d, mode = m['inputs'], m['distinct_keys'], m['mode']
            require((n, d, mode) == (ref['inputs'], ref['distinct_keys'], ref['mode']), 'unpaired rows')
            delta = m['wire_WU'] - ref['wire_WU']
            expected = d * (m['key_field_B'] - ref['key_field_B']) + m['signatures'] * (m['signature_field_B'] - ref['signature_field_B'])
            require(delta == expected, 'serialized weight differs from field accounting')
            historical = {'Falcon-padded-512': (2031, 429), 'MAYO-1': (1472, 227)}
            if other in historical:
                extra, saving = historical[other]
                require(delta == extra * d - saving * m['signatures'], 'Turn 1421 field sizes changed')
            differences.append({'against': other, 'inputs': n, 'keys': d, 'mode': mode, 'mayo2_minus_other_WU': delta})
    print(json.dumps({'status': 'PASS', 'cpu_affinity': cpu, 'architecture': platform.machine(),
        'liboqs': oqs.oqs_version(), 'mechanisms': mechanisms, 'measurements': report, 'differences': differences,
        'timed_scope': 'Warm public verification, including witness parsing, key commitment and digest construction. One independently generated key pool per scheme.',
        'weight_scope': 'Serialized research witness. Excludes deposit Schnorr signatures and proposed consensus work charges.'}, separators=(',', ':')))


if __name__ == '__main__':
    main()
