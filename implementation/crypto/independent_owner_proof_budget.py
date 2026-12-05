"""Measure the witness-byte budget available to an independent-owner proof.

The baseline carries each owner's public key and signature. The candidate carries
one opaque proof field on the first input. Public keys either remain on the wire
or become private proof witnesses opened against already available commitments.
The verifier either derives the statement digest or receives and checks a digest
field as well. All four cases assume unchanged funding commitments and unchanged
transaction fields outside the measured witness stacks. Empty stacks and the
proof carrier are accounting fixtures, not activated Bitcoin spend paths.

Every baseline signature is generated and verified with liboqs. Zero-filled
candidate bytes exercise serialization only. No STARK, proof verifier, circuit,
consensus charge, hardware signer or Bitcoin script interpreter runs here.
"""

import hashlib
import json
import platform
import statistics
import time
from dataclasses import dataclass
from pathlib import Path

import oqs


SCENARIO_PROOF_BYTES = 45000
# Profile widths come from the Turn 34 wire receipt. Cohort sizes are test inputs.
PROFILES = (
    ('ML-DSA-44', ('ML-DSA-44',), 1312, 2420, 32),
    ('Falcon-padded-512', ('Falcon-padded-512',), 897, 666, 80),
    ('SLH-DSA-SHA2-128s', ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SLH-DSA-PURE-SHA2-128s'), 32, 7856, 8),
)


def compact(n):
    if n < 0:
        raise ValueError('negative CompactSize')
    if n < 253:
        return bytes([n])
    if n <= 0xffff:
        return b'\xfd' + n.to_bytes(2, 'little')
    if n <= 0xffffffff:
        return b'\xfe' + n.to_bytes(4, 'little')
    return b'\xff' + n.to_bytes(8, 'little')


def field(data):
    return compact(len(data)) + data


def stack(items):
    return compact(len(items)) + b''.join(field(item) for item in items)


def digest(data):
    return hashlib.sha256(data).digest()


@dataclass(frozen=True)
class Owner:
    key: bytes
    message: bytes
    signature: bytes


def statement(profile, owners):
    # The fixture verifier already has the ordered commitments and messages.
    # Length-prefix the profile and bind the cohort size and input order.
    rows = b''.join(digest(owner.key) + owner.message for owner in owners)
    return digest(b'Sitoshi/independent-owner/statement/v1\x00' + field(profile.encode()) + compact(len(owners)) + rows)


def make_owners(mechanism, key_width, sig_width, count):
    owners = []
    for index in range(count):
        with oqs.Signature(mechanism) as signer:
            key = bytes(signer.generate_keypair())
            message = digest(b'Sitoshi/independent-owner/message/v1\x00' + field(mechanism.encode()) + compact(index) + digest(key))
            signature = bytes(signer.sign(message))
        assert (len(key), len(signature)) == (key_width, sig_width)
        owners.append(Owner(key, message, signature))
    assert len({owner.key for owner in owners}) == count
    assert len({owner.message for owner in owners}) == count
    with oqs.Signature(mechanism) as verifier:
        for index, owner in enumerate(owners):
            neighbor = owners[(index + 1) % count]
            assert verifier.verify(owner.message, owner.signature, owner.key)
            assert not verifier.verify(neighbor.message, owner.signature, owner.key)
            assert not verifier.verify(owner.message, owner.signature, neighbor.key)
        samples = []
        for _ in range(5):
            start = time.process_time_ns()
            for owner in owners:
                assert verifier.verify(owner.message, owner.signature, owner.key)
            samples.append(time.process_time_ns() - start)
    assert statement(mechanism, owners) != statement(mechanism, owners[::-1])
    return owners, samples


def candidate_wire(owners, proof_bytes, keep_keys, explicit_digest, root):
    # Use actual stack and field prefixes, including a count for every input.
    records = []
    for index, owner in enumerate(owners):
        items = [owner.key] if keep_keys else []
        if index == 0:
            items.append(bytes(proof_bytes))
            if explicit_digest:
                items.append(root)
        records.append(stack(items))
    return b''.join(records)


def max_payload_for_saving(baseline, fixed_bytes):
    # fixed_bytes excludes both the proof payload and its CompactSize prefix.
    # A tie earns no savings. Return None if even an empty field cannot win.
    budget = baseline - fixed_bytes - 1
    if budget < 1:
        return None
    low, high = 0, budget
    while low < high:
        mid = (low + high + 1) // 2
        if len(compact(mid)) + mid <= budget:
            low = mid
        else:
            high = mid - 1
    return low


def measure_layout(profile, owners, keep_keys, explicit_digest):
    crossover = None
    previous = None
    for n in range(1, len(owners) + 1):
        cohort = owners[:n]
        root = statement(profile, cohort)
        baseline = sum(len(stack([owner.key, owner.signature])) for owner in cohort)
        empty = candidate_wire(cohort, 0, keep_keys, explicit_digest, root)
        fixed = len(empty) - len(field(b''))
        ceiling = max_payload_for_saving(baseline, fixed)
        assert ceiling is not None
        # Independently serialize both sides of the exact strict-saving boundary.
        assert len(candidate_wire(cohort, ceiling, keep_keys, explicit_digest, root)) < baseline
        assert len(candidate_wire(cohort, ceiling + 1, keep_keys, explicit_digest, root)) >= baseline
        scenario = len(candidate_wire(cohort, SCENARIO_PROOF_BYTES, keep_keys, explicit_digest, root))
        saved = baseline - scenario
        assert (saved > 0) == (SCENARIO_PROOF_BYTES <= ceiling)
        row = {'owners': n, 'individual_witness_B': baseline, 'scenario_witness_B': scenario, 'scenario_saving_B': saved, 'max_proof_payload_for_strict_saving_B': ceiling}
        if crossover is None and saved > 0:
            crossover = {'preceding_prefix': previous, 'first_smaller_prefix': row}
        previous = row
    return {'public_keys': 'serialized' if keep_keys else 'opened_inside_proof', 'statement_digest': 'serialized_and_checked' if explicit_digest else 'derived', 'scenario_crossover': crossover, 'last_tested_prefix': previous}


def main():
    assert __debug__, 'Run without Python -O so all verification checks execute'
    for n, width in ((0, 1), (252, 1), (253, 3), (65535, 3), (65536, 5)):
        assert len(compact(n)) == width
        size = len(field(bytes(n)))
        assert max_payload_for_saving(size + 1, 0) == n
    enabled = set(oqs.get_enabled_sig_mechanisms())
    version_fn = getattr(oqs, 'oqs_version', None)
    print(json.dumps({'source_sha256': digest(Path(__file__).read_bytes()).hex(), 'python': platform.python_version(), 'machine': platform.machine(), 'liboqs': version_fn() if callable(version_fn) else 'unreported', 'scenario_proof_payload_B': SCENARIO_PROOF_BYTES}), flush=True)
    for label, aliases, key_width, sig_width, count in PROFILES:
        mechanism = next((name for name in aliases if name in enabled), None)
        if mechanism is None:
            raise RuntimeError(f'Required profile {label} unavailable. Enabled mechanisms: {sorted(enabled)}')
        owners, samples = make_owners(mechanism, key_width, sig_width, count)
        layouts = [measure_layout(mechanism, owners, keep, explicit) for keep in (True, False) for explicit in (False, True)]
        print(json.dumps({'profile': label, 'mechanism': mechanism, 'independent_owners': count, 'pk_B': len(owners[0].key), 'sig_B': len(owners[0].signature), 'baseline_verify_cohort_host_cpu_ns': samples, 'median_host_cpu_ns_per_individual_check': statistics.median(samples) / count, 'layouts': layouts}, sort_keys=True), flush=True)
    print('PASS independent keys, message and key controls, witness framing and strict proof-size boundaries')


if __name__ == '__main__':
    main()
