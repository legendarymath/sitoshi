"""Check the wallet contract for one funded 0414 leaf and measure stateless alternatives.

The backup predates any authorization. The confirmed outpoint still looks unspent.
The earlier owner may have signed offline and kept the transaction private. The
wallet contract permits either of two distinct destinations on a virgin restore.
Give the one-time scheme its most favorable same-intent behavior: an identical
request may replay the exact same authorization. Only distinct intents count.
"""

import hashlib
import itertools
import json
import os
import platform
import statistics
import struct
import time

import oqs
import z3


DESTINATIONS = (0, 1)
PROFILES = {
    'ML-DSA-44': {'mldsa44'},
    'Falcon-padded-512': {'falconpadded512'},
    'SLH-DSA-SHA2-128s': {'slhdsasha2128s', 'slhdsapuresha2128s'},
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def view(mode, prior):
    # The current-record control observes virgin, previously signed A, or B.
    if mode == 'current_record' and prior is not None:
        return 1 + prior
    return 0


def restore_gate(mode):
    supported = (0,) if mode == 'pinned_destination' else DESTINATIONS
    views = 3 if mode == 'current_record' else 1
    cells = list(itertools.product(range(views), DESTINATIONS))
    valid_tables = 0

    # Enumerate wallet decisions, exercise the fresh restore, then exercise
    # every two-request trace reachable from it. No OTS secrets are needed.
    for bits in itertools.product((False, True), repeat=len(cells)):
        allow = dict(zip(cells, bits))
        first_choices = tuple(d for d in DESTINATIONS if allow[0, d])
        if first_choices != supported:
            continue
        for first, second in itertools.permutations(DESTINATIONS):
            if first in first_choices and allow[view(mode, first), second]:
                break
        else:
            valid_tables += 1

    # Separately express initial payment choice and the one-digest invariant.
    solver = z3.Solver()
    permit = z3.Function('permit_' + mode, z3.IntSort(), z3.IntSort(), z3.BoolSort())
    for requested in DESTINATIONS:
        solver.add(permit(view(mode, None), requested) == (requested in supported))
    for signed in supported:
        for requested in DESTINATIONS:
            if requested != signed:
                solver.add(z3.Not(permit(view(mode, signed), requested)))
    result = solver.check()
    require(result in (z3.sat, z3.unsat), 'Z3 returned unknown')
    require((result == z3.sat) == bool(valid_tables), 'enumeration and Z3 disagree')
    require((result == z3.unsat) == (mode == 'stale_free_choice'), 'unexpected restore disposition')
    return {'decision_tables_examined': 1 << len(cells), 'admissible_tables': valid_tables,
            'z3': str(result), 'initial_destination_choices': len(supported)}


def payment_digests():
    # Fixed-width fixture transcript. The outpoint, amount and fee are identical.
    # These are synthetic intent digests, not a Bitcoin consensus sighash vector.
    funding = hashlib.sha256(b'0414 funded outpoint fixture').digest() + struct.pack('<I', 0)
    prefix = b'Sitoshi/restore-choice/v1\x00' + funding + struct.pack('<QQ', 100_000, 99_000)
    scripts = [b'\x51\x20' + hashlib.sha256(label).digest() for label in (b'payee A', b'payee B')]
    digests = [hashlib.sha256(prefix + script).digest() for script in scripts]
    require(digests[0] != digests[1], 'destinations did not produce distinct digests')
    return digests


def compact_size(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + struct.pack('<I', n)


def item_vector(items):
    return compact_size(len(items)) + b''.join(compact_size(len(x)) + x for x in items)


def resolve_names():
    enabled = list(oqs.get_enabled_sig_mechanisms())
    names = {}
    for label, aliases in PROFILES.items():
        matches = [s for s in enabled if ''.join(c.lower() for c in s if c.isalnum()) in aliases]
        require(len(matches) == 1, f'{label}: expected one exact mechanism, found {matches}')
        names[label] = matches[0]
    return names


def bench_algorithm(name, digests):
    sign_times = []
    verify_times = []
    sizes = set()
    for fixture in range(4):
        with oqs.Signature(name) as original:
            public = original.generate_keypair()
            backup = bytes(original.export_secret_key())
        # End the original context before restoring. Each destination starts
        # in its own fresh liboqs context with the identical serialized key.
        order = DESTINATIONS if fixture % 2 == 0 else tuple(reversed(DESTINATIONS))
        for destination in order:
            with oqs.Signature(name, secret_key=backup) as restored:
                start = time.thread_time_ns()
                signature = restored.sign(digests[destination])
                sign_times.append(time.thread_time_ns() - start)
            with oqs.Signature(name) as verifier:
                start = time.thread_time_ns()
                accepted = verifier.verify(digests[destination], signature, public)
                verify_times.append(time.thread_time_ns() - start)
                require(accepted, f'{name}: restored signature failed')
                require(not verifier.verify(digests[1 - destination], signature, public),
                        f'{name}: signature accepted for the other destination')
            sizes.add((len(backup), len(public), len(signature), len(item_vector([public, signature]))))
    require(len(sizes) == 1, f'{name}: unexpected variable lengths {sizes}')
    private_b, public_b, signature_b, vector_b = sizes.pop()
    return {'mechanism': name, 'independent_keypairs': 4, 'restored_authorizations': len(sign_times),
            'wrong_destination_rejections': len(sign_times), 'expanded_private_backup_B': private_b,
            'public_key_B': public_b, 'signature_B': signature_b, 'framed_key_and_signature_B': vector_b,
            'sign_thread_ns': sign_times, 'verify_thread_ns': verify_times,
            'median_sign_ms': statistics.median(sign_times) / 1e6,
            'median_verify_ms': statistics.median(verify_times) / 1e6}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    modes = ('stale_free_choice', 'current_record', 'pinned_destination')
    models = {mode: restore_gate(mode) for mode in modes}
    digests = payment_digests()
    rows = {label: bench_algorithm(name, digests) for label, name in resolve_names().items()}
    print(json.dumps({'status': 'PASS', 'disposition': 'REJECT_STANDALONE_0414_FOR_STALE_FREE_CHOICE',
                      'models': models, 'stateless_controls': rows, 'cpu': cpu,
                      'machine': platform.machine(), 'python': platform.python_version(),
                      'liboqs': oqs.oqs_version(), 'z3': z3.get_version_string(),
                      'intent_digests_hex': [d.hex() for d in digests],
                      'scope': 'One funded leaf, one prior unbroadcast authorization, no surviving record of it. The current-record control assumes an accurate record. The pinned control permits only one destination from the outset. The liboqs panel uses expanded private keys and synthetic payment intents. Timing covers same-thread host API calls after context creation. The two-item vector excludes script, control block, transaction overhead and consensus charges. Physical wallet RAM, leakage and new consensus pricing are unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
