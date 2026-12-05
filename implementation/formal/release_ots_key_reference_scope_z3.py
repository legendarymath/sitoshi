"""Check the signing-policy boundary for a candidate one-time Bitcoin signer.

This model starts after key-reference resolution and sighash construction.
The 16-input fixtures use synthetic distinct digests. They do not establish
which Bitcoin sighash modes yield distinct digests. Ledger transitions assume
atomic, durable storage shared by all copies of the signer. An exact retry
returns the stored signature without invoking the signer again.
"""

import hashlib
import json

import z3


EMPTY = -1
INPUTS = 16


def check(name, expected, *conditions):
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(*conditions)
    actual = solver.check()
    if actual != expected:
        detail = solver.reason_unknown() if actual == z3.unknown else str(actual)
        raise RuntimeError(f'{name}: expected {expected}, got {detail}')


def prove_transition():
    key, other, digest = z3.Ints('key other digest')
    ledger = z3.Array('ledger', z3.IntSort(), z3.IntSort())
    previous = ledger[key]
    fresh = previous == EMPTY
    cached = previous == digest
    accepted = z3.Or(fresh, cached)
    updated = z3.If(fresh, z3.Store(ledger, key, digest), ledger)
    domain = digest >= 0
    check('fresh request records its digest', z3.unsat, domain, fresh,
          updated[key] != digest)
    check('a different key keeps its binding', z3.unsat, domain, other != key,
          updated[other] != ledger[other])
    check('a bound key cannot accept a different digest', z3.unsat, domain,
          previous >= 0, previous != digest, accepted)
    check('an exact retry takes only the cached branch', z3.unsat, domain,
          previous == digest, z3.Or(fresh, z3.Not(cached), updated != ledger))


def resolve(items):
    keys = []
    for kind, value in items:
        if kind == 'key':
            keys.append(value)
        elif kind == 'ref' and 0 <= value < len(keys) and items[value][0] == 'key':
            keys.append(keys[value])
        else:
            raise ValueError('expected a disclosure or a reference to an earlier disclosure')
    return keys


def policy_result(keys, digests):
    # Admission is satisfiable exactly when each key can be bound to one digest.
    binding = z3.Array('binding', z3.IntSort(), z3.IntSort())
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(*(binding[key] == digest for key, digest in zip(keys, digests, strict=True)))
    result = solver.check()
    if result == z3.unknown:
        raise RuntimeError(solver.reason_unknown())
    return result == z3.sat


def run():
    prove_transition()
    digests = [int.from_bytes(hashlib.sha256(b'sitoshi/ots/fixture/' + bytes([i])).digest(), 'big')
               for i in range(INPUTS)]
    if len(set(digests)) != INPUTS:
        raise RuntimeError('fixture digests must be distinct')
    admitted = []
    for count in range(1, INPUTS + 1):
        full = [('key', i % count) for i in range(INPUTS)]
        refs = [item if i < count else ('ref', i % count) for i, item in enumerate(full)]
        full_keys, ref_keys = resolve(full), resolve(refs)
        if full_keys != ref_keys or sum(kind == 'ref' for kind, _ in refs) != INPUTS - count:
            raise RuntimeError(f'key-reference fixture mismatch at {count} keys')
        for keys in (full_keys, ref_keys):
            if policy_result(keys, digests) != (count == INPUTS):
                raise RuntimeError(f'unexpected distinct-digest result at {count} keys')
            repeated = [digests[key] for key in keys]
            if not policy_result(keys, repeated):
                raise RuntimeError(f'cached-digest control rejected at {count} keys')
        if policy_result(ref_keys, digests):
            admitted.append(count)
    print(json.dumps({'inputs': INPUTS, 'distinct_fixture_digests': len(set(digests)),
                      'admitted_key_counts_for_distinct_digests': admitted,
                      'encodings_checked': ['full disclosure', 'earlier disclosure reference'],
                      'atomic_ledger_transition': 'proved', 'cached_digest_control': 'passed'},
                     sort_keys=True))


if __name__ == '__main__':
    run()
