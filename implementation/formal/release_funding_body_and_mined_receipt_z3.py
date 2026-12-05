"""Verify cross-role funding-byte reuse and the identity of a Core-confirmed copy."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.4.pdf'
PUBLIC_HASH = 'a007549d3a7e4404e0aaf2657e11b811fb5f5e9bbe91a65c0a5ee16764a8d3a4'
CORE_REPLAY = 'implementation/crypto/sweep_confirmed_funding_body_identity.py'
FEE_REPLAY = 'implementation/formal/release_0103_replacement_fee_z3.py'
MARK = '// release-editor: turn-646-funding-receipt'
NOTE = MARK + '''
== Counting a shared funding transaction and identifying its mined copy

A wallet can encounter the same transaction as a deposit's funding transaction and as the parent of another deposit. For stripped-byte accounting, both roles may refer to one validated, byte-identical stripped body. A receipt identifying the signed copy observed in a block must also retain its witness transaction ID (wtxid) and block association.

Turn 646 tested this distinction with Bitcoin Core 28. Two admissible encodings of the funding transaction occupied 205 and 206 signed bytes. Both had the same transaction ID (txid) and the same 137-byte stripped body. Their witness IDs differed. Counting stripped bodies separately in each role gave 462 bytes across the fixture. Sharing the funding body gave 325 bytes. Core identified which signed copy appeared in the mined block.

These measurements concern wallet transport and confirmation records. The v0.5 enrollment decision still requires the Architect's frozen signer to apply S23-c to chained funding and pass its enrollment gate. Public v0.4 specifies R8.
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def replay(path, key):
    run = subprocess.run([sys.executable, '-B', path], cwd=ROOT, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=150)
    if run.returncode:
        raise RuntimeError(f'{path} exited {run.returncode}\n{run.stdout[-3000:]}')
    decoder = json.JSONDecoder()
    for line in reversed(run.stdout.splitlines()):
        try:
            row = decoder.decode(line)
        except ValueError:
            continue
        if isinstance(row, dict) and key in row:
            return row
    raise ValueError(f'{path} returned no result containing {key}')


def check_core(row):
    expected = {'result': 'PASS', 'core': '/Satoshi:28.0.0/', 'admissible_funding_encodings': 2,
                'confirmed_transactions_checked': 3, 'funding_default_wire_bytes': 205,
                'funding_all_wire_bytes': 206, 'per_role_stripped_bytes': 462,
                'distinct_stripped_bytes': 325, 'reusable_stripped_funding_bytes': 137}
    for key, value in expected.items():
        require(row.get(key) == value, f'Core replay changed {key}: {row.get(key)!r}')
    for key in ('confirmation_block', 'funding_txid', 'mined_wtxid', 'alternate_wtxid'):
        require(len(row[key]) == 64 and len(bytes.fromhex(row[key])) == 32, f'invalid {key}')
    require(row['mined_wtxid'] != row['alternate_wtxid'], 'witness identities collapsed')
    require(row['per_role_stripped_bytes'] - row['distinct_stripped_bytes'] ==
            row['reusable_stripped_funding_bytes'], 'stripped-byte totals disagree')
    return expected


def check_fee_family():
    row = replay(FEE_REPLAY, 'fixed_family_z3')
    require(row['external_replay'] == 'implementation/formal/migration_destination_binding_z3.py',
            'missing external migration proof replay')
    results = row['fixed_family_z3']
    for key, expected in [('exact_cap_reachable', 'sat'), ('one_sat_over', 'unsat'),
                          ('arbitrary_next_request', 'unsat')]:
        require(results.get(key) == expected, f'SIT-BIP-0103 fee proof changed: {key}')
    return results


def check_accounting():
    # An ID here denotes an already validated stripped byte string. Equal IDs have equal lengths.
    # The model begins with any set of previously counted bodies and makes no hash-security claim.
    seen = z3.Const('seen', z3.SetSort(z3.IntSort()))
    a, b, size_a, size_b = z3.Ints('a b size_a size_b')
    constraints = [size_a > 0, size_b > 0, z3.Implies(a == b, size_a == size_b)]

    def charge(cache, body, size):
        return z3.If(z3.IsMember(body, cache), 0, size)

    def visit(first, first_size, second, second_size):
        after_first = z3.SetAdd(seen, first)
        cost = charge(seen, first, first_size) + charge(after_first, second, second_size)
        return cost, z3.SetAdd(after_first, second)

    ab, seen_ab = visit(a, size_a, b, size_b)
    ba, seen_ba = visit(b, size_b, a, size_a)
    fresh = z3.And(z3.Not(z3.IsMember(a, seen)), z3.Not(z3.IsMember(b, seen)))
    cases = [
        ('role_order_changes_total_or_cache', z3.Or(ab != ba, seen_ab != seen_ba), z3.unsat),
        ('same_body_charged_again', z3.And(a == b, ab != charge(seen, a, size_a)), z3.unsat),
        ('distinct_fresh_body_omitted', z3.And(a != b, fresh, ab != size_a + size_b), z3.unsat),
        ('fresh_shared_137_byte_body_reachable', z3.And(fresh, a == b, size_a == 137, ab == 137), z3.sat),
        ('two_fresh_distinct_bodies_reachable', z3.And(fresh, a != b, ab == size_a + size_b), z3.sat),
    ]
    result = {}
    for name, query, expected in cases:
        solver = z3.Solver()
        solver.set(timeout=10000)
        solver.add(*constraints, query)
        actual = solver.check()
        require(actual == expected, f'{name}: {actual} (expected {expected})')
        result[name] = str(actual)
    return result


def archive(record):
    original = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in original else '\n'
    section = NOTE.replace('\n', newline).encode('utf-8')
    present = MARK.encode() in original
    if present:
        require(original.count(MARK.encode()) == 1 and section in original, 'archival section differs')
    candidate = original if present else original + (newline * 2).encode() + section
    with tempfile.TemporaryDirectory() as directory:
        page = Path(directory) / 'funding-receipt.typ'
        pdf = page.with_suffix('.pdf')
        page.write_bytes(section)
        subprocess.run(['typst', 'compile', str(page), str(pdf)], check=True, timeout=45)
        require(pdf.read_bytes().startswith(b'%PDF-'), 'private section render failed')
    require(digest(PUBLIC.read_bytes()) == PUBLIC_HASH, 'public v0.4 checksum mismatch')
    if record and not present:
        temp_name = None
        try:
            with tempfile.NamedTemporaryFile(dir=DRAFT.parent, delete=False) as out:
                temp_name = Path(out.name)
                out.write(candidate)
                out.flush()
                os.fsync(out.fileno())
            os.chmod(temp_name, stat.S_IMODE(DRAFT.stat().st_mode))
            require(DRAFT.read_bytes() == original, 'draft changed during verification')
            os.replace(temp_name, DRAFT)
        finally:
            if temp_name is not None:
                temp_name.unlink(missing_ok=True)
    return {'recorded': record or present, 'section_rendered': True,
            'candidate_sha256': digest(candidate), 'public_v04_sha256': PUBLIC_HASH}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    core = check_core(replay(CORE_REPLAY, 'reusable_stripped_funding_bytes'))
    fees = check_fee_family()
    accounting = check_accounting()
    receipt = archive(args.record)
    print(json.dumps({'result': 'PASS', 'core_fixture': core, 'fixed_family_z3': fees,
                      'body_accounting_z3': accounting, 'archive': receipt,
                      'sources': {p: digest((ROOT / p).read_bytes()) for p in (CORE_REPLAY, FEE_REPLAY)},
                      'scope': 'Validated stripped bodies and a Core-observed mined copy. S23-c signer gate pending.'},
                     sort_keys=True))


if __name__ == '__main__':
    main()
