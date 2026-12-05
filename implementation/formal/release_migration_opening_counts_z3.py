"""Verify wallet evidence counts for a fixed set of confirmed migration tickets."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_HASH = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
FORMAL_REPLAYS = ('migration_destination_binding_z3.py', 'first_use_input_budget_z3.py')
START = '// BEGIN verified migration opening counts'
END = '// END verified migration opening counts'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def replay(work, relative):
    run = subprocess.run([sys.executable, str(work / relative)], cwd=work,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         text=True, timeout=420)
    if run.returncode:
        raise RuntimeError(f'{relative} exited {run.returncode}\n{run.stdout[-4000:]}')
    return run.stdout


def case_rows(output):
    decoder = json.JSONDecoder()
    rows = []

    def visit(value):
        if isinstance(value, list):
            for item in value:
                visit(item)
        elif isinstance(value, dict):
            if {'case', 'opens', 'timely', 'funding_sizes_baseline_then_sealed'} <= value.keys():
                rows.append(value)
            else:
                for item in value.values():
                    visit(item)

    offset = 0
    while offset < len(output):
        if output[offset] in '[{':
            try:
                value, end = decoder.raw_decode(output, offset)
            except json.JSONDecodeError:
                pass
            else:
                visit(value)
                offset = end
                continue
        offset += 1
    return rows


def funding_replay(work):
    rows = case_rows(replay(work, 'implementation/crypto/migration_funding_proof_seal.py'))
    require(any(r['timely'] is True and r['opens'] is True for r in rows), 'missing timely opening')
    require(any(r['timely'] is True and r['opens'] is False for r in rows), 'missing failed opening')
    late = [r for r in rows if r['case'] == 'late']
    require(len(late) == 1 and late[0]['opens'] is True and late[0]['timely'] is False,
            'late control differs from Turn 172')
    sizes = late[0]['funding_sizes_baseline_then_sealed']
    raw, weight, vsize = (sizes[k] for k in ('size', 'weight', 'vsize'))
    require(all(len(pair) == 2 for pair in (raw, weight, vsize)), 'expected paired signed transactions')
    require([(w + 3) // 4 for w in weight] == vsize, 'vsize disagrees with weight')
    # Weight is three times stripped size plus total serialized size. Isolate
    # the added output even if a newly signed witness changes length on replay.
    require(weight[1] - weight[0] - (raw[1] - raw[0]) == 3 * 47,
            'stripped funding increment differs from the Turn 172 late control')
    return sizes


def distinct_count(keys, accepted, domain):
    return z3.Sum([z3.If(z3.Or([z3.And(key == candidate, ok)
                                for key, ok in zip(keys, accepted)]), 1, 0)
                   for candidate in range(domain)])


def counts(keys, timely, verified, future, domain):
    # Each flag concerns the opening of this exact confirmed registration.
    # A failed submission leaves room for a subsequent matching opening.
    lower = distinct_count(keys, [z3.And(t, v) for t, v in zip(timely, verified)], domain)
    eventual = distinct_count(keys, [z3.And(t, z3.Or(v, f))
                              for t, v, f in zip(timely, verified, future)], domain)
    upper = distinct_count(keys, timely, domain)
    return lower, eventual, upper


def expect(query, outcome):
    solver = z3.Solver()
    solver.add(query)
    result = solver.check()
    require(result == outcome, f'expected {outcome}, received {result}')


def certificates():
    keys = z3.Ints('key0 key1 key2 key3')
    timely = z3.Bools('time0 time1 time2 time3')
    opened = z3.Bools('open0 open1 open2 open3')
    future = z3.Bools('future0 future1 future2 future3')
    lo, final, hi = counts(keys, timely, opened, future, 3)
    in_domain = z3.And([z3.And(k >= 0, k < 3) for k in keys])
    expect(z3.And(in_domain, z3.Or(final < lo, final > hi)), z3.unsat)

    # A has two timely verified tickets. B has one timely unresolved ticket
    # and one late verified ticket. The B tickets bind different seals.
    lo, final, hi = counts([0, 0, 1, 1], [True, True, True, False],
                           [True, True, False, True], future, 2)
    expect(z3.Or(lo != 1, hi != 2), z3.unsat)
    expect(z3.And(z3.Not(future[2]), final != 1), z3.unsat)
    expect(z3.And(future[2], final != 2), z3.unsat)
    expect(final == 1, z3.sat)
    expect(final == 2, z3.sat)
    return {'verified_now': 1, 'upper_from_timely_ids': 2, 'reachable_in_model': [1, 2]}


def archive(work, sizes, update):
    before = DRAFT.read_bytes()
    text = before.decode('utf-8')
    require(text.count(START) == text.count(END) and text.count(START) <= 1, 'ambiguous archive markers')
    baseline, sealed = sizes['vsize']
    section = f'''{START}
== Counting migration keys while openings are outstanding

For one deposit at a fixed chain tip and cutoff, count each distinct enrolled key once. Include it in the verified count when an opening verifies against that same key and the seal of a timely confirmed registration. A repeated ticket for the key adds no second key. The number of distinct keys in timely registrations gives an upper bound for this closed set of tickets. Record the chain tip so that a wallet can recompute both counts after a reorganization.

In the four-registration fixture, key A has two timely verified registrations. Key B has a timely registration with an outstanding opening and a late registration with a different seal and a verified opening. The wallet can report one verified key and an upper bound of two. A matching opening for B's timely seal raises the verified count to two. Both outcomes satisfy the Boolean evidence model. Whether anyone can produce that opening and who owns the deposit are separate questions.

The Turn 172 late control measured 141 and 188 vB for the baseline and sealed funding transactions. This replay measured {baseline} and {sealed} vB. The stripped transaction grew by 47 bytes. The late opening verified and missed the cutoff. A timely control supplied an opening that failed verification.
{END}'''
    if START in text:
        a, b = text.index(START), text.index(END) + len(END)
        require(a < b, 'out-of-order archive markers')
        candidate = text[:a] + section + text[b:]
    else:
        candidate = text.rstrip('\r\n') + '\n\n' + section + '\n'
    # Compile next to the draft so relative imports and assets resolve identically.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
        staging = Path(out.name)
    try:
        staging.write_bytes(candidate.encode('utf-8'))
        pdf = work / 'candidate.pdf'
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staging), str(pdf)], check=True)
        require(pdf.read_bytes().startswith(b'%PDF-'), 'candidate render missing')
        if update:
            require(DRAFT.read_bytes() == before, 'archival source changed during verification')
            shutil.copymode(DRAFT, staging)
            os.replace(staging, DRAFT)
    finally:
        staging.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    require(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_HASH, 'v0.1 checksum mismatch')
    result = certificates()
    with tempfile.TemporaryDirectory(prefix='sitoshi-opening-counts-') as temp:
        work = Path(temp)
        for folder in ('implementation', 'benchmarks', 'specs'):
            shutil.copytree(ROOT / folder, work / folder)
        for script in FORMAL_REPLAYS:
            replay(work, 'implementation/formal/' + script)
        sizes = funding_replay(work)
        archive(work, sizes, args.update_draft)
    print(json.dumps({'formal_replays': FORMAL_REPLAYS, 'late_control_signed_sizes': sizes,
                      'fixed_ticket_fixture': result, 'public_v01_sha256': PUBLIC_HASH,
                      'archive_updated': args.update_draft}, indent=2))
    print('PASS migration and first-use replays, distinct-key bounds, funding seal and archival render')


if __name__ == '__main__':
    main()
