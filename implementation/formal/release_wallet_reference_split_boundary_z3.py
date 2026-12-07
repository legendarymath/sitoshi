"""Verify the serialized-weight crossover for the T2647 two-recent-signer format."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
N = 64
GRID = (1, 2, 4, 8, 16, 64)
MARK = '// release_wallet_reference_split_boundary_z3: receipt 1'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run_receipt(rel, key):
    result = subprocess.run([sys.executable, str(ROOT / rel)], cwd=ROOT,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise RuntimeError(f'{rel} exited {result.returncode}\n{result.stdout[-5000:]}')
    decoder = json.JSONDecoder()
    matches = []
    for start in re.finditer(r'(?m)^[ \t]*(?=\{)', result.stdout):
        try:
            obj, _ = decoder.raw_decode(result.stdout, start.end())
        except ValueError:
            continue
        if isinstance(obj, dict) and key in obj:
            matches.append(obj)
    require(len(matches) == 1, f'{rel}: expected one receipt containing {key}')
    return matches[0]


def rows_in(obj, fields):
    if isinstance(obj, dict):
        if fields <= obj.keys():
            yield obj
        else:
            for value in obj.values():
                yield from rows_in(value, fields)
    elif isinstance(obj, list):
        for value in obj:
            yield from rows_in(value, fields)


def indexed(rows):
    table = {}
    for row in rows:
        index = (row['wallets'], row['order'])
        require(index not in table, f'duplicate cell {index}')
        table[index] = row
    return table


def selections(order):
    seen = set()
    recent = []
    second = explicit = 0
    for wallet in order:
        if wallet in seen:
            if wallet not in recent:
                explicit += 1
            elif recent.index(wallet) == 1:
                second += 1
        seen.add(wallet)
        recent = [wallet] + [other for other in recent if other != wallet][:1]
    return second, explicit


def replay():
    formal = run_receipt('implementation/formal/release_joint_disclosure_amortization_z3.py', 'formats')
    require(formal['status'] == 'passed' and formal['T2619_unsat_cases'] == 23
            and formal['T2632_fixed_rank_B'] == 51, 'wallet topology or ML-DSA rank baseline changed')
    require([formal['formats'][f]['first_strict_saving_one_group'] for f in ('fixed', 'prefixed')]
            == [322, 644], 'Falcon versus joint disclosure crossover changed')
    split = run_receipt('specs/drafts/sit_bip_0002_multiwallet_joint_payment.py', 'scope')
    field = run_receipt('specs/drafts/sit_bip_0002_falcon_field_order_signer_reference.py', 'scope')
    old = indexed(rows_in(split, {'wallets', 'order', 'selector_B', 'split_WU', 'WU'}))
    new = indexed(rows_in(field, {'wallets', 'order', 'second_signer_selections', 'explicit_references', 'saved_WU'}))
    require(set(old) == {(k, o) for k in GRID for o in ('grouped', 'interleaved')}, 'T2644 grid changed')
    require(set(new) == {(k, o) for k in GRID for o in ('grouped', 'interleaved', 'shuffled')}, 'T2647 grid changed')
    for (k, order), row in new.items():
        require((row['falcon_checks'], row['mldsa_checks']) == (N, k), 'signature check count changed')
        second, explicit = row['second_signer_selections'], row['explicit_references']
        require(0 <= second and 0 <= explicit and second + explicit <= N-k, 'invalid reuse counts')
        require(row['control_WU'] - row['candidate_WU'] == row['saved_WU'] == 2*second,
                f'T2647 reference savings differ for {k} {order}')
        if order == 'shuffled':
            continue
        sequence = [i % k if order == 'interleaved' else i // (N//k) for i in range(N)]
        require(selections(sequence) == (second, explicit), f'recency model differs for {k} {order}')
        control = old[k, order]
        require(control['selector_B'] == 2*(second + explicit), 'explicit reference size changed')
        observed_delta = control['split_WU'] - control['WU'] + row['saved_WU']
        require(observed_delta == 42*(k-1) - 2*explicit, f'split weight differs for {k} {order}')
    return len(old), len(new)


def reachable_counts():
    # Identity is interchangeable within each of the three choices. Each transition
    # has a concrete wallet to select under exactly the guard shown here.
    states = {(0, 0)}
    for _ in range(N):
        following = set()
        for seen, explicit in states:
            following.add((seen + 1, explicit))  # first disclosure
            if seen:
                following.add((seen, explicit))  # one of the recent wallets
            if seen > 2:
                following.add((seen, explicit + 1))  # an older disclosed wallet
        states = following
    for k in range(1, N+1):
        expected = set(range(N-k+1)) if k >= 3 else {0}
        require({e for wallets, e in states if wallets == k} == expected, f'reachability for {k}')
    return states


def prove(states):
    k, e = z3.Ints('disclosed_wallets explicit_references')
    domain = z3.And(k >= 1, k <= N, e >= 0, e <= N-k, z3.Implies(k <= 2, e == 0))
    # Each extra split transaction repeats version, two one-byte counts, locktime,
    # and witness marker/flag. The per-input and output fields otherwise cancel.
    split_overhead = 4*(4+1+1+4) + 2
    saving = split_overhead*(k-1) - 2*e
    claims = {
        'one_wallet_ties': z3.Implies(k == 1, saving == 0),
        'two_wallets_save_42': z3.Implies(k == 2, saving == 42),
        'only_three_wallets_can_lose': z3.Implies(saving < 0, k == 3),
        'three_wallet_tie': z3.Implies(k == 3, (saving == 0) == (e == 42)),
        'three_wallet_loss': z3.Implies(k == 3, (saving < 0) == (e >= 43)),
        'four_or_more_save_at_least_six': z3.Implies(k >= 4, saving >= 6),
        'maximum_joint_penalty': saving >= -38,
    }
    for name, claim in claims.items():
        solver = z3.Solver()
        solver.add(domain, z3.Not(claim))
        require(solver.check() == z3.unsat, f'failed proof: {name}')
    examples = []
    for misses in (41, 42, 43, 61):
        sequence = [i % 3 for i in range(3 + misses)]
        sequence.extend([sequence[-1]] * (N-len(sequence)))
        require(selections(sequence)[1] == misses and (3, misses) in states, 'missing concrete witness')
        examples.append({'explicit': misses, 'split_minus_joint_WU': 84-2*misses})
    require(selections([i % 4 for i in range(N)])[1] == 60, 'four-wallet lower bound not attained')
    return list(claims), examples


def check_manifest():
    release_dir = ROOT / 'specs/releases'
    verified = set()
    for line in (release_dir / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        digest, name = line.split(maxsplit=1)
        name = Path(name.lstrip('*')).name
        path = release_dir / name
        require(name not in verified and hashlib.sha256(path.read_bytes()).hexdigest() == digest.lower(),
                f'manifest mismatch: {name}')
        verified.add(name)
    require('Sitoshi-PQ-BTC-v1.3.pdf' in verified, 'missing v1.3 manifest entry')
    return len(verified)


def archive():
    section = '''

// release_wallet_reference_split_boundary_z3: receipt 1
== When three wallets split a 64-input payment

In the two-recent-signer format, the order of the Falcon fields selects either recent signer. Reusing an older signer costs two witness bytes. For the fixed-width, 64-input payment fixture, splitting the payment into one transaction per wallet adds 42 WU per additional transaction: 40 WU for the version, counts and locktime, and 2 WU for the witness marker and flag. The comparison holds the funded inputs, recipient outputs and number of authorizations fixed. All transaction counts fit their one-byte CompactSize fields.

With two wallets, every reuse selects a recent signer and the joint payment saves 42 WU. Three wallets tie at 42 explicit references. At 43 references the joint payment costs 2 WU more, and at 61 it costs 38 WU more. Four wallets save at least 6 WU, attained when they spend in round-robin order. Every larger wallet count through 64 also saves weight. These bounds cover every input order in the model. The signed replay covers the six wallet counts tested in Turns 2644 and 2647. The three-wallet boundary follows from exact serialization arithmetic and concrete signer sequences.

These figures measure BIP141 serialized weight. Block verification time has a separate release gate. At Turn 2648, the R6.5 veto was open: closure requires an accepted workload, a paired measurement against the designated honest block, and frozen-row measurements on physical Linux arm64, Apple M and riscv64.
'''
    before = DRAFT.read_bytes()
    encoded = section.encode('utf-8')
    present = MARK.encode() in before
    if present:
        require(encoded in before, 'existing archival section differs; review editorial changes')
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as temp:
        pdf = Path(temp) / 'preview.pdf'
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.reference-boundary-', suffix='.typ', delete=False) as f:
            preview = Path(f.name)
            f.write(before if present else before + encoded)
        try:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(preview), str(pdf)], cwd=ROOT, check=True)
            with pdf.open('rb') as stream:
                require(stream.read(5) == b'%PDF-', 'invalid preview')
            require(DRAFT.read_bytes() == before, 'draft changed during verification; retry on latest text')
            if not present:
                shutil.copymode(DRAFT, preview)
                os.replace(preview, DRAFT)
        finally:
            preview.unlink(missing_ok=True)
    return 'existing section verified' if present else 'preview compiled and section archived'


def main():
    old_rows, new_rows = replay()
    states = reachable_counts()
    claims, examples = prove(states)
    manifest_count = check_manifest()
    archived = archive()
    print(json.dumps({'status': 'passed', 'T2644_signed_rows': old_rows, 'T2647_signed_rows': new_rows,
                      'T2637_reproduced': True, 'wallet_counts_checked': N, 'reachable_count_pairs': len(states),
                      'z3_unsat_claims': claims, 'three_wallet_model_examples': examples,
                      'manifest_pdfs_checked': manifest_count, 'draft': archived,
                      'scope': 'Fixed-width authorizations, one split transaction per wallet, one-byte transaction counts. Weight only.'}, sort_keys=True))


if __name__ == '__main__':
    main()
