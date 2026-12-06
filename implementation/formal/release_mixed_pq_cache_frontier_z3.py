"""Prove the raw-field budget for mixed, independent payment authorizations.

Run from the repository with Python, liboqs, Z3 and the H1 benchmark dependencies.
Pass --update-draft to compile-check and atomically update the archival Typst source.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
H1 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_h1_mldsa44_rice_relay_codec.py'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
SQ = 'SQIsign-p324-3'
NAMES = (SQ, 'MAYO-2', 'Falcon-padded-512', 'ML-DSA-44')
N = 256
LIMIT = 50000
START = '// BEGIN RELEASE MIXED INDEPENDENT KEY BUDGET'
END = '// END RELEASE MIXED INDEPENDENT KEY BUDGET'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def field_widths():
    widths = {}
    for name in NAMES:
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            message = b'Sitoshi mixed payment field width v1'
            sig = signer.sign(message)
            require(signer.verify(message, sig, pk), name + ' width control failed')
            require(len(pk) == signer.details['length_public_key'] and
                    len(sig) == signer.details['length_signature'], name + ' fixed-width control failed')
            widths[name] = (len(sig), len(pk))
    require(widths['MAYO-2'] == (239, 2928) and widths['Falcon-padded-512'] == (666, 897)
            and widths['ML-DSA-44'] == (2420, 1312), 'T2243 field widths changed')
    return widths


def byte_cost(widths, name, missing):
    signature, key = widths[name]
    return signature + missing * key


def cheapest_plan(widths, missing_count, sq_count):
    # At a fixed SQIsign count the other choices are independent within each pool.
    # Assign SQIsign first where replacing that pool's cheapest alternative saves most.
    pools = []
    for missing, count in ((0, N - missing_count), (1, missing_count)):
        alt = min(NAMES[1:], key=lambda name: byte_cost(widths, name, missing))
        saving = byte_cost(widths, alt, missing) - byte_cost(widths, SQ, missing)
        pools.append((saving, missing, count, alt))
    remaining = sq_count
    plan = {}
    for _, missing, count, alt in sorted(pools, reverse=True):
        take = min(count, remaining)
        plan[SQ, missing] = take
        plan[alt, missing] = count - take
        remaining -= take
    size = sum(count * byte_cost(widths, *slot) for slot, count in plan.items())
    return size, plan


def minimum_byte_control(widths, missing_count):
    # With no SQIsign count constraint, each hit and each miss can independently
    # attain its pool's lowest field cost. Their sum is the exact byte floor.
    plan = {}
    floor = 0
    for missing, count in ((0, N - missing_count), (1, missing_count)):
        name = min(NAMES, key=lambda candidate: byte_cost(widths, candidate, missing))
        plan[name, missing] = count
        floor += count * byte_cost(widths, name, missing)
    return floor, plan


def prove_frontier(widths):
    cells = {(name, missing): z3.Int('n_%d_%d' % (i, missing))
             for i, name in enumerate(NAMES) for missing in (0, 1)}
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*(v >= 0 for v in cells.values()))
    solver.add(z3.Sum(list(cells.values())) == N)
    solver.add(z3.Sum([v * byte_cost(widths, *slot) for slot, v in cells.items()]) <= LIMIT)
    missing_total = z3.Sum([cells[name, 1] for name in NAMES])
    sq_total = cells[SQ, 0] + cells[SQ, 1]
    frontier = []
    plans = {}
    for missing in range(N + 1):
        row = {'missing_keys': missing, 'minimum_sqisign': None, 'attained_field_B': None}
        for q in range(N + 1):
            size, plan = cheapest_plan(widths, missing, q)
            if size <= LIMIT:
                require(sum(plan.values()) == N and sum(v for (_, m), v in plan.items() if m) == missing
                        and sum(v for (n, _), v in plan.items() if n == SQ) == q,
                        'invalid attaining allocation')
                plans[missing] = plan
                row.update(minimum_sqisign=q, attained_field_B=size)
                break
        solver.push()
        solver.add(missing_total == missing)
        if missing in plans:
            solver.push()
            solver.add(*(v == plans[missing].get(slot, 0) for slot, v in cells.items()))
            require(solver.check() == z3.sat, 'attaining allocation failed at %d missing keys' % missing)
            solver.pop()
            solver.add(sq_total < row['minimum_sqisign'])
        result = solver.check()
        require(result == z3.unsat, 'missing=%d exclusion=%s' % (missing, result))
        solver.pop()
        frontier.append(row)
    return frontier, plans


def replay_allocations(widths, frontier, plans):
    feasible = {row['missing_keys'] for row in frontier if row['minimum_sqisign'] is not None}
    require(feasible == set(plans), 'frontier and attaining allocations disagree')
    if plans:
        selected = {min(plans), max(plans)} | ({32} & plans.keys())
    else:
        selected = {0, 32, N}

    # Share fixtures between panels. Every key and message within a panel is distinct.
    fixtures = {}
    receipts = []
    for missing_count in sorted(selected):
        row = frontier[missing_count]
        if missing_count in plans:
            kind = 'feasible_allocation'
            plan = plans[missing_count]
            expected_size = row['attained_field_B']
            require(expected_size is not None and expected_size <= LIMIT, 'invalid feasible byte count')
        else:
            kind = 'over_budget_control'
            expected_size, plan = minimum_byte_control(widths, missing_count)
            require(row['minimum_sqisign'] is None and row['attained_field_B'] is None
                    and expected_size > LIMIT, 'byte floor contradicts infeasibility proof')

        packet = bytearray()
        layout = []
        cache = {}
        expected_keys = set()
        for name in NAMES:
            ordinal = 0
            for missing in (0, 1):
                for _ in range(plan.get((name, missing), 0)):
                    label = (name, ordinal)
                    ordinal += 1
                    msg = hashlib.sha256(('Sitoshi mixed budget v1/%s/%d' % label).encode()).digest()
                    if label not in fixtures:
                        with oqs.Signature(name) as signer:
                            key = signer.generate_keypair()
                            sig = signer.sign(msg)
                        fixtures[label] = (key, sig)
                    key, sig = fixtures[label]
                    require((len(sig), len(key)) == widths[name], 'variable-width fixture')
                    commitment = hashlib.sha256(key).digest()
                    expected_keys.add(commitment)
                    packet.extend(sig)
                    if missing:
                        packet.extend(key)
                    else:
                        cache[label] = key
                    layout.append((label, msg, commitment, missing))
        require(len(expected_keys) == len(layout) == N and len(cache) == N - missing_count,
                'independent-key or cache occupancy mismatch')
        pos = 0
        for label, msg, commitment, missing in layout:
            name, _ = label
            sig_w, pk_w = widths[name]
            sig = bytes(packet[pos:pos + sig_w])
            pos += sig_w
            if missing:
                key = bytes(packet[pos:pos + pk_w])
                pos += pk_w
            else:
                key = cache[label]
            require(hashlib.sha256(key).digest() == commitment, 'funding key mismatch')
            with oqs.Signature(name) as verifier:
                require(verifier.verify(msg, sig, key), 'native verification failed for ' + name)
        require(pos == len(packet) == expected_size, 'byte count mismatch')
        receipts.append({'kind': kind, 'missing_keys': missing_count, 'verified': len(layout),
                         'field_B': pos, 'packet_sha256': hashlib.sha256(packet).hexdigest()})
    require(receipts and len(receipts) == len(selected), 'native replay incomplete')
    return receipts


def replay_h1():
    run = subprocess.run([sys.executable, str(H1)], cwd=ROOT, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=240)
    prefix = 'PASS: SIT-BIP-0002 R6.5-H1 | SIT0002_H1_RICE4_SOLE_RELAY_HINT_CODEC'
    lines = [line for line in run.stdout.splitlines() if line.startswith(prefix)]
    require(run.returncode == 0 and len(lines) == 1, 'H1 replay failed\n' + run.stdout[-3500:])
    return lines[0]


def archive(frontier, plans, receipts):
    raw = DRAFT.read_bytes()
    old = raw.decode('utf-8')
    sampled = {0, 32, N}
    if plans:
        last = max(plans)
        sampled.update((last, min(N, last + 1)))
    table = ['#table(columns: 3, [Missing keys], [Minimum SQIsign checks], [Raw bytes at that count],']
    for i in sorted(sampled):
        row = frontier[i]
        if row['minimum_sqisign'] is None:
            table.append(f'[{i}], [No feasible mix], [Over 50,000],')
        else:
            table.append('[%d], [%d], [%d],' % (i, row['minimum_sqisign'], row['attained_field_B']))
    table.append(')')
    if plans:
        native_counts = ', '.join(str(r['missing_keys']) for r in receipts)
        evidence = (f'Z3 found feasible allocations at {len(plans)} of 257 cache occupancies. '
                    'For each feasible occupancy it accepted an allocation at the stated minimum and excluded every lower SQIsign count. '
                    'For each infeasible occupancy it excluded all four-scheme allocations within the budget. '
                    f'Native replay verified all 256 signatures in the attaining allocations with these missing-key counts: {native_counts}.')
    else:
        sizes = ', '.join('{field_B:,} bytes at {missing_keys} missing keys'.format(**r) for r in receipts)
        evidence = ('Z3 excluded all allocations within the budget at each of the 257 cache occupancies. '
                    'Choosing the cheapest field combination independently for each hit and miss gives the minimum byte count at that occupancy. '
                    f'Native replay verified all 256 signatures in each minimum-byte control and measured {sizes}.')
    block = '\n'.join([START, '== Independent payment signatures under a 50,000-byte relay budget',
        'The model assigns 256 independent payments to SQIsign-p324-3, MAYO-2, Falcon-padded-512 or ML-DSA-44. Each payment contributes one fixed-width signature and each cache miss adds its public key. The allocation may place any scheme on a hit or a miss. Scheme identifiers, ordering, cache requests, commitments and transaction framing are supplied separately. This gives an optimistic lower bound on network traffic.',
        '', *table, '', evidence,
        '', 'SIT-BIP-0002 R6.5-H1 also passed its independent release replay. Turn 2247 recovered 128 canonical ML-DSA-44 signatures from 304,760 relay bytes against 309,767 bytes in the full packet. Its maximum measured Rice-4 decode took 431 ns on a core that verified a signature in 15,702 ns. The mixed-scheme table uses full signature fields. Consensus adoption, block weight and verification time require separate evidence.', END])
    if START in old or END in old:
        require(old.count(START) == old.count(END) == 1 and old.index(START) < old.index(END),
                'ambiguous archival markers')
        start = old.index(START)
        finish = old.index(END) + len(END)
        newline = '\r\n' if '\r\n' in old[start:finish] else '\n'
        new = old[:start] + block.replace('\n', newline) + old[finish:]
    else:
        newline = '\r\n' if '\r\n' in old else '\n'
        new = old + newline * 2 + block.replace('\n', newline) + newline
    data = new.encode('utf-8')
    if data == raw:
        return 'current'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as temp:
        candidate = Path(temp.name)
    try:
        candidate.write_bytes(data)
        with tempfile.TemporaryDirectory() as directory:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(Path(directory) / 'draft-check.pdf')], check=True, cwd=ROOT, timeout=240)
        require(DRAFT.read_bytes() == raw, 'archival source changed during preview')
        candidate.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    digest = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    require(digest == PUBLIC_HASH, 'public v1.3 digest mismatch')
    widths = field_widths()
    frontier, plans = prove_frontier(widths)
    receipts = replay_allocations(widths, frontier, plans)
    h1 = replay_h1()
    action = archive(frontier, plans, receipts) if args.update_draft else 'verification only'
    print(json.dumps({'z3': z3.get_version_string(), 'signature_and_key_B': widths,
                      'frontier': frontier, 'feasible_occupancies': len(plans),
                      'verified_panels': [r for r in receipts if r['kind'] == 'feasible_allocation'],
                      'over_budget_controls': [r for r in receipts if r['kind'] == 'over_budget_control'],
                      'H1_replay': h1, 'v1.3_sha256': digest,
                      'draft': action, 'status': 'PASS'}, separators=(',', ':')))


if __name__ == '__main__':
    main()
