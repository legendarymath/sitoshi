"""Check which absolute wallet fee caps an integer sat/kvB rate can express.

The model takes the signed transaction's virtual size as given. It covers positive
integer rates and positive fees. It does not infer Bitcoin Core RPC behavior from
first-admission results. The wire fixtures measure size only.
"""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
V05_NAME = 'Sitoshi-PQ-BTC-v0.5.pdf'
V05_HASH = 'a2b4eecabc563b9d50d2738589db2390c55da209c84bac4a76f4d4de0c53ec85'
BEGIN = '// BEGIN release editor absolute fee cap representability'
END = '// END release editor absolute fee cap representability'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def require_unsat(label, *constraints):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*constraints)
    result = solver.check()
    if result != z3.unsat:
        detail = solver.model() if result == z3.sat else solver.reason_unknown()
        raise ValueError(f'{label}: {result}, {detail}')


def wire_size(count):
    # One P2TR output, empty scriptSigs, one 64-byte default-sighash item per input.
    require(count in (2, 40), 'fixture count must have a one-byte CompactSize')
    version = (2).to_bytes(4, 'little')
    locktime = bytes(4)
    inputs = bytearray([count])
    for i in range(count):
        inputs.extend((i + 1).to_bytes(32, 'little') + bytes(4) + b'\x00' + b'\xfd\xff\xff\xff')
    output_script = b'\x51\x20' + bytes(32)
    outputs = b'\x01' + (100000).to_bytes(8, 'little') + bytes([len(output_script)]) + output_script
    witness = (b'\x01\x40' + bytes(64)) * count
    body = bytes(inputs) + outputs
    stripped = version + body + locktime
    full = version + b'\x00\x01' + body + witness + locktime
    weight = 3 * len(stripped) + len(full)
    return {'inputs': count, 'stripped_bytes': len(stripped), 'total_bytes': len(full),
            'weight_wu': weight, 'vbytes': (weight + 3) // 4}


def cap_proof(shape):
    v = shape['vbytes']
    rate, cap = z3.Ints('rate cap')
    # Choose a cap one satoshi above the exact fee at an integral 5 sat/vB.
    example = 5 * v + 1
    receipt = {}
    for name, offset in [('floor', 0), ('ceiling', 999)]:
        rpc_bound = (rate * v + offset) / 1000
        # cap <= (rate*v + offset)/1000 < cap+1 before taking the floor.
        first = (1000 * cap - offset + v - 1) / v
        last = (1000 * (cap + 1) - offset - 1) / v
        interval = z3.And(rate >= first, rate <= last)
        require_unsat(f'{name} inverse interval', rate > 0, cap > 0,
                      z3.Xor(rpc_bound == cap, interval))
        if v <= 1000:
            require_unsat(f'{name} missing positive cap', cap > 0,
                          z3.Or(first > last, last < 1))
        else:
            require_unsat(f'{name} represents the skipped cap', rate > 0,
                          rpc_bound == example)
        before = (5000 * v + offset) // 1000
        after = (5001 * v + offset) // 1000
        if v > 1000:
            require(before < example < after, f'{name} controls do not straddle the cap')
        receipt[name] = {'fee_at_5000': before, 'fee_at_5001': after,
                         'inverse_interval_counterexample': 'unsat'}
    return dict(shape, example_cap_sat=example, rounds=receipt)


def check_external_migration():
    script = ROOT / 'implementation/formal/migration_destination_binding_z3.py'
    run = subprocess.run([sys.executable, str(script)], cwd=ROOT, capture_output=True,
                         check=True, text=True, timeout=60)
    rows = json.loads(run.stdout)
    cases = [(True, 'committed_destination', 'sat'),
             (True, 'different_destination', 'unsat'),
             (False, 'different_destination', 'sat')]
    for delay in (2, 6, 12):
        for binding, query, expected in cases:
            matches = [r['result'] for r in rows if r['wait_blocks'] == delay
                       and r['key_recovery_delay_blocks'] == 0
                       and r['bind_every_spend'] == binding and r['query'] == query]
            require(matches == [expected], f'migration replay mismatch: {delay}, {binding}, {query}')
    return {'file': script.name, 'checked_results': 3 * len(cases)}


def check_existing_evidence():
    # Turn 740 measured first admission. These four rows are a rounding control
    # only, never an oracle for a maximum-fee RPC parameter.
    observed = [2236, 2237, 2237, 2238]
    reproduced = [(rate * 399 + 999) // 1000 for rate in range(5604, 5608)]
    require(reproduced == observed, 'Turn 740 first-admission receipt mismatch')
    pdf = (RELEASES / V05_NAME).read_bytes()
    require(len(pdf) == 466032 and hashlib.sha256(pdf).hexdigest() == V05_HASH,
            'public v0.5 artifact differs from Turn 734')
    names = []
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        fields = line.split()
        if len(fields) == 2 and fields[1].lstrip('*') == V05_NAME:
            names.append(fields[0])
    require(names == [V05_HASH], 'missing, duplicate or conflicting v0.5 manifest entry')
    return reproduced


def archive(short, long):
    small = short['vbytes']
    large = long['vbytes']
    cap = long['example_cap_sat']
    floor = long['rounds']['floor']
    ceiling = long['rounds']['ceiling']
    section = f'''{BEGIN}
= Working evidence for v0.6

An absolute signing limit uses satoshis. The wallet can enforce it on the reviewed transaction by subtracting the sum of all outputs from the sum of its authenticated input amounts and comparing the result with the approved cap.

In the size fixtures, a two-input key-path sweep occupies {small} vB and a forty-input sweep occupies {large} vB. Both have one Taproot output and one 64-byte witness signature per input. Z3 checked the full positive integer rate interval for each positive satoshi cap under both floor and ceiling rounding. Every positive cap is expressible for the smaller fixture. For the larger one, both rounding rules skip {cap:,} sat. At 5,000 sat/kvB both give {floor['fee_at_5000']:,} sat. At 5,001 sat/kvB the floor gives {floor['fee_at_5001']:,} sat and the ceiling gives {ceiling['fee_at_5001']:,} sat. A wallet that must enforce the exact cap can compare the absolute fee directly.

Turn 740 measured first admission on Core 28. For its 399 vB transaction, the minimum fees at 5,604 through 5,607 sat/kvB were 2,236, 2,237, 2,237 and 2,238 sat. The integer-rate proof above makes no assumption about which rounding convention a maximum-fee RPC uses.

Turn 737 verified that RB6 withheld the sweep quote in all four tested fee-adjustment phases. The receiving peer admitted the honest same-size and growing replacements at quotes of 3,442 and 4,862 sat respectively. Its measured minima were 3,442 and 3,672 sat. The v0.6 fee display remains under Red-Team review.

Turn 738 recovered both enrolled 897-byte Falcon public keys from their respective 1,281-byte software signing-key backups. Each recovered signer produced a fresh 666-byte signature. Both swapped backups failed the enrollment check. The physical-device latency, stack and leakage measurements remain open under T-69301.
{END}
'''
    original = DRAFT.read_bytes()
    old = original.decode('utf-8')
    require(old.count(BEGIN) == old.count(END) <= 1, 'ambiguous draft section markers')
    if BEGIN in old:
        start = old.index(BEGIN)
        stop = old.index(END, start) + len(END)
        updated = old[:start] + section.rstrip('\n') + old[stop:]
    else:
        updated = old.rstrip('\r\n') + '\n\n' + section
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as work:
        # Keep the source beside the original so relative Typst imports resolve.
        fd, name = tempfile.mkstemp(prefix='.fee-cap-', suffix='.typ', dir=DRAFT.parent)
        candidate = Path(name)
        try:
            with os.fdopen(fd, 'wb') as handle:
                handle.write(updated.encode('utf-8'))
            preview = Path(work) / 'check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(preview)],
                           cwd=ROOT, check=True, timeout=90)
            require(preview.read_bytes().startswith(b'%PDF-'), 'private draft build failed')
            require(DRAFT.read_bytes() == original, 'draft changed while checking the edit')
            if updated != old:
                candidate.chmod(DRAFT.stat().st_mode & 0o777)
                os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)


def main():
    control = check_existing_evidence()
    external = check_external_migration()
    short, long = [cap_proof(wire_size(n)) for n in (2, 40)]
    require(short['vbytes'] <= 1000 < long['vbytes'], 'fixtures must exercise both regimes')
    archive(short, long)
    print(json.dumps({'result': 'PASS', 'external_migration_replay': external,
                      'sweep_fee_cap_proofs': [short, long], 'first_admission_replay_sat': control,
                      'public_v05_sha256': V05_HASH, 'public_pdf_created': False,
                      'scope': 'Integer fee-cap representation on two serialized witness shapes. No maximum-fee RPC measurement.'}, sort_keys=True))


if __name__ == '__main__':
    main()
