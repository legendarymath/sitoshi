"""Measure strict witness-byte savings against separately signed hash-based inputs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from contextlib import ExitStack

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
BEGIN = '// BEGIN release_aggregate_witness_boundary_z3'
END = '// END release_aggregate_witness_boundary_z3'
BATCHES = (1, 2, 4, 6, 8, 9)
REPLAYS = {
    'migration_destination_binding_z3.py': 'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e',
    'release_oversize_accounting_z3.py': '956a024be58c2b2c47c39f5d4f3f299d4db8fa1db469404d786c3e5626af9a62',
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def compact(n):
    if n < 253:
        return bytes([n])
    for prefix, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([prefix]) + n.to_bytes(width, 'little')
    raise ValueError('length exceeds CompactSize range')


def witness(auth, key):
    # Two fields in input order. The key and vector count survive aggregation.
    return compact(2) + compact(len(auth)) + auth + compact(len(key)) + key


def algorithm_name():
    enabled = oqs.get_enabled_sig_mechanisms()
    names = {''.join(c for c in name.lower() if c.isalnum()): name for name in enabled}
    for candidate in ('slhdsapuresha2128s', 'slhdsasha2128s', 'sphincssha2128ssimple'):
        if candidate in names:
            return names[candidate]
    raise RuntimeError('No supported SHA2-128s signer in this liboqs build')


def prove_boundary(n, signature_length, cap):
    # This model counts only authorization slots. The byte encoder also writes
    # the key slots and vector counts, which are identical in the two fixtures.
    def width(x):
        return z3.If(x <= 252, 1, z3.If(x <= 65535, 3, z3.If(x <= 4294967295, 5, 9)))

    p = z3.Int('payload_bytes')
    individual = n * (signature_length + width(signature_length))
    aggregate = p + width(p) + n - 1
    solver = z3.Solver()
    solver.add(p >= 1, p < 2**64, z3.Xor(aggregate < individual, p <= cap))
    result = solver.check()
    require(result == z3.unsat, f'boundary disagreement for {n} owners: {result}')


def measure(signers, keys):
    n = len(keys)
    # All owners approve the same ordered key list and fixture payment. Bind
    # each signature to its slot. This message is not a Bitcoin sighash.
    payment = (1000).to_bytes(8, 'little') + bytes.fromhex('0151')
    context = hashlib.sha256(b'Sitoshi/witness-byte-fixture/v1\x00' + compact(n) + b''.join(keys) + payment).digest()
    baseline = bytearray()
    for index, (signer, key) in enumerate(zip(signers, keys)):
        message = context + compact(index)
        signature = signer.sign(message)
        require(len(signature) == 7856, 'unexpected SHA2-128s signature length')
        require(signer.verify(message, signature, key), 'owner signature failed')
        require(not signer.verify(message + b'\x00', signature, key), 'changed message accepted')
        baseline.extend(witness(signature, key))

    trailing = b''.join(witness(b'', key) for key in keys[1:])

    def aggregate_size(payload_size):
        # Zero bytes are length probes. No generated probe is a proof.
        return len(witness(bytes(payload_size), keys[0])) + len(trailing)

    lo, hi = 1, len(baseline)
    require(aggregate_size(lo) < len(baseline) <= aggregate_size(hi), 'invalid search bracket')
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if aggregate_size(mid) < len(baseline):
            lo = mid
        else:
            hi = mid
    at_cap, past_cap = aggregate_size(lo), aggregate_size(lo + 1)
    require(at_cap < len(baseline) <= past_cap, 'encoder boundary failed')
    prove_boundary(n, 7856, lo)
    return {'owners': n, 'individual_witness_bytes': len(baseline), 'max_saving_payload_bytes': lo,
            'aggregate_witness_at_cap': at_cap, 'aggregate_witness_one_byte_past_cap': past_cap,
            'z3_counterexample': 'unsat'}


def replay_formal():
    # Historical release checks can render or amend their working draft.
    # Run them against a disposable copy of the repository inputs.
    receipts = {}
    with tempfile.TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        for directory in ('implementation', 'benchmarks', 'specs'):
            shutil.copytree(ROOT / directory, scratch / directory)
        for name, expected in REPLAYS.items():
            script = scratch / 'implementation/formal' / name
            actual = sha(script.read_bytes())
            require(actual == expected, f'{name} differs from the Turn 232 source')
            result = subprocess.run([sys.executable, str(script)], cwd=scratch, capture_output=True, timeout=180)
            require(result.returncode == 0, f'{name} failed: {(result.stdout + result.stderr)[-2400:]!r}')
            receipts[name] = {'source_sha256': actual, 'stdout_sha256': sha(result.stdout), 'exit_code': 0}
    return receipts


def archive(algorithm, rows):
    cells = '\n'.join('  [{}], [{}], [{}],'.format(r['owners'], r['individual_witness_bytes'], r['max_saving_payload_bytes']) for r in rows)
    section = '\n'.join((BEGIN, '= Cross-input aggregation: measured witness-byte targets',
        f'The pod used the liboqs mechanism `{algorithm}`. Each owner signed an ordered batch and a fixture payment with a distinct key. Every signature verified. The verifier rejected each signature when the message changed.',
        'Each input carries two witness fields: an authorization and a 32-byte key. The comparison keeps every key and places one aggregate payload in the first authorization slot. Each later authorization slot carries an empty field with a one-byte length prefix. The counts include the witness vector and field length prefixes.',
        '#table(columns: 3, table.header([Owners], [Individual witnesses (bytes)], [Largest payload that saves bytes]),', cells, ')',
        'The last column is the largest payload for which the aggregate witnesses are strictly smaller. It must accommodate the proof and any auxiliary data carried in that field. The encoder tested the next byte at every boundary. Z3 checked the cutoff for every positive CompactSize payload length at each listed batch size.',
        'These targets apply to the fixture encoding. A prototype using another signature scheme, extra fields, different keys or a changed transaction layout needs its own paired serialization. The catalog figure of 45,000 bytes remains an estimate. A savings verdict also requires an independently verified proof for the same ordered authorizations and payment, stated soundness parameters, and measured proving and verification costs.', END))
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    require(source.count(BEGIN) == source.count(END) <= 1, 'ambiguous archive markers')
    if BEGIN in source:
        start, finish = source.index(BEGIN), source.index(END)
        require(start < finish, 'reversed archive markers')
        updated = source[:start] + section + source[finish + len(END):]
    else:
        updated = source + '\n\n' + section + '\n'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        # Keep the temporary source beside the draft so relative imports resolve.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as staged:
            staged.write(updated.encode('utf-8'))
            stage = Path(staged.name)
        try:
            pdf = Path(tmp) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(pdf)], cwd=ROOT, check=True, timeout=120)
            rendered = pdf.read_bytes()
            require(rendered.startswith(b'%PDF-') and b'%%EOF' in rendered[-256:], 'incomplete Typst render')
            require(DRAFT.read_bytes() == original, 'archival draft changed during render')
            if updated != source:
                os.chmod(stage, DRAFT.stat().st_mode)
                os.replace(stage, DRAFT)
            return {'draft_sha256': sha(updated.encode('utf-8')), 'preview_sha256': sha(rendered)}
        finally:
            stage.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    for n, expected in ((252, 'fc'), (253, 'fdfd00'), (65535, 'fdffff'), (65536, 'fe00000100'), (2**32, 'ff0000000001000000')):
        require(compact(n).hex() == expected, 'CompactSize control failed')
    algorithm = algorithm_name()
    with ExitStack() as stack:
        signers = [stack.enter_context(oqs.Signature(algorithm)) for _ in range(max(BATCHES))]
        keys = [s.generate_keypair() for s in signers]
        require(len(set(keys)) == len(keys) and all(len(k) == 32 for k in keys), 'owner key fixture failed')
        rows = [measure(signers[:n], keys[:n]) for n in BATCHES]
    report = {'mechanism': algorithm, 'source_sha256': sha(Path(__file__).read_bytes()), 'batches': rows,
              'formal_replays': replay_formal(), 'scope': 'Paired witness-field serialization. Aggregate payload lengths are probes.'}
    if args.archive:
        report['archive'] = archive(algorithm, rows)
    print(json.dumps(report, sort_keys=True))
    print('PASS signed baselines, CompactSize boundaries and formal replays')


if __name__ == '__main__':
    main()
