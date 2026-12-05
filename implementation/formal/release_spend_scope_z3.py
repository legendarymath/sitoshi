"""Check candidate spend authorization and optionally refresh the private archival draft.

Run without arguments for the Z3 checks alone. --refresh-draft also needs the
RunPod liboqs Python binding, Typst CLI and the published v0.1 artifact.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
from statistics import median
import subprocess
import tempfile
from time import perf_counter_ns

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
V01_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
BEGIN = '// BEGIN generated release-editor spend-scope record'
END = '// END generated release-editor spend-scope record'

# Published Turn 1 RunPod results. Falcon lengths here describe individual samples.
# Columns are mechanism, key B, sample signature B, fixed signature width, verify ms.
BASELINE = (
    ('ML-DSA-44', 1312, 2420, True, 0.018),
    ('ML-DSA-65', 1952, 3309, True, 0.029),
    ('Falcon-512', 897, 654, False, 0.042),
    ('Falcon-1024', 1793, 1272, False, 0.079),
    ('SLH_DSA_PURE_SHA2_128S', 32, 7856, True, 0.439),
    ('SLH_DSA_PURE_SHA2_128F', 32, 17088, True, 1.244),
    ('SLH_DSA_PURE_SHAKE_128S', 32, 7856, True, 0.722),
)

# A bounded release fixture with two ordered inputs and two ordered outputs.
# Script digests stand for already authenticated script bytes. The policy digest
# stands for the spending leaf. All integers have a single fixed-width encoding.
FIELDS = [('version', 32), ('locktime', 32), ('spending_input', 1), ('policy_digest', 256)]
for index in range(2):
    FIELDS.extend((f'in{index}_{field}', width) for field, width in (
        ('txid', 256), ('vout', 32), ('amount', 64), ('script_digest', 256), ('sequence', 32)))
for index in range(2):
    FIELDS.extend((f'out{index}_{field}', width) for field, width in (
        ('amount', 64), ('script_digest', 256)))


def record(label):
    return {name: z3.BitVec(f'{label}_{name}', width) for name, width in FIELDS}


def frame(values, omit=None):
    return z3.Concat(*[values[name] for name, _ in FIELDS if name != omit])


def differs(left, right):
    return z3.Or(*[left[name] != right[name] for name, _ in FIELDS])


def formal_checks():
    spend, classical, lattice, recovery = map(record, ('spend', 'schnorr', 'pq', 'slh'))
    results = {}

    def check(name, expected, *conditions):
        solver = z3.Solver()
        solver.set(timeout=15000)
        # Restrict examples to distinct spent outpoints and distinguishable outputs.
        solver.add(z3.Or(spend['in0_txid'] != spend['in1_txid'], spend['in0_vout'] != spend['in1_vout']))
        solver.add(spend['out0_script_digest'] != spend['out1_script_digest'])
        solver.add(*conditions)
        result = solver.check()
        if result != expected:
            raise RuntimeError(f'{name}: expected {expected}, got {result}')
        results[name] = str(result)

    # A signature is idealized as authorization of precisely the signer frame.
    # Each signer has its own intent record. None is initially equated to spend.
    hybrid = z3.And(frame(classical) == frame(spend), frame(lattice) == frame(spend))
    slh = frame(recovery) == frame(spend)
    active_leaf = z3.Bool('active_leaf_selected')
    accepted = z3.If(active_leaf, hybrid, slh)
    active_disagreement = z3.Or(differs(classical, spend), differs(lattice, spend))
    check('external_hybrid_joint_consent', z3.unsat, hybrid, active_disagreement)
    check('sitoshi_active_scope', z3.unsat, accepted, active_leaf, active_disagreement)
    check('sitoshi_recovery_scope', z3.unsat, accepted, z3.Not(active_leaf), differs(recovery, spend))
    check('active_leaf_independently_usable', z3.sat, accepted, active_leaf, differs(recovery, spend))
    check('recovery_leaf_independently_usable', z3.sat, accepted, z3.Not(active_leaf),
          differs(classical, spend), differs(lattice, spend))
    # Regression control for the fixture itself. Removing one field from the
    # encoder must make the scope test sensitive to a change in that field.
    check('serializer_omission_control', z3.sat,
          frame(classical, 'out1_amount') == frame(spend, 'out1_amount'),
          classical['out1_amount'] != spend['out1_amount'])
    return results


def normalized(name):
    return re.sub('[^a-z0-9]', '', name.lower())


def measure():
    import oqs
    from contextlib import ExitStack

    mechanisms = {normalized(name): name for name in oqs.get_enabled_sig_mechanisms()}
    samples = []
    with ExitStack() as contexts:
        for name, key_size, old_sig, fixed, old_ms in BASELINE:
            alg = mechanisms[normalized(name)]
            signer = contexts.enter_context(oqs.Signature(alg))
            key = signer.generate_keypair()
            message = hashlib.sha256(('Sitoshi release check ' + name).encode()).digest()
            signature = signer.sign(message)
            if len(key) != key_size or (fixed and len(signature) != old_sig):
                raise ValueError(f'{alg} wire length differs from Turn 1')
            if not 0 < len(signature) <= signer.details['length_signature']:
                raise ValueError(f'{alg} invalid signature length')
            if not signer.verify(message, signature, key) or signer.verify(message + b'x', signature, key):
                raise ValueError(f'{alg} verification control failed')
            samples.append((signer, message, signature, key, []))
        # Rotate which scheme runs first. Each batch reuses a verified signature.
        # This is a warm Python-binding measurement on one key per mechanism.
        for rotation in range(7):
            for signer, message, signature, key, times in samples[rotation:] + samples[:rotation]:
                start = perf_counter_ns()
                for _ in range(32):
                    if not signer.verify(message, signature, key):
                        raise ValueError('verification changed during measurement')
                times.append((perf_counter_ns() - start) / (32 * 1_000_000))
    rows = []
    for baseline, (_, _, sig, key, times) in zip(BASELINE, samples):
        name, _, old_sig, _, old_ms = baseline
        rows.append(dict(name=name, key_B=len(key), archived_sig_B=old_sig, fresh_sig_B=len(sig),
                         archived_ms=old_ms, batch_means_ms=times, median_ms=median(times)))
    return rows, oqs.oqs_version()


def manuscript(results, rows, oqs_version):
    lines = [BEGIN, '= Release evidence under review',
             'The public edition remains v0.1. The council ledger records 0/5 sign-off and an open Red-Team veto.',
             '', '== Which spend did the wallet approve?',
             'The proposed release test binds the transaction version, locktime, spending input index and leaf commitment. For each input it binds the outpoint, previous amount, script commitment and sequence. For each output it binds the amount and script commitment in order.',
             'The Z3 fixture uses two inputs and two outputs. It treats signatures as exact authorizations and script commitments as opaque identities. Its fixed-width encoding is a test fixture. A consensus sighash specification and independent Bitcoin implementation vectors are still required.',
             '#table(columns: (3fr, 1fr), table.header([Solver query], [Result]),']
    for name, result in results.items():
        lines.append(f'[{name.replace("_", " ")}], [{result.upper()}],')
    lines.extend([')', 'SAT on a leaf usability query means a holder can use that leaf independently. UNSAT on a scope query means Z3 found no accepted spend on which a required signer approved different modeled fields. The omission control checks that the fixture detects an unsigned output amount.',
                  '', '== Repeated host verification',
                  f'The second run used liboqs {oqs_version} through its Python binding. Each fresh key signed one digest. Each timing batch verified that signature 32 times. The last column gives the median of seven batch means. The earlier column reproduces the Turn 1 figures. Differences include binding overhead and host timing variation.',
                  '#table(columns: (2fr, 1fr, 1fr, 1fr, 1fr, 1fr), table.header([Mechanism], [Key B], [Earlier sig B], [Fresh sig B], [Earlier ms], [Fresh ms]),'])
    for row in rows:
        name = row['name'].replace('SLH_DSA_PURE_', 'SLH ').replace('_', ' ')
        lines.append(f"[{name}], [{row['key_B']}], [{row['archived_sig_B']}], [{row['fresh_sig_B']}], [{row['archived_ms']:.3f}], [{row['median_ms']:.4f}],")
    lines.extend([')', 'The two Falcon timing rows use variable-length encodings. Turn 7 separately verified Falcon-padded-512 vectors with 897 B keys and 666 B signatures across two keys and four digests per key. Consensus encoding remains under review.',
                  '', '== Wallet recovery and consensus decisions',
                  'Turn 6 measured a 56 B key and 1,292 B signature for raw LMS and a 60 B key and 1,296 B signature for single-level HSS. After the process exited with index 1 reserved, the live journal signed at index 2. Restoring the older snapshot returned index 1. A replacement device still needs a way to establish a fresh index.',
                  'The Schnorr-plus-PQ requirement applies to the active leaf. The SLH recovery leaf can spend independently. In the migration model, universal destination binding protects an existing commitment under the modeled rules. First registration and wallet recovery across reorganizations remain open.',
                  'Turn 4 measured 166 possible SLH checks per input at inherited pricing. Its single-thread block projection was 33,901.8 ms versus 212.8 ms for the honest template. Charging for key and signature bytes limited the tested template to one verification. The initial 520 B item limit still requires an explicit transport rule. The Red-Team veto remains open.', END])
    return '\n'.join(lines)


def refresh(results):
    if hashlib.sha256(PDF.read_bytes()).hexdigest() != V01_SHA:
        raise ValueError('published v0.1 PDF digest mismatch')
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    if source.count(BEGIN) != source.count(END) or source.count(BEGIN) > 1:
        raise ValueError('ambiguous generated section in archival draft')
    rows, oqs_version = measure()
    section = manuscript(results, rows, oqs_version)
    newline = '\r\n' if '\r\n' in source else '\n'
    section = section.replace('\n', newline)
    if BEGIN in source:
        start, stop = source.index(BEGIN), source.index(END)
        if stop < start:
            raise ValueError('out-of-order draft section markers')
        updated = source[:start] + section + source[stop + len(END):]
    else:
        updated = source + newline * 2 + section + newline
    fd, name = tempfile.mkstemp(prefix='.scope-', suffix='.typ', dir=DRAFT.parent)
    staged = Path(name)
    try:
        with os.fdopen(fd, 'wb') as stream:
            stream.write(updated.encode('utf-8'))
        shutil.copymode(DRAFT, staged)
        with tempfile.TemporaryDirectory() as temp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged),
                            str(Path(temp) / 'private-draft.pdf')], check=True, cwd=ROOT)
        if DRAFT.read_bytes() != original:
            raise RuntimeError('draft changed during verification')
        os.replace(staged, DRAFT)
    finally:
        if staged.exists():
            staged.unlink()
    return dict(liboqs=str(oqs_version), measurements=rows, verified_v01_sha256=V01_SHA,
                draft_sha256=hashlib.sha256(updated.encode('utf-8')).hexdigest())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--refresh-draft', action='store_true')
    args = parser.parse_args()
    checks = formal_checks()
    print(json.dumps(dict(z3=z3.get_version_string(), formal=checks), indent=2), flush=True)
    if args.refresh_draft:
        print(json.dumps(refresh(checks), indent=2))
