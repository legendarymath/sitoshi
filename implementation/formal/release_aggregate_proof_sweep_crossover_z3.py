"""Find strict BIP141 weight savings for three explicitly defined proof relations."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import struct
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PANELS = (16, 64, 256, 1024)
CASES = ('independent_ml', 'shared_ml_only', 'whole_hybrid')
TEST_PROOF = 49999
MAX_SIZE = (1 << 64) - 1
MARKER = '// release-aggregate-proof-sweep-crossover-v1'
SCHNORR = bytes(64)  # Default hash type. Only the serialized length is used.


def require(ok, message):
    if not ok:
        raise ValueError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 0xffffffff:
        return b'\xfe' + struct.pack('<I', n)
    return b'\xff' + struct.pack('<Q', n)


def item(data):
    return compact(len(data)) + data


def stack(*items):
    return compact(len(items)) + b''.join(item(value) for value in items)


def stock_signature():
    message = b'Sitoshi release audit: aggregate proof wire budget'
    with oqs.Signature('ML-DSA-44') as signer:
        pk = signer.generate_keypair()
        sig = signer.sign(message)
    with oqs.Signature('ML-DSA-44') as verifier:
        require(verifier.verify(message, sig, pk), 'stock signature verification failed')
    require((len(pk), len(sig)) == (1312, 2420), 'unexpected ML-DSA-44 profile')
    return sig


def stripped_body(n):
    inputs = b''.join(i.to_bytes(32, 'little') + struct.pack('<I', 0) + b'\x00' + b'\xff' * 4 for i in range(1, n + 1))
    output_script = b'\x00\x20' + hashlib.sha256(b'fixture output').digest()
    return compact(n) + inputs + compact(1) + struct.pack('<Q', 10000) + item(output_script)


def weight(body, witnesses):
    version, locktime = struct.pack('<I', 2), bytes(4)
    stripped = version + body + locktime
    full = version + b'\x00\x01' + body + witnesses + locktime
    return 3 * len(stripped) + len(full)


def witnesses(case, n, ml, proof=None):
    if proof is None:
        if case == 'independent_ml':
            return stack(ml) * n
        return stack(SCHNORR, ml) + stack(SCHNORR) * (n - 1)
    if case == 'shared_ml_only':
        return stack(SCHNORR, proof) + stack(SCHNORR) * (n - 1)
    return stack(proof) + stack() * (n - 1)


def replaced_wire_bytes(case, n, ml):
    ml_item = len(item(ml))
    if case == 'independent_ml':
        return n * ml_item
    if case == 'shared_ml_only':
        return ml_item
    return n * len(item(SCHNORR)) + ml_item


def symbolic_item(p):
    return p + z3.If(p < 253, 1, z3.If(p < 65536, 3, z3.If(p < 2**32, 5, 9)))


def exclude(description, *conditions):
    solver = z3.Solver()
    solver.add(*conditions)
    result = solver.check()
    require(result == z3.unsat, f'{description}: {result}')


def panel(case, n, ml):
    body = stripped_body(n)
    original = weight(body, witnesses(case, n, ml))
    budget = replaced_wire_bytes(case, n, ml)
    lo, hi = 0, budget
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid + len(compact(mid)) < budget:
            lo = mid
        else:
            hi = mid
    p = z3.Int('proof_payload_bytes')
    exclude(f'{case}/{n} strict cutoff', p >= 0, p <= MAX_SIZE,
            (symbolic_item(p) < budget) != (p <= lo))
    deltas = {}
    for length in (lo, hi, TEST_PROOF):
        actual = original - weight(body, witnesses(case, n, ml, bytes(length)))
        require(actual == budget - length - len(compact(length)), 'serialized weight mismatch')
        deltas[length] = actual
    require(deltas[lo] > 0 and deltas[hi] <= 0 and hi == lo + 1, 'cutoff not attained')
    return {'case': case, 'deposits': n, 'largest_strictly_smaller_proof_B': lo,
            'first_non_saving_proof_B': hi, 'WU_saved_at_cutoff': deltas[lo],
            'WU_saved_at_next_byte': deltas[hi], 'WU_saved_at_49999_B': deltas[TEST_PROOF]}


def threshold(case, ml):
    n = z3.Int('positive_deposit_count')
    cost = len(item(bytes(TEST_PROOF)))
    if case == 'shared_ml_only':
        exclude('shared signature budget is independent of deposit count', n >= 1,
                replaced_wire_bytes(case, n, ml) > cost)
        return None
    first = 1
    while replaced_wire_bytes(case, first, ml) <= cost:
        first += 1
    exclude(f'{case} first saving count', n >= 1,
            (replaced_wire_bytes(case, n, ml) > cost) != (n >= first))
    for count in (first - 1, first):
        body = stripped_body(count)
        delta = weight(body, witnesses(case, count, ml)) - weight(body, witnesses(case, count, ml, bytes(TEST_PROOF)))
        require((delta > 0) == (count == first), 'serialized deposit threshold mismatch')
    return first


def replay_carriage_control():
    path = ROOT / 'implementation/formal/redteam_t017_proof_carriage_weight.py'
    proc = subprocess.run([sys.executable, str(path)], cwd=ROOT, text=True, stdout=subprocess.PIPE, check=True)
    def walk(value):
        if isinstance(value, dict):
            yield value
            for child in value.values():
                yield from walk(child)
        elif isinstance(value, list):
            for child in value:
                yield from walk(child)
    try:
        reports = [json.loads(proc.stdout)]
    except json.JSONDecodeError:
        reports = [json.loads(line) for line in proc.stdout.splitlines() if line.lstrip().startswith('{')]
    records = [r for r in walk(reports) if 'shard' in r and 'minimum_full_tx_wu' in r]
    for shard, floor in ((6, 320248), (7, 276), (8, 3446)):
        require(any(r['shard'] == shard and r['minimum_full_tx_wu'] == floor for r in records), f'T2744 shard {shard} replay mismatch')


def public_hash():
    directory = ROOT / 'specs/releases'
    pdf = directory / 'Sitoshi-PQ-BTC-v1.3.pdf'
    entries = [line for line in (directory / 'SHA256SUMS.txt').read_text().splitlines() if pdf.name in line]
    require(len(entries) == 1, 'ambiguous v1.3 checksum record')
    digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
    require(re.search(r'(?<![0-9a-f])' + digest + r'(?![0-9a-f])', entries[0].lower()) is not None, 'v1.3 checksum mismatch')
    return digest


def section(rows, first):
    labels = {'independent_ml': 'Independent ML-DSA', 'shared_ml_only': 'Shared ML-DSA only', 'whole_hybrid': 'Shared ML-DSA and all Schnorr signatures'}
    cells = []
    for case in CASES:
        sizes = [str(r['largest_strictly_smaller_proof_B']) for r in rows if r['case'] == case]
        cells.append('[' + labels[case] + '], ' + ', '.join('[' + s + '] ' for s in sizes) + ',')
    return '\n'.join([MARKER, '== Aggregate proof budgets for Bitcoin sweeps',
        'Each cell gives the largest single proof payload in bytes that strictly reduces transaction weight for the stated authorization relation. The first column of numbers covers 16 deposits.',
        '#table(columns: 5, [Authorization replaced], [16], [64], [256], [1,024],', *cells, ')',
        'The first row replaces one 2,420-byte ML-DSA-44 signature per deposit. The second replaces the single shared ML-DSA signature in the SIT-BIP-0103 comparison and retains every default-hash-type Schnorr signature. The third requires a proof of both signature checks for the entire payment. All rows keep the same payment, public-key data and input count within each comparison.',
        f'A 49,999-byte proof first saves weight at {first["independent_ml"]} deposits for independent ML-DSA signatures and at {first["whole_hybrid"]} deposits for the complete hybrid relation. Replacing the shared ML-DSA signature alone has a fixed byte budget at every deposit count.',
        'The serializer includes the witness marker, flag, stack counts and CompactSize item lengths. It uses synthetic transaction fixtures and places one proof item in the first input. Any additional commitments, public data or carriage inputs consume part of the saving. The calculation establishes a target for a prover. Cryptographic validity, consensus support and verifier CPU require separate evidence.',
        'Turn 2748 measured the existing hybrid authorization on precomputed payment digests. At 256 deposits, median one-core CPU time was 25.928 ms for batched Schnorr checks with one ML-DSA verification and 77.257 ms for individual Schnorr checks with the same ML-DSA verification. These measurements cover authorization CPU. The R6.5 block-connection veto remains open.', ''])


def archive(block):
    original = DRAFT.read_bytes()
    encoded = block.encode('utf-8')
    if MARKER.encode() in original:
        require(original.count(MARKER.encode()) == 1 and encoded in original, 'existing archive section differs')
        return 'already archived'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
        candidate = Path(stream.name)
    try:
        candidate.write_bytes(original + b'\n\n' + encoded)
        with tempfile.TemporaryDirectory() as tempdir:
            preview = Path(tempdir) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(preview)], cwd=ROOT, check=True)
            require(preview.read_bytes().startswith(b'%PDF-'), 'draft preview missing')
        require(DRAFT.read_bytes() == original, 'draft changed during verification')
        candidate.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'compiled and archived'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    for n, prefix in ((252, 1), (253, 3), (65535, 3), (65536, 5), (2**32 - 1, 5), (2**32, 9)):
        require(len(compact(n)) == prefix, 'CompactSize boundary mismatch')
        require(z3.simplify(symbolic_item(z3.IntVal(n))).as_long() == n + prefix, 'symbolic boundary mismatch')
    ml = stock_signature()
    replay_carriage_control()
    rows = [panel(case, n, ml) for case in CASES for n in PANELS]
    first = {case: threshold(case, ml) for case in CASES}
    digest = public_hash()
    draft = archive(section(rows, first)) if args.archive else 'read-only replay'
    print(json.dumps({'status': 'verified', 'panels': rows, 'first_saving_deposits_at_49999_B': first,
                      'T2744_replayed_shards_with_checked_floors': [6, 7, 8], 'public_v1_3_sha256': digest,
                      'draft': draft, 'scope': 'Matched witness substitution in synthetic transactions. Production proof bytes and verification CPU remain open.'}))


if __name__ == '__main__':
    main()
