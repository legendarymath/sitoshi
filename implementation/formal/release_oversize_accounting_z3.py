"""Release audit for the proposed typed PQ leaf. Run from any directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from z3 import And, Int, Not, Or, Solver, Sum, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
V01_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
PROFILES = {'ML-DSA-44': (1312, 2420), 'Falcon-padded-512': (897, 666), 'SLH-DSA-SHA2-128s': (32, 7856)}
WIDTHS = sorted({width for pair in PROFILES.values() for width in pair if width > 520})


def check(results, label, expected, *constraints):
    solver = Solver()
    solver.add(*constraints)
    result = solver.check()
    if result != expected:
        detail = solver.model() if result == sat else solver.reason_unknown() if str(result) == 'unknown' else ''
        raise RuntimeError(f'{label}: expected {expected}, got {result} {detail}')
    results[label] = str(result)


def tagged_bytes(counts):
    return Sum([width * count for width, count in zip(WIDTHS, counts)])


def invariant(initial, live, consumed, charged):
    return And(*[count >= 0 for count in live], consumed >= 0, charged >= consumed,
               initial == tagged_bytes(live) + consumed)


def accounting():
    results = {}
    initial, consumed, charged, extra = [Int(name) for name in ('initial', 'consumed', 'charged', 'extra')]
    live = [Int(f'live_{width}') for width in WIDTHS]
    nonnegative = And(*[count >= 0 for count in live])
    before = invariant(initial, live, consumed, charged)
    check(results, 'entry_invariant_violation', unsat, nonnegative,
          initial == tagged_bytes(live), Not(invariant(initial, live, 0, 0)))
    # All live counts include both stacks. An ordinary instruction cannot touch a tag.
    check(results, 'ordinary_step_invariant_violation', unsat, before, extra >= 0,
          Not(invariant(initial, live, consumed, charged + extra)))
    # External baseline covers the ordinary BIP342 initial-argument size check only.
    pk, sig = Int('public_key_bytes'), Int('signature_bytes')
    normal_size = And(pk > 0, sig > 0, pk <= 520, sig <= 520)
    check(results, 'ordinary_size_control_schnorr', sat, normal_size, pk == 32, sig == 64)
    for name, (key_bytes, sig_bytes) in PROFILES.items():
        check(results, name + '/ordinary_size_gate', unsat, normal_size, pk == key_bytes, sig == sig_bytes)
        removed = [int(key_bytes == width) + int(sig_bytes == width) for width in WIDTHS]
        guard = And(*[count >= need for count, need in zip(live, removed)])
        after = [count - need for count, need in zip(live, removed)]
        discharged = sum(width * need for width, need in zip(WIDTHS, removed))
        price = key_bytes + sig_bytes
        check(results, name + '/pq_step_invariant_violation', unsat, before, guard,
              Not(invariant(initial, after, consumed + discharged, charged + price)))
        # One correctly shaped pair must reach an empty live set with the stated debit.
        check(results, name + '/one_pair_accounting_feasible', sat, before, guard,
              *[count == need for count, need in zip(live, removed)], consumed == 0, charged == 0,
              *[count == 0 for count in after], invariant(initial, after, consumed + discharged, charged + price))
    empty = And(*[count == 0 for count in live])
    check(results, 'successful_exit_with_unpaid_admitted_bytes', unsat, before, empty, charged < initial)
    check(results, 'nonempty_success_control', sat, before, empty, initial > 0, charged == initial)
    return results


def compact_size(n):
    if n < 0 or n >= 2**64:
        raise ValueError(n)
    if n < 253:
        return bytes([n])
    for tag, size in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * size):
            return bytes([tag]) + n.to_bytes(size, 'little')


def witness_size(lengths):
    return len(compact_size(len(lengths)) + b''.join(compact_size(n) + bytes(n) for n in lengths))


def replay_weight():
    # Turn 9 Core receipts are (serialized bytes, weight). Turn 15 independently records 369 stripped bytes.
    receipts = {'full': (30283, 31390), 'first_use': (25023, 26130)}
    labels = (0, 1, 0, 2, 1, 3, 2, 0)
    rows = {}
    for mode, expected in receipts.items():
        seen = set()
        stacks = []
        for key in labels:
            carries_key = mode == 'full' or key not in seen
            stacks.append(witness_size([2420, 1312] if carries_key else [2420]))
            seen.add(key)
        witness_region = 2 + sum(stacks)  # marker and flag are outside the per-input budgets
        size, weight = 369 + witness_region, 4 * 369 + witness_region
        if (size, weight) != expected:
            raise RuntimeError(f'{mode}: reconstructed {(size, weight)}, archived {expected}')
        rows[mode] = {'bytes': size, 'WU': weight, 'budget_by_input': [50 + size_i for size_i in stacks]}
    gaps = [max(0, 3732 - budget) for budget in rows['first_use']['budget_by_input']]
    if gaps != [0, 0, 1258, 0, 1258, 0, 1258, 1258]:
        raise RuntimeError(f'Per-input receipt mismatch: {gaps}')
    return rows


SECTION = '''// BEGIN release audit: typed operand accounting
= Candidate consensus rule for oversized PQ operands

This section specifies the proposed size exception for the SIT-BIP-0002 leaf version `0xc2`. It applies only when validating that candidate leaf. Council review remains open.

+ Apply the exception only to initial witness arguments after separating the script, control block and any annex. Tag each argument longer than 520 bytes. Reject it unless its length matches a registered key or signature width. Script pushes retain the 520-byte limit. A matching width admits an argument for inspection by the PQ check. The committed leaf must identify the algorithm independently of the argument length.
+ The PQ check takes the signature, public key and committed key hash in the leaf's prescribed stack order. Check the algorithm-specific encodings and lengths, compare the hash of the supplied key with the commitment, and require sufficient remaining input budget. Debit the full serialized key length plus signature length before invoking the signature verifier. A failed required check rejects the spend. A successful check consumes both operands and leaves no tagged result.
+ Ordinary instructions must reject an operation that reads, copies, moves, hashes, sizes or discards a tagged operand. This includes implicit stack operations and transfers to the alternate stack. An instruction operating entirely on ordinary operands may leave tagged operands below them untouched.
+ Every successful exit must account for all admitted tags on both stacks. An early-success rule may never bypass admission or this final check. Reviewers must check the decoder, conditional execution, alternate stack and every success return against these requirements before lifting the veto.

== What the accounting proof establishes

The model counts live tags separately at each registered width. At entry their total byte length equals the admitted oversized bytes. An ordinary step preserves the counts. A successful PQ step removes the selected pair's tags and charges the full key and signature lengths, including any ordinary-sized operand. Induction then bounds admitted oversized bytes by the cumulative PQ debit at every successful exit. The proof assumes each interpreter transition implements the stated rule. Signature validity, transaction authorization, work on rejected spends and compatibility with other leaf versions require separate checks.

The RunPod leaf model matched 33 of 33 vectors with a fixed digest and a Schnorr stub. The independent Red-Team search found zero oversized bytes stuffed, copied or hashed by ordinary instructions in accepted executions through five opcodes from its 13-opcode alphabet. The proposed fixed-width Falcon accounting here uses Falcon-padded-512. The archived variable-length Falcon timing belongs to a separate encoding.

== Verification cost and wallet compatibility

Turn 8 measured primitive verification time on the host and used a block model to estimate single-threaded verification time. With full operand pricing, modeled worst-case and honest times were 19.1 and 18.1 ms for ML-DSA-44, 94.5 and 83.6 ms for Falcon-512, and 218.8 and 213.2 ms for SLH-DSA-SHA2-128s. The SLH model allowed 507 checks at the upper bound and 494 in the honest workload. These figures cover signature verification in the model.

For SIT-BIP-0301, Bitcoin Core decoded the eight-input interleaved fixture at 31,390 WU with a key on every input and 26,130 WU with first-use keys. Both fixtures required eight signatures. Four key-omitting inputs each have 2,474 budget units against a 3,732-unit ML-DSA-44 debit. The 1,258-unit shortfall is per input. The 5,260 WU serialization saving therefore coexists with a failed per-input funding check. First-use references need a separately specified funding and key-retrieval rule.

SIT-BIP-0101 instead authorizes a same-key sweep with one ML-DSA signature and separately salted commitments. The eight-input fixture measured 31,610 WU with independent signatures and 5,708 WU with the sweep. The 32-input fixture measured 125,282 and 10,460 WU, respectively. Host median checks for the eight-input pair were 176.97 and 35.22 microseconds across 15 checks of decoded transactions, including the digest, commitment checks and liboqs calls. This profile changes the authorization policy and requires a separate review from the hybrid active leaf.
// END release audit: typed operand accounting'''


def stage_draft():
    original = DRAFT.read_bytes()
    section = SECTION.encode('utf-8')
    marker = section.splitlines()[0]
    if marker in original and section not in original:
        raise RuntimeError('The accounting section has been edited; reconcile it before staging.')
    candidate = original if section in original else original.rstrip(b'\r\n') + b'\n\n' + section + b'\n'
    # Keep the candidate beside the original so relative Typst imports resolve identically.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release-check-', suffix='.typ', delete=False) as handle:
        source = Path(handle.name)
    try:
        source.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)], check=True)
            if not pdf.read_bytes().startswith(b'%PDF-'):
                raise RuntimeError('Private compile did not produce a PDF')
        if DRAFT.read_bytes() != original:
            raise RuntimeError('Archival draft changed during private compile')
        if candidate != original:
            shutil.copymode(DRAFT, source)
            os.replace(source, DRAFT)
        return hashlib.sha256(candidate).hexdigest()
    finally:
        source.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage-draft', action='store_true')
    args = parser.parse_args()
    report = {'z3': accounting(), 'turn_9_weight_replay': replay_weight()}
    digest = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    if digest != V01_SHA:
        raise RuntimeError(f'Public v0.1 digest mismatch: {digest}')
    report['verified_public_v01_sha256'] = digest
    if args.stage_draft:
        report['privately_compiled_typst_source_sha256'] = stage_draft()
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
