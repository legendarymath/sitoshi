"""Check relay bytes for amortized MAYO-1 + SQIsign disclosure against padded Falcon."""
import argparse
import hashlib
import json
import math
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
FALCON = ('Falcon-padded-512',)
JOINT = ('MAYO-1', 'SQIsign-p324-3')
TITLE = '== Shared enrollment for MAYO-1 and SQIsign payment batches'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact(value):
    if 0 <= value < 253:
        return bytes([value])
    for marker, width in [(253, 2), (254, 4), (255, 8)]:
        if 253 <= value < 1 << (8 * width):
            return bytes([marker]) + value.to_bytes(width, 'little')
    raise ValueError('value outside CompactSize domain')


def field(data, prefixed):
    return compact(len(data)) + data if prefixed else data


def signed_fixtures():
    # Both profiles authorize the same ordered synthetic payment digests.
    slots = (0, 1, 1, 0)
    digests = [hashlib.sha256(b'Sitoshi joint disclosure research fixture' + bytes([i, group])).digest() for i, group in enumerate(slots)]
    keys, signatures = {}, {}
    for name in FALCON + JOINT:
        keys[name], signatures[name] = [], [None] * len(slots)
        for group in range(2):
            with oqs.Signature(name) as signer, oqs.Signature(name) as verifier:
                key = signer.generate_keypair()
                keys[name].append(key)
                for i, slot in enumerate(slots):
                    if group != slot:
                        continue
                    sig = signer.sign(digests[i])
                    require(verifier.verify(digests[i], sig, key), 'stock signature failed')
                    require(not verifier.verify(digests[(i + 1) % len(slots)], sig, key), 'changed payment passed')
                    signatures[name][i] = sig
        require(keys[name][0] != keys[name][1], 'fixture enrollments coincide')
        require(len(set(map(len, keys[name]))) == 1, 'variable key length')
        require(len(set(map(len, signatures[name]))) == 1, 'variable signature length')
    require([len(signatures[name][0]) for name in JOINT + FALCON] == [464, 200, 666], 'T2631 detached sizes differ on this backend')
    require(len(keys[JOINT[1]][0]) == 83 and len(keys[FALCON[0]][0]) == 897, 'archived public-key sizes differ')
    return slots, keys, signatures


def encode(profile, prefixed, slots, keys, signatures):
    # One format/profile byte, group and payment counts, keys in group order,
    # then a group index and profile-ordered signatures for each known payment.
    tag = 1 + 2 * int(prefixed) + int(profile == JOINT)
    groups = len(keys[profile[0]])
    wire = bytearray(bytes([tag]) + compact(groups) + compact(len(slots)))
    for group in range(groups):
        for name in profile:
            wire.extend(field(keys[name][group], prefixed))
    for i, group in enumerate(slots):
        wire.extend(compact(group))
        for name in profile:
            wire.extend(field(signatures[name][i], prefixed))
    return bytes(wire)


def rule_out(solver, condition, label):
    solver.push()
    solver.add(condition)
    result = solver.check()
    detail = str(solver.model()) if result == z3.sat else str(result)
    solver.pop()
    require(result == z3.unsat, f'{label}: {detail}')


def crossover(prefixed, slots, keys, signatures):
    widths, measured = {}, {}
    for profile in (FALCON, JOINT):
        key_bytes = sum(len(field(keys[name][0], prefixed)) for name in profile)
        sig_bytes = sum(len(field(signatures[name][0], prefixed)) for name in profile)
        widths[profile] = key_bytes, sig_bytes
        measured[profile] = len(encode(profile, prefixed, slots, keys, signatures))
        common = 1 + len(compact(2)) + len(compact(len(slots))) + sum(len(compact(i)) for i in slots)
        require(measured[profile] == common + 2 * key_bytes + len(slots) * sig_bytes, 'serialized fixture disagrees with the model')

    fk, fs = widths[FALCON]
    jk, js = widths[JOINT]
    premium, saving = jk - fk, fs - js
    require(premium >= saving > 0, 'expected a positive, reachable disclosure crossover')
    n, g, common_bytes = z3.Ints('payments enrollment_groups common_bytes')
    # Group assignments, index lengths, counts and the profile tag contribute
    # equal byte lengths to both profiles, even across CompactSize boundaries.
    solver = z3.Solver()
    solver.add(g >= 1, n >= g, common_bytes >= 0)
    falcon_bytes = common_bytes + g * fk + n * fs
    joint_bytes = common_bytes + g * jk + n * js
    first = (g * premium) / saving + 1
    rule_out(solver, z3.Xor(joint_bytes < falcon_bytes, n >= first), 'strict crossover')
    rule_out(solver, z3.Xor(joint_bytes == falcon_bytes, n * saving == g * premium), 'tie')
    first_one = premium // saving + 1
    require(jk + (first_one - 1) * js >= fk + (first_one - 1) * fs, 'lower neighbor')
    require(jk + first_one * js < fk + first_one * fs, 'first smaller batch')
    return dict(falcon_key_B=fk, joint_keys_B=jk, falcon_signature_B=fs, joint_signatures_B=js, extra_B_per_group=premium, saved_B_per_payment=saving, first_strict_saving_one_group=first_one, fixture_falcon_B=measured[FALCON], fixture_joint_B=measured[JOINT])


def replay_archived_bounds():
    # Independently reproduce T2632's fixed-width rank capacity for stock
    # ML-DSA-44. A hint is a subset of up to 80 of 4 * 256 positions.
    populations = sum(math.comb(1024, weight) for weight in range(81))
    rank = z3.Int('hint_rank')
    solver = z3.Solver()
    solver.add(rank >= 0, rank < populations)
    rule_out(solver, rank >= 256**51, '51-byte rank capacity')
    solver.add(rank == 256**50)
    require(solver.check() == z3.sat, 'expected a legal rank outside 50 bytes')
    # Replay the original SIT-BIP-0002 wallet-tree proof through its own CLI.
    script = ROOT / 'implementation/formal/release_wallet_lost_topology_root_search_z3.py'
    run = subprocess.run([sys.executable, str(script)], cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True)
    rows = [json.loads(line) for line in run.stdout.splitlines() if line.startswith('{')]
    require(any(r.get('status') == 'passed' and r.get('z3_split_index_cases_unsat') == 23 for r in rows), 'T2619 split-index receipt missing')


def verify_manifest():
    releases = ROOT / 'specs/releases'
    seen = set()
    for line in (releases / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        expected, entry = line.split(maxsplit=1)
        name = Path(entry.strip().lstrip('*')).name
        require(name not in seen, 'duplicate manifest entry')
        observed = hashlib.sha256((releases / name).read_bytes()).hexdigest()
        require(observed == expected.lower(), f'release digest mismatch for {name}')
        if name == 'Sitoshi-PQ-BTC-v1.3.pdf':
            require(observed.startswith('857942bd84ac'), 'v1.3 differs from council inventory')
        seen.add(name)
    historical = {f'Sitoshi-PQ-BTC-v0.{i}.pdf' for i in range(1, 10)} | {f'Sitoshi-PQ-BTC-v1.{i}.pdf' for i in range(4)}
    require(historical <= seen and seen == {p.name for p in releases.glob('*.pdf')}, 'incomplete public manifest')
    return len(seen)


def archive(results):
    paragraphs = [TITLE, 'This transport experiment discloses each enrolled public key once. Both profiles use the same ordered payments and the same enrollment assignment. Each payment carries its group index. In the joint profile both keys belong to that group, and every payment carries both signatures. The receiver already knows the payment digests.']
    for name, description in [('fixed', 'With profile-defined field widths'), ('prefixed', 'With a CompactSize length before every key and signature')]:
        row = results[name]
        paragraphs.append(f"{description}, the joint enrollment costs {row['extra_B_per_group']} additional bytes per group and saves {row['saved_B_per_payment']} bytes per payment. For a single enrollment, the first strictly smaller joint batch contains {row['first_strict_saving_one_group']} payments. For several enrollments, multiply the number of groups by the additional bytes per group, divide by the saving per payment, round down and add one. Z3 checked the strict inequality and the equality case.")
    paragraphs.extend(['Turn 2631 measured median verification times of 4.0404165 ms for the joint profile and 0.045953 ms for padded Falcon on one pinned host CPU. The shared-enrollment result prices relay bytes. Each joint payment still requires both stock verifications.', 'Turn 2630 sampled three SQIsign trials per operation and budget on Linux. Payment verification passed all three trials at 64 KiB and key generation passed all three at 96 KiB. The budgets include caller buffers and the mapped worker stack. Library heap and physical-device measurements remain open.', 'At Turn 2633 the council had two approvals and an open R6.5 veto. The source trace linked the values reported by shard 68 to literals at its output site. Frozen-row workload acceptance, paired timing against an identified honest-block reference, and physical Linux arm64, Apple M and riscv64 receipts remained outstanding.'])
    section = ('\n\n' + '\n\n'.join(paragraphs) + '\n').encode()
    original = DRAFT.read_bytes()
    if TITLE.encode() in original:
        require(section in original, 'existing section differs from passing evidence')
        return 'matching section already archived'
    # Compile beside the source so relative includes resolve in the same way.
    with tempfile.TemporaryDirectory() as out, tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
        candidate = Path(tmp.name)
        try:
            tmp.write(original + section)
            tmp.close()
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(out) / 'preview.pdf')], cwd=ROOT, check=True)
            os.chmod(candidate, stat.S_IMODE(DRAFT.stat().st_mode))
            require(DRAFT.read_bytes() == original, 'draft changed during preview; retry against current draft')
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'preview compiled and section archived'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    manifest_count = verify_manifest()
    replay_archived_bounds()
    slots, keys, signatures = signed_fixtures()
    rows = {name: crossover(prefixed, slots, keys, signatures) for name, prefixed in [('fixed', False), ('prefixed', True)]}
    receipt = dict(status='passed', formats=rows, payments_per_profile=len(slots), distinct_enrollments_per_profile=len(set(slots)), stock_signatures_verified=sum(map(len, signatures.values())), T2632_fixed_rank_B=51, T2619_unsat_cases=23, manifest_pdfs_checked=manifest_count, scope='Matched enrollment assignments, complete first disclosure, known ordered digests, and fixed-size stock fields. The large-batch thresholds are exact serialized-length calculations. No large-batch timing, charged weight or physical verifier measurement.')
    if args.archive:
        receipt['archive'] = archive(rows)
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
