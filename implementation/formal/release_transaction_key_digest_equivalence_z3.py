"""Check transaction-local digest reuse and replay the F5 and seed-recovery receipts."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3 as z

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
F5 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_f5_merged_covering_literals.py'
RECOVERY = ROOT / 'implementation/crypto/mldsa44_seed_recovery_mined_witness_receipt.py'
NATIVE = ROOT / 'implementation/consensus/pq_transaction_key_commitment_reuse.cpp'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
TITLE = '= Transaction-local key digests and mined ML-DSA recovery'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def prove_digest_reuse():
    # Both implementations read the same validated transaction-local key records.
    # Only the source of the digest differs. Integer atoms stand for arbitrary
    # profiles, byte strings and digests. No injectivity axiom is used.
    atom = z.IntSort()
    digest = z.Function('key_commitment', atom, atom, atom)
    signature_ok = z.Function('signature_ok', atom, atom, atom, atom, z.BoolSort())
    live = z.Array('live', atom, z.BoolSort())
    profiles, keys, stored = [z.Array(n, atom, atom) for n in ('profiles', 'keys', 'stored')]
    slot, query, new_profile, new_key = z.Ints('slot query new_profile new_key')
    requested, expected, message, signature = z.Ints('requested expected message signature')
    results = {}

    def check(name, want, *conditions):
        solver = z.Solver()
        solver.add(*conditions)
        got = solver.check()
        require(got == want, f'{name}: expected {want}, got {got}')
        results[name] = str(got)

    def invariant(valid, algorithms, material, cache):
        return z.Implies(valid[query], cache[query] == digest(algorithms[query], material[query]))

    empty = z.K(atom, z.BoolVal(False))
    before = invariant(live, profiles, keys, stored)
    # Clearing liveness makes arbitrary bytes left in storage unobservable.
    check('transaction_start_and_reset', z.unsat, z.Not(invariant(empty, profiles, keys, stored)))
    after = invariant(z.Store(live, slot, True), z.Store(profiles, slot, new_profile),
                      z.Store(keys, slot, new_key), z.Store(stored, slot, digest(new_profile, new_key)))
    # query is arbitrary. This covers both the written slot and every other slot.
    check('disclosure_preserves_every_slot', z.unsat, before, z.Not(after))
    eligible = z.And(live[query], requested == profiles[query])
    fresh = digest(profiles[query], keys[query])
    verify_this_input = signature_ok(requested, keys[query], message, signature)
    direct = z.And(eligible, fresh == expected, verify_this_input)
    reused = z.And(eligible, stored[query] == expected, verify_this_input)
    check('different_reference_decisions', z.unsat, before, z.Xor(direct, reused))
    check('reference_after_reset_accepted', z.unsat, z.Select(empty, query), direct)
    check('valid_reference_reachable', z.sat, before, direct, reused)
    check('two_distinct_live_keys_reachable', z.sat, before, direct, slot != query,
          live[slot], keys[slot] != keys[query], stored[slot] == digest(profiles[slot], keys[slot]))
    check('matching_key_with_rejected_signature_reachable', z.sat, before, eligible,
          expected == stored[query], z.Not(verify_this_input), z.Not(reused))
    return results


def replay(path):
    proc = subprocess.run([sys.executable, str(path)], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    require(proc.returncode == 0, f'{path.name} exited {proc.returncode}\n{proc.stdout[-1800:]}\n{proc.stderr[-1800:]}')
    return proc.stdout


def replay_recovery():
    output = replay(RECOVERY)
    receipt = None
    for line in reversed(output.splitlines()):
        try:
            row = json.loads(line)
        except ValueError:
            continue
        if isinstance(row, dict) and 'verified_mined_pq_signatures' in row:
            receipt = row
            break
    require(receipt is not None, 'Missing mined-witness receipt')
    expected = {
        'status': 'PASS', 'profile': 'Sitoshi/regtest/ML-DSA-44/seed-recovery/v1',
        'bitcoin_core': '/Satoshi:28.0.0/', 'scan_inclusive': [0, 24],
        'mined_distinct_spends': 4, 'verified_mined_pq_signatures': 4,
        'changed_input_amount_rejections': 4, 'changed_payment_amount_rejections': 4,
        'changed_pq_signature_rejections': 4, 'core_wrong_ec_rejections': 4,
        'core_changed_pq_only_policy_acceptances': 4,
    }
    for field, value in expected.items():
        require(receipt.get(field) == value, f'{field}: expected {value!r}, got {receipt.get(field)!r}')
    require(sorted(receipt.get('paths', [])) == [[0, 0], [0, 22], [1, 1], [1, 24]], 'Recovery paths changed')
    return receipt


def archive():
    section = '''= Transaction-local key digests and mined ML-DSA recovery

Under the SIT-BIP-0002 key-reference model, a node can compute the key commitment when it records a disclosure. Each reference still compares its own expected commitment, checks the profile and verifies its signature against its own message and the selected key. The Z3 induction covers transaction reset and disclosure at an arbitrary slot. It establishes the same reference decision for arbitrary sequences under a shared, validated slot lookup and identical key bytes. The model assumes deterministic commitment and verification functions. The native parser and the F5 timing limit require separate checks.

Turn 2343 measured eight transactions per suite, each with one disclosure and 125 references. Across eight paired timings, digest reuse saved a median 176.389895 CPU ms per OV-Ip batch and 0.776881 CPU ms per ML-DSA-44 batch. Both paths verified all 1,008 signatures. These timings come from the archived native run.

The Turn 2344 recovery receipt reproduced four mined spends under the Sitoshi regtest ML-DSA-44 seed profile. Scanning indices 0 through 24 on both branches found receive indices 0 and 22 and change indices 1 and 24. The independent verifier rejected all four changes in each of three panels covering input amount, payment amount and PQ signature. Stock Bitcoin Core 28.0 rejected all four changed classical signatures and accepted all four PQ-only mutations in its policy test. The result covers bounded discovery and a software signer.
'''
    old = DRAFT.read_bytes()
    text = old.decode('utf-8').replace('\r\n', '\n')
    if TITLE in text.splitlines():
        require(text.count(TITLE) == 1 and section.rstrip() in text, 'Existing archival section differs')
        return 'already present'
    addition = '\n\n' + section
    if b'\r\n' in old:
        addition = addition.replace('\n', '\r\n')
    # Compile beside the source so existing relative imports retain their meaning.
    with tempfile.TemporaryDirectory() as tmp:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release_digest_', suffix='.typ', delete=False) as out:
            candidate = Path(out.name)
        try:
            candidate.write_bytes(old + addition.encode('utf-8'))
            pdf = Path(tmp) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True)
            require(pdf.stat().st_size > 0, 'Empty draft compile')
            require(DRAFT.read_bytes() == old, 'Archival draft changed during compilation')
            shutil.copymode(DRAFT, candidate)
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    require(sha(PUBLIC) == PUBLIC_HASH, 'Public v1.3 digest changed')
    manifest = (PUBLIC.parent / 'SHA256SUMS.txt').read_text().splitlines()
    require(any(PUBLIC_HASH in line.lower() and PUBLIC.name in line for line in manifest), 'v1.3 manifest entry missing')
    sources = {p.name: sha(p) for p in (NATIVE, RECOVERY, F5)}
    proofs = prove_digest_reuse()
    f5 = replay(F5)
    require(any('PASS:' in line and 'F5_TABLE_FROZEN' in line and '21/21' in line for line in f5.splitlines()), 'F5 arithmetic replay did not match Turn 2337')
    receipt = replay_recovery()
    draft_state = archive()
    print(json.dumps({'status': 'PASS', 'z3': z.get_version_string(), 'proofs': proofs,
                      'F5_arithmetic': '21/21', 'seed_recovery_replay': receipt, 'source_sha256': sources,
                      'public_v13_sha256': PUBLIC_HASH, 'draft': draft_state,
                      'timing_provenance': 'Turn 2343 native receipt; timings were not rerun by this gate.'}, sort_keys=True))


if __name__ == '__main__':
    main()
