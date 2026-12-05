"""Check the minimum H2 migration schedule for fixed-exposure legacy UTXOs."""
import argparse
from functools import lru_cache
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
CAP = 100_000_000
PUBLIC_HASH = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
MIGRATION_HASH = '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def steps(value, cap=CAP):
    return (value + cap - 1) // cap


def prove_schedule():
    value, returned, a, b = z3.Ints('value returned a b')

    def rounds(amount):
        return (amount + CAP - 1) / CAP

    change = z3.If(value > CAP, value - CAP, 0)
    # Apply the split lemma inductively to any finite list of same-script outputs.
    # Untouched UTXOs contribute equally before and after each block.
    violations = {
        'splitting_change_reduces_remaining_rounds': z3.And(a >= 0, b >= 0, rounds(a) + rounds(b) < rounds(a + b)),
        'one_legal_input_removes_more_than_one_round': z3.And(value > 0, returned >= 0, value - returned <= CAP, rounds(value) > 1 + rounds(returned)),
        'greedy_change_breaks_the_cap_or_fails_to_remove_one_round': z3.And(value > 0, z3.Or(change < 0, value - change > CAP, change >= value, rounds(value) != 1 + rounds(change))),
    }
    results = {}
    for name, violation in violations.items():
        solver = z3.Solver()
        solver.set(timeout=20000)
        solver.add(violation)
        result = solver.check()
        require(result == z3.unsat, f'{name}: {result}')
        results[name] = str(result)
    require(steps(0) == 0, 'empty-wallet base case')
    return results


@lru_cache(None)
def partitions(total, smallest=1):
    if total == 0:
        return ((),)
    return tuple((first,) + rest for first in range(smallest, total + 1)
                 for rest in partitions(total - first, first))


def check_small_wallets():
    # This independent oracle searches every positive debit and every division
    # of the change. Legal zero-debit steps are also covered by the Z3 bound.
    cap = 4

    @lru_cache(None)
    def minimum(wallet):
        if not wallet:
            return 0
        options = []
        for index, value in enumerate(wallet):
            untouched = wallet[:index] + wallet[index + 1:]
            for debit in range(1, min(value, cap) + 1):
                for change in partitions(value - debit):
                    successor = tuple(sorted(untouched + change))
                    options.append(1 + minimum(successor))
        return min(options)

    count = 0
    for total in range(13):
        for wallet in partitions(total):
            require(minimum(wallet) == sum(steps(v, cap) for v in wallet), f'schedule mismatch for {wallet}')
            count += 1
    return {'wallets': count, 'maximum_units': 12, 'cap_units': cap}


def schedule_examples():
    wallets = ((CAP, CAP), (CAP // 2, 3 * CAP // 2), (50 * CAP,))
    rows = []
    fee = 1000
    for wallet in wallets:
        payments = []
        for balance in wallet:
            while balance:
                debit = min(balance, CAP)
                require(debit > fee, 'example cannot fund a positive destination output')
                payments.append(debit - fee)
                balance -= debit
        require(len(payments) == sum(steps(v) for v in wallet), 'constructed schedule misses bound')
        rows.append({'utxos_sat': wallet, 'eligible_blocks': len(payments), 'destination_sat': sum(payments), 'fee_per_spend_sat': fee})
    require(sum(wallets[0]) == sum(wallets[1]), 'comparison changed the principal')
    require([r['eligible_blocks'] for r in rows] == [2, 3, 50], 'schedule regression')
    require(rows[2]['destination_sat'] == 4_999_950_000, 'Turn 75 payment regression')
    return rows


def replay(rel_path):
    proc = subprocess.run([sys.executable, str(ROOT / rel_path)], cwd=ROOT, capture_output=True, timeout=120)
    require(proc.returncode == 0, f'{rel_path} exited {proc.returncode}: ' + (proc.stderr + proc.stdout)[-1500:].decode(errors='replace'))
    return proc.stdout


def recovery_replay():
    output = replay('implementation/crypto/mldsa44_portable_seed_restore.py').decode()
    decoder = json.JSONDecoder()
    rows = {}
    rejections = None
    for match in re.finditer(r'\{', output):
        try:
            record, _ = decoder.raw_decode(output, match.start())
        except ValueError:
            continue
        if 'other_enrollment_rejections' in record:
            rejections = record['other_enrollment_rejections']
        if 'public_fixture_seed_hex' in record:
            rows[record['public_fixture_seed_hex']] = record
    original = bytes(range(32))
    alternate = bytes([original[0] ^ 1]) + original[1:]
    require(set(rows) == {original.hex(), alternate.hex()} and rejections == 2, 'Turn 77 fixture or control mismatch')
    for row in rows.values():
        sizes = (row['public_key_B_compared'], row['expanded_secret_B_compared'], row['verified_signature_B'])
        require(sizes == (1312, 2560, 2420), 'Turn 77 comparison widths changed')
    altered = rows[alternate.hex()]
    require(altered['enrolled_pk_sha256'] == 'd396359cca9c4910615c93c2b64f26e9fbaff30a44361fbd21f0dca8af87b4b2', 'alternate public-key digest changed')
    require(altered['public_fixture_expanded_sk_sha256'] == '31d7b9905b069101b1d4b041b63174d2b4e8e69e189c178ac349627a297dfebf', 'alternate test secret digest changed')
    return {'enrollments': len(rows), 'other_enrollment_rejections': rejections, 'public_key_B': 1312, 'expanded_secret_B': 2560, 'signature_B': 2420}


def update_archive(section):
    before = DRAFT.read_bytes()
    addition = section.encode()
    if section.splitlines()[0].encode() in before:
        require(addition in before, 'existing archival section differs from this receipt')
        return 'already recorded'
    after = before.rstrip(b'\r\n') + b'\n\n' + addition + b'\n'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as temp:
        # Keep source beside the real draft so relative Typst imports resolve.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as source:
            candidate = Path(source.name)
        try:
            candidate.write_bytes(after)
            pdf = Path(temp) / 'draft.pdf'
            binary = shutil.which('typst')
            if binary:
                subprocess.run([binary, 'compile', '--root', str(ROOT), str(candidate), str(pdf)], check=True, timeout=90)
                rendered = pdf.read_bytes()
            else:
                import typst
                rendered = typst.compile(str(candidate), root=str(ROOT))
            require(rendered.startswith(b'%PDF-'), 'draft rendering failed')
            require(DRAFT.read_bytes() == before, 'archival source changed during verification')
            shutil.copymode(DRAFT, candidate)
            os.replace(candidate, DRAFT)
        finally:
            if candidate.exists():
                candidate.unlink()
    return 'rendered and recorded'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    proofs = prove_schedule()
    exhaustive = check_small_wallets()
    rows = schedule_examples()
    migration = digest(replay('implementation/formal/migration_destination_binding_z3.py'))
    require(migration == MIGRATION_HASH, 'external destination-binding proof receipt changed')
    recovery = recovery_replay()
    release_dir = ROOT / 'specs/releases'
    public = digest((release_dir / 'Sitoshi-PQ-BTC-v0.1.pdf').read_bytes())
    require(public == PUBLIC_HASH, 'published v0.1 digest mismatch')
    section = f'''= How many blocks does a fragmented legacy balance need?

SIT-BIP-0401 H2 permits one exposed input per block and a net decrease of at most 1 BTC. For a wallet migrating fixed-exposure legacy outputs, round each output up to a whole number of BTC and add the resulting counts. This gives the minimum number of eligible blocks needed to empty the wallet when each spend can be included immediately. The model counts fees in the debit, keeps all change at the byte-identical source script, and assumes sufficient space for each spend and no outside funding.

Two wallets each hold 2 BTC. Two 1 BTC outputs need {rows[0]['eligible_blocks']} blocks. Outputs of 0.5 and 1.5 BTC need {rows[1]['eligible_blocks']} blocks because the second output must be spent in stages. Z3 checked that splitting change among any number of outputs cannot shorten the schedule. A separate search checked {exhaustive['wallets']} small wallets. For the Turn 75 fixture, one 50 BTC output yielded {rows[2]['destination_sat']:,} sat after {rows[2]['eligible_blocks']} spends at 1,000 sat each. Competition for the block slot can extend the wait. This calculation assumes the input classification throughout and leaves the H1 exposure review open.

== ML-DSA-44 wallet recovery

The Turn 77 replay compared the full 1,312-byte public key and 2,560-byte expanded secret for each of two public 32-byte seeds that differ by one bit. Each restored key produced a verified 2,420-byte signature. Both cross-enrollment checks failed as required. The fixtures cover raw key-generation seeds on the tested build. Mnemonic derivation, authenticated backup framing and device signing remain under review.'''
    edit = update_archive(section) if args.update_draft else 'verification only'
    print(json.dumps({'z3_version': z3.get_version_string(), 'proofs': proofs, 'small_wallet_search': exhaustive, 'examples': rows, 'external_migration_stdout_sha256': migration, 'turn77_replay': recovery, 'public_v01_sha256': public, 'archival_edit': edit, 'archival_typst_sha256': digest(DRAFT.read_bytes())}, indent=2))
    print('PASS Hourglass scheduling bound, exact wallet search, migration proof and enrolled-key replay')


if __name__ == '__main__':
    main()
