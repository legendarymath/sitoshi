import ast
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFTS = ROOT / 'specs' / 'drafts'
AES = 'QRUOV-1q31L3-aes'
SHAKE = 'QRUOV-1q31L3-shake'
MAYO = 'MAYO-2'
SUITES = (AES, SHAKE, MAYO)
PAYMENTS = 256
LIMIT = 4_000_000
PUBLIC_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def replay(stage, filename, token):
    source = DRAFTS / filename
    proc = subprocess.run([sys.executable, str(source)], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
    lines = proc.stdout.splitlines()
    passes = [line for line in lines if line.startswith('PASS:') and token in line]
    require(proc.returncode == 0 and len(passes) == 1, proc.stdout[-4000:])
    prefix = stage + '_FIRST = '
    rows = [ast.literal_eval(line[len(prefix):]) for line in lines if line.startswith(prefix)]
    require(len(rows) == 1 and all(k in rows[0] for k in SUITES), stage + ' table output')
    return rows[0], {'pass': passes[0], 'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest()}


def compact_len(n):
    if n < 253:
        return 1
    if n <= 65535:
        return 3
    if n <= 4294967295:
        return 5
    return 9


def signed_fields(suite):
    msg = b'Sitoshi release check of first-spend witness lengths'
    with oqs.Signature(suite) as signer:
        key = signer.generate_keypair()
        sig = signer.sign(msg)
    with oqs.Signature(suite) as verifier:
        require(verifier.verify(msg, sig, key), suite + ' signature verification')
        require(not verifier.verify(msg + b'.', sig, key), suite + ' changed payment')
        require(len(sig) == verifier.details['length_signature'], suite + ' signature width')
        require(len(key) == verifier.details['length_public_key'], suite + ' key width')
    return sum(n + compact_len(n) for n in (len(key), len(sig)))


def fields(aes, shake, table):
    return aes * table[AES] + shake * table[SHAKE] + (PAYMENTS - aes - shake) * table[MAYO]


def solve(label, want, *conditions):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*conditions)
    got = solver.check()
    require(got == want, f'{label} returned {got}')
    return str(got)


def update_draft(section):
    path = DRAFTS / 'SIT-BIP-0001.typ'
    original = path.read_bytes()
    marker = '// release-q31-prefunding-profile-bound-v1'
    block = (marker + '\n' + section + '\n').encode()
    if marker.encode() in original:
        require(original.count(marker.encode()) == 1 and block in original, 'draft marker conflicts with verified text')
        return 'already present'
    with tempfile.TemporaryDirectory() as scratch:
        with tempfile.NamedTemporaryFile(dir=DRAFTS, prefix='q31_profile_bound_', suffix='.typ', delete=False) as tmp:
            staged = Path(tmp.name)
        try:
            staged.write_bytes(original + b'\n\n' + block)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(scratch) / 'draft.pdf')], cwd=ROOT, check=True, timeout=150)
            shutil.copymode(path, staged)
            require(path.read_bytes() == original, 'archive changed during typesetting')
            os.replace(staged, path)
        finally:
            staged.unlink(missing_ok=True)
    return 'updated'


def main():
    public = ROOT / 'specs' / 'releases' / 'Sitoshi-PQ-BTC-v1.3.pdf'
    require(hashlib.sha256(public.read_bytes()).hexdigest() == PUBLIC_SHA, 'public v1.3 digest')
    f6, r6 = replay('F6', 'sit_bip_0002_r6_5_f6_ovis_raise_q31_merge.py', 'F6_TABLE_RECOVERED')
    f8, r8 = replay('F8', 'sit_bip_0002_r6_5_f8_monotone_ratchet_freeze.py', 'F8_RATCHET_FROZEN')
    wire = {suite: signed_fields(suite) for suite in SUITES}
    require(wire == {AES: 23802, SHAKE: 23802, MAYO: 3171}, 'live witness widths differ from T2354')
    require(all(f8[k] >= f6[k] >= wire[k] for k in SUITES), 'first-spend charge below wire width')

    # T2354 published two independently mined endpoints. Remove the two signed
    # witness fields per payment to recover the framing shared by this template.
    framing = 3981052 - fields(148, 0, wire)
    require(framing == 3465277 - fields(0, 123, wire) and framing > 0, 'mined endpoints disagree on framing')

    def weight(aes, shake, table):
        return framing + fields(aes, shake, table)

    # Replay the reported last-fit and first-over prices before using F8.
    for aes, shake, wire_wu, charged_wu in [(148, 0, 3981052, 3981052), (149, 0, 4001683, 4001683), (0, 123, 3465277, 3998728), (0, 124, 3485908, 4023696)]:
        require((weight(aes, shake, wire), weight(aes, shake, f6)) == (wire_wu, charged_wu), 'T2354 boundary replay')

    a, s, k = z3.Ints('aes shake substitutions')
    valid = [a >= 0, s >= 0, a + s <= PAYMENTS, weight(a, s, wire) <= LIMIT, weight(a, s, f6) <= LIMIT]
    seven = z3.If(s < 7, s, 7)
    proofs = {
        'old_feasible_mix_still_over_after_up_to_seven': solve('seven-choice bound', z3.unsat, *valid, z3.Or(weight(a + seven, s - seven, f8) > LIMIT, weight(a + seven, s - seven, wire) > LIMIT)),
        'six_or_fewer_fit_mined_SHAKE_endpoint': solve('six-choice lower bound', z3.unsat, k >= 0, k <= 6, weight(k, 123 - k, f8) <= LIMIT),
        'seven_fit_mined_SHAKE_endpoint': solve('reachable boundary', z3.sat, k == 7, weight(k, 123 - k, f8) <= LIMIT, weight(k, 123 - k, wire) <= LIMIT),
    }
    counts = [0] * 8
    for n in range(PAYMENTS + 1):
        for shake in range(n + 1):
            aes = n - shake
            if max(weight(aes, shake, wire), weight(aes, shake, f6)) > LIMIT:
                continue
            for changed in range(min(7, shake) + 1):
                if max(weight(aes + changed, shake - changed, t) for t in (wire, f8)) <= LIMIT:
                    counts[changed] += 1
                    break
            else:
                raise RuntimeError(f'enumeration disagrees at {aes} AES and {shake} SHAKE')
    require(counts[0] > 0 and counts[7] > 0, 'missing unchanged or tight control')
    witness = {str(i): weight(i, 123 - i, f8) for i in (0, 6, 7)}
    section = ('== QRUOV profile choice before funding\n'
               f'Turn 2354 mined 123 QRUOV-q31-SHAKE and 133 MAYO-2 first spends in a block weighing 3,465,277 WU. The F6 charge was 3,998,728 WU. Applying the F8 candidate gives {witness["0"]:,} WU. Choosing q31-AES before funding for six of the 123 payments gives {witness["6"]:,} WU. Seven choices give {witness["7"]:,} WU. Both profiles have the same measured witness-field length.\n\n'
               f'Across all {sum(counts):,} F6-feasible compositions of the fixed 256-payment template, {sum(counts[1:]):,} exceed the F8 budget with their original profiles. Z3 and exhaustive enumeration agree that at most seven pre-funding choices preserve the QRUOV payment count in every case. The calculation holds transaction framing and the MAYO-2 count fixed. Each funded output retains its committed profile. Independent CPU measurements and Red-Team timing closure remain open.')
    draft = update_draft(section)
    print(json.dumps({'status': 'PASS', 'F6_replay': r6, 'F8_replay': r8, 'signed_witness_fields_B': wire, 'T2354_common_framing_WU': framing, 'T2354_boundary_rows_replayed': 4, 'F8_charged_WU_at_mined_SHAKE_endpoint_by_substitutions': witness, 'F6_feasible_composition_count_by_minimum_substitutions_0_to_7': counts, 'proofs': proofs, 'z3': z3.get_version_string(), 'public_v13_sha256': PUBLIC_SHA, 'draft': draft, 'scope': 'T2354 fixed framing, 256 independent first spends. Candidate charge accounting. Profile selection precedes funding.'}, sort_keys=True))


if __name__ == '__main__':
    main()
