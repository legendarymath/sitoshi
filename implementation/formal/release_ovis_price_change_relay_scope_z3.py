"""Check the relay scope of the OV-Is price correction requested at Turn 2346.

Run from any directory with the Core pod's Python, liboqs, Z3 and Typst.
The numeric block control is a charge assignment, not a serialized block.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
F5 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_f5_merged_covering_literals.py'
F5_SHA = '38303b46467eb3f9925e7e211902bb53611ef8c5eb6810c178dbb0bb75933db7'
PUBLIC_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
NEXT_SHA = 'ed2ef958be91543f9c3d2bc810ae484d27f7251f79290990afa812d2250974ae'
TX_LIMIT = 400_000
BLOCK_LIMIT = 4_000_000


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compact_size_width(n):
    if n < 253:
        return 1
    if n <= 65535:
        return 3
    if n <= 4294967295:
        return 5
    return 9


def signed_fields(name):
    message = b'Sitoshi release audit / OV-Is relay scope / v1'
    with oqs.Signature(name) as signer:
        key = signer.generate_keypair()
        signature = signer.sign(message)
    with oqs.Signature(name) as verifier:
        require(verifier.verify(message, signature, key), f'{name} signature failed')
        require(not verifier.verify(message + b'!', signature, key), f'{name} changed message accepted')
    key_n, sig_n = len(key), len(signature)
    return {'key_B': key_n, 'sig_B': sig_n,
            'two_witness_fields_B': key_n + compact_size_width(key_n) + sig_n + compact_size_width(sig_n)}


def replay_f5():
    import sys
    require(sha(F5) == F5_SHA, 'F5 source differs from the T2347 receipt')
    proc = subprocess.run([sys.executable, str(F5)], cwd=ROOT, text=True, capture_output=True, timeout=90)
    lines = [line for line in proc.stdout.splitlines() if line.startswith('PASS:')]
    require(proc.returncode == 0 and any('F5_TABLE_FROZEN' in line and '21/21' in line for line in lines),
            f'F5 replay failed: {proc.stdout[-1000:]} {proc.stderr[-1000:]}')
    tables = runpy.run_path(str(F5), run_name='release_read_f5')
    require(tables['FROZEN_REF']['OV-Is'] == 1148, 'unexpected archived OV-Is reference price')
    return tables['FROZEN_FIRST']['OV-Is'], tables['FROZEN_REF']['OV-Is'], lines[-1]


def prove(fields, first_price, reference_price):
    proofs = {}

    def check(name, expected, *constraints):
        solver = z3.Solver()
        solver.set(timeout=5000)
        solver.add(*constraints)
        result = solver.check()
        require(result == expected, f'{name}: expected {expected}, got {result}')
        proofs[name] = str(result)
        return solver.model() if result == z3.sat else None

    disclosures, refs, wire = z3.Ints('disclosures refs tx_weight')
    base = [disclosures >= 0, refs >= 0, wire >= 0,
            z3.Implies(refs > 0, disclosures >= 1)]
    # Each witness byte contributes one WU. Counting only public-key bytes is
    # a lower bound even before adding signatures, framing or stripped bytes.
    ov_key = fields['OV-Is']['key_B']
    check('size_eligible_tx_with_one_or_more_ovis_refs', z3.unsat,
          *base, refs > 0, wire >= disclosures * ov_key, wire <= TX_LIMIT)
    # Any block whose price changes must contain a transaction bearing the
    # changed row. Pick that transaction symbolically, regardless of its index.
    old, new, delta, other = z3.Ints('old_charge new_charge increase unaffected_charge')
    charges = [delta >= 1, other >= 0,
               old == other + disclosures * first_price + refs * reference_price,
               new == old + refs * delta]
    check('positive_row_increase_changes_size_eligible_tx_charge', z3.unsat,
          *base, *charges, wire >= disclosures * ov_key, wire <= TX_LIMIT, old != new)
    # The necessary size test must discriminate by profile. Include the two
    # actual witness items plus a positive allowance for other wire weight.
    for profile in ('OV-Is-pkc', 'ML-DSA-44'):
        check(profile + '_single_disclosure_size_control', z3.sat,
              disclosures == 1, wire == fields[profile]['two_witness_fields_B'] + 1000, wire <= TX_LIMIT)
    # Dropping the standard transaction size policy admits a distinguishing
    # charge assignment. Unaffected charge is an integer residual. The model
    # intentionally makes no assertion that a miner can realize that residual.
    model = check('charge_only_block_boundary_without_tx_policy', z3.sat,
                  *base, *charges, disclosures == 1, refs == 1, delta == 1,
                  wire == fields['OV-Is']['two_witness_fields_B'] + 1000,
                  wire > TX_LIMIT, wire <= BLOCK_LIMIT, other >= 1000,
                  old == BLOCK_LIMIT, new > BLOCK_LIMIT)
    return proofs, {str(term): model.eval(term).as_long() for term in (old, new, other, wire)}


def archive(fields):
    heading = '= Turn 2346 correction: OV-Is pricing and transaction relay'
    body = f'''{heading}

Red-Team requested a higher charge for uncompressed OV-Is references. Its forward timing gate closed both runs and passed 15 of 15 internal checks. The verdict was `RTQ3D8_F5_RAISE_REQUIRED`. F5 priced the reference at 1,148 WU. The digest of the proposed replacement table in that receipt is `{NEXT_SHA}`. Adoption and forward testing of the replacement remain open.

A fresh liboqs disclosure used {fields['OV-Is']['key_B']:,} public-key bytes for OV-Is. Each witness byte contributes one weight unit. A transaction carrying this key therefore exceeds the 400,000 WU standard transaction size limit before counting its signature or other inputs. A reference must find the disclosure in its own transaction. Z3 excluded a reference in any transaction within that limit, for any number of references and any mix of other inputs. Consequently an increase confined to this one reference price leaves every block composed entirely of size-eligible transactions with the same charge.

The 4,000,000 WU consensus block budget still needs a price that covers directly mined work. An integer charge control crossed that boundary when one reference rose by one WU. This control establishes sensitivity of the accounting formula. Full block construction and CPU timing require separate measurements. The compressed OV-Is-pkc and ML-DSA-44 disclosure controls occupied {fields['OV-Is-pkc']['two_witness_fields_B']:,} and {fields['ML-DSA-44']['two_witness_fields_B']:,} bytes respectively for the two prefixed witness items. Passing this size test alone establishes no default-relay verdict for a future leaf.
'''
    original = DRAFT.read_bytes()
    text = original.decode('utf-8').replace('\r\n', '\n')
    if heading in text:
        require(text.count(heading) == 1 and body in text, 'archival section differs from replay')
        return 'already present'
    addition = '\n\n' + body
    if b'\r\n' in original:
        addition = addition.replace('\n', '\r\n')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release_ovis_scope_', suffix='.typ', delete=False) as file:
        candidate = Path(file.name)
    try:
        candidate.write_bytes(original + addition.encode('utf-8'))
        candidate.chmod(DRAFT.stat().st_mode)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp) / 'proof.pdf')],
                           cwd=ROOT, check=True, timeout=120)
        require(DRAFT.read_bytes() == original, 'draft changed during compilation; retry against current source')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
    require(sha(public) == PUBLIC_SHA, 'public v1.3 PDF checksum mismatch')
    manifest = public.with_name('SHA256SUMS.txt').read_text(encoding='utf-8-sig')
    require(any(public.name in line and PUBLIC_SHA in re.findall(r'[0-9a-fA-F]{64}', line.lower())
                for line in manifest.splitlines()), 'v1.3 checksum entry missing')
    first, ref, replay = replay_f5()
    fields = {name: signed_fields(name) for name in ('OV-Is', 'OV-Is-pkc', 'ML-DSA-44')}
    require(fields['OV-Is-pkc']['two_witness_fields_B'] == 66678, 'T2329 compressed disclosure width differs')
    require(fields['ML-DSA-44']['two_witness_fields_B'] == 3738, 'T2339 ML-DSA-44 width differs')
    proofs, boundary = prove(fields, first, ref)
    report = {'status': 'PASS', 'F5_replay': replay, 'signed_fields': fields, 'z3': z3.get_version_string(),
              'proofs': proofs, 'charge_only_control': boundary, 'public_v13_sha256': PUBLIC_SHA,
              'timing_provenance': 'T2346 archived RunPod receipt', 'T2346_token': 'RTQ3D8_F5_RAISE_REQUIRED',
              'scope': 'Single-row sensitivity. Same-transaction disclosure and the transaction wire-size limit are required.'}
    report['draft'] = archive(fields)
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
