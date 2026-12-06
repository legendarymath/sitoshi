"""Check whether the QRUOV relay-size and SIT-BIP-0002 price receipts share a profile."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
E1 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_e1_smt_loaded_enablement_gate.py'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
RELAY_BYTES = (23641, 157)
RELAY_NAMES = {'QRUOV-1q31L3-aes', 'QRUOV-1q31L3-shake'}
PRICED_NAME = 'QRUOV-1q127L3-aes'
BEGIN = '// BEGIN release-qruov-relay-price-identity'
END = '// END release-qruov-relay-price-identity'


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def collect_profiles():
    rows = {}
    for name in sorted(oqs.get_enabled_sig_mechanisms()):
        if name.startswith('QRUOV-'):
            with oqs.Signature(name) as suite:
                rows[name] = (int(suite.details['length_public_key']),
                              int(suite.details['length_signature']))
    matches = {name for name, sizes in rows.items() if sizes == RELAY_BYTES}
    require(matches == RELAY_NAMES, f'Installed relay-size matches changed: {sorted(matches)}')
    require(PRICED_NAME in rows, 'Priced QRUOV implementation missing')
    return rows


def price_source(rows):
    source = E1.read_bytes()
    tree = ast.parse(source, filename=str(E1))
    literal_keys = {key.value for node in ast.walk(tree) if isinstance(node, ast.Dict)
                    for key in node.keys if isinstance(key, ast.Constant) and isinstance(key.value, str)}
    named = literal_keys.intersection(rows)
    require(named == {PRICED_NAME}, f'E1 QRUOV dictionary keys need review: {sorted(named)}')
    return named, hashlib.sha256(source).hexdigest()


def verify_payments(rows, names):
    tested = {}
    for name in sorted(names):
        digest = hashlib.sha256(b'Sitoshi release profile fixture v1/' + name.encode('ascii')).digest()
        changed = bytes([digest[0] ^ 1]) + digest[1:]
        with oqs.Signature(name) as signer, oqs.Signature(name) as verifier:
            public_key = signer.generate_keypair()
            signature = signer.sign(digest)
            sizes = (len(public_key), len(signature))
            require(sizes == rows[name], f'Encoded sizes differ from the profile for {name}')
            require(verifier.verify(digest, signature, public_key), f'Signature rejected for {name}')
            require(not verifier.verify(changed, signature, public_key), f'Changed digest accepted for {name}')
            tested[name] = {'public_key_B': sizes[0], 'signature_B': sizes[1]}
    return tested


def verify_identity(rows, priced):
    names = sorted(rows)
    left, right = z3.Ints('relay_profile price_profile')

    def in_set(variable, selected):
        return z3.Or(*[variable == i for i, name in enumerate(names) if name in selected])

    def with_sizes(variable, sizes):
        return in_set(variable, {name for name, value in rows.items() if value == sizes})

    results = {}

    def check(label, expected, *conditions):
        solver = z3.Solver()
        solver.add(*conditions)
        result = solver.check()
        require(result == expected, f'{label}: expected {expected}, got {result}')
        results[label] = str(result)

    relay = with_sizes(left, RELAY_BYTES)
    price = in_set(right, priced)
    check('two_distinct_profiles_with_relay_sizes', z3.sat,
          relay, with_sizes(right, RELAY_BYTES), left != right)
    check('one_profile_with_relay_sizes_and_E1_price', z3.unsat, relay, price, left == right)
    check('priced_profiles_own_sizes_and_E1_price', z3.sat,
          with_sizes(left, rows[PRICED_NAME]), price, left == right)
    for name in sorted(RELAY_NAMES):
        check('relay_sizes_and_exact_id_' + name, z3.sat, relay, in_set(left, {name}))
    return results


def archive(tested):
    pk, sig = tested[PRICED_NAME]['public_key_B'], tested[PRICED_NAME]['signature_B']
    section = '\n'.join((BEGIN, '== QRUOV benchmark identity and the SIT-BIP-0002 price table', '',
        'The 50,000-byte relay study used a QRUOV size target of 23,641 public-key bytes and 157 signature bytes. Both `QRUOV-1q31L3-aes` and `QRUOV-1q31L3-shake` matched those lengths in liboqs. Turn 2294 stopped at profile selection before recording compact-block traffic.', '',
        f'The QRUOV row in the E1 pricing source names `QRUOV-1q127L3-aes`. Its generated public key occupied {pk:,} bytes and its signature occupied {sig:,} bytes in the release check. Each of the three named implementations verified its own signed digest and rejected a changed digest. Across the installed QRUOV profiles, Z3 found zero implementations satisfying both the relay sizes and the E1 row identity. A combined relay and CPU result needs measurements for the same named implementation.', '',
        'Turn 2296 supersedes the price-table attribution in Turn 2291. Turn 2291 used the Q4 fallback. Turn 2296 loaded Q5 and E1 successfully and recorded E1 cap crossings for dense blocks with `OV-Ip`, `OV-Ip-pkc` and `OV-Ip-pkc-skc`. The frozen ML-DSA-44 and SLH-DSA controls held in that run. The experimental rows remain disabled and the Red-Team veto remains open.', END))
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    newline = '\r\n' if '\r\n' in text else '\n'
    section = section.replace('\n', newline)
    if BEGIN in text or END in text:
        require(text.count(BEGIN) == text.count(END) == 1, 'Ambiguous draft markers')
        start, finish = text.index(BEGIN), text.index(END)
        require(start < finish, 'Reversed draft markers')
        candidate = text[:start] + section + text[finish + len(END):]
    else:
        candidate = text + newline * 2 + section + newline
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as temp:
        stage = Path(temp.name)
    try:
        stage.write_bytes(candidate.encode('utf-8'))
        stage.chmod(DRAFT.stat().st_mode & 0o777)
        with tempfile.TemporaryDirectory() as out:
            pdf = Path(out) / 'draft-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(pdf)], cwd=ROOT, check=True)
            require(pdf.stat().st_size > 0, 'Empty Typst output')
        require(DRAFT.read_bytes() == original, 'Draft changed during verification. Retry against the current copy.')
        if candidate == text:
            return 'already current'
        os.replace(stage, DRAFT)
        return 'updated'
    finally:
        stage.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    require(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == V13, 'Public v1.3 SHA-256 mismatch')
    rows = collect_profiles()
    priced, source_hash = price_source(rows)
    tested = verify_payments(rows, RELAY_NAMES | priced)
    proofs = verify_identity(rows, priced)
    draft_status = archive(tested) if args.update_draft else 'verification only'
    print(json.dumps({'status': 'PASS', 'liboqs': oqs.oqs_version(), 'z3': z3.get_version_string(),
                      'installed_qruov_profiles': len(rows), 'tested_profiles': tested,
                      'e1_source_sha256': source_hash, 'proofs': proofs, 'draft': draft_status,
                      'public_v1.3_sha256': V13}, sort_keys=True))


if __name__ == '__main__':
    main()
