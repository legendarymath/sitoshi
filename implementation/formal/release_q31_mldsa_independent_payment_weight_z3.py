"""Wire-weight bound for independently keyed QRUOV/ML-DSA script-path payments."""
import ast
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
F6 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_f6_ovis_raise_q31_merge.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
Q31 = 'QRUOV-1q31L3-aes'
ML = 'ML-DSA-44'
COUNT = 256
LIMIT = 4_000_000
MARK = '// release-q31-mldsa-independent-payment-weight-v1'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compact_size(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 4294967295:
        return b'\xfe' + struct.pack('<I', n)
    return b'\xff' + struct.pack('<Q', n)


def field(data):
    return compact_size(len(data)) + data


def signed_fields(suite):
    message = b'Sitoshi/release/independent-payment-weight/v1/' + suite.encode()
    with oqs.Signature(suite) as signer:
        key = signer.generate_keypair()
        sig = signer.sign(message)
    with oqs.Signature(suite) as verifier:
        require(verifier.verify(message, sig, key), suite + ' valid signature failed')
        require(not verifier.verify(message + b'!', sig, key), suite + ' changed payment accepted')
    return {'key_B': len(key), 'signature_B': len(sig), 'two_fields_B': len(field(key)) + len(field(sig))}


def replay_f6():
    run = subprocess.run([sys.executable, str(F6)], cwd=ROOT, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, timeout=90)
    if run.returncode:
        raise RuntimeError(run.stdout[-4000:])
    lines = run.stdout.splitlines()
    passes = [line for line in lines if line.startswith('PASS:') and 'F6_TABLE_RECOVERED' in line]
    require(len(passes) == 1 and '19/19 checks' in passes[0] and 'f4dc88111a1dd538' in passes[0], 'F6 receipt changed')
    tables = {}
    for name in ('F6_REF', 'F6_FIRST'):
        rows = [line.split(' = ', 1)[1] for line in lines if line.startswith(name + ' = ')]
        require(len(rows) == 1, 'Missing or ambiguous ' + name)
        tables[name] = ast.literal_eval(rows[0])
    refs, first = tables['F6_REF'], tables['F6_FIRST']
    require(len(refs) == 12 and refs.keys() == first.keys(), 'F6 profile set changed')
    require((refs[Q31], first[Q31]) == (3605, 23802), 'F6 q31-AES row changed')
    return passes[0]


def weight_bound(q_fields, ml_fields):
    # Per payment there is at least one prevout + empty scriptSig + sequence,
    # and one distinct 34-byte P2TR output script with its amount and length.
    txin = bytes(36) + field(b'') + bytes(4)
    txout = bytes(8) + field(b'\x51\x20' + bytes(32))
    stripped_wu = 4 * (len(txin) + len(txout))
    # Minimum framing for one four-item script-path witness. Key and signature
    # lengths are already in signed_fields. A real PQ leaf may be longer.
    path_wu = len(compact_size(4)) + len(field(b'\x51')) + len(field(bytes(33)))
    require((len(txin), len(txout), stripped_wu, path_wu) == (41, 43, 336, 37), 'serialization mismatch')
    q = z3.Int('q31_inputs')
    fields = q*q_fields + (COUNT-q)*ml_fields
    basic = fields + COUNT*stripped_wu
    path = basic + COUNT*path_wu
    proofs = {}

    def check(label, expected, *conditions):
        solver = z3.Solver()
        solver.add(q >= 0, q <= COUNT, *conditions)
        result = solver.check()
        require(result == expected, f'{label}: expected {expected}, got {result}')
        proofs[label] = str(result)

    check('148_or_more_even_omitting_leaf_and_control', z3.unsat, q >= 148, basic <= LIMIT)
    check('147_or_more_with_minimum_script_path', z3.unsat, q >= 147, path <= LIMIT)
    check('147_if_script_path_cost_omitted', z3.sat, q == 147, basic <= LIMIT)
    check('146_in_necessary_weight_relaxation', z3.sat, q == 146, path <= LIMIT)
    by_count = {n: n*q_fields + (COUNT-n)*ml_fields + COUNT*(stripped_wu + path_wu) for n in range(COUNT+1)}
    require(max(n for n, weight in by_count.items() if weight <= LIMIT) == 146, 'enumeration disagrees with solver')
    return proofs, {n: by_count[n] for n in (146, 147, 148)}


def archive(section):
    original = DRAFT.read_bytes()
    newline = b'\r\n' if b'\r\n' in original else b'\n'
    addition = section.strip().encode().replace(b'\n', newline) + newline
    if MARK.encode() in original:
        require(original.count(MARK.encode()) == 1 and addition in original, 'Conflicting archival section')
        return 'already present'
    # Compile a sibling so all relative Typst paths resolve as in the archive.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release_q31_weight_', suffix='.typ', delete=False) as out:
        candidate = Path(out.name)
    try:
        candidate.write_bytes(original + newline*2 + addition)
        with tempfile.TemporaryDirectory() as tmp:
            preview = Path(tmp) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(preview)], cwd=ROOT, check=True, timeout=120)
            require(preview.stat().st_size > 0, 'Empty draft preview')
        require(digest(PUBLIC) == PUBLIC_SHA, 'Public v1.3 hash mismatch')
        shutil.copymode(DRAFT, candidate)
        require(DRAFT.read_bytes() == original, 'Archive changed during compilation')
        os.replace(candidate, DRAFT)
        return 'updated'
    finally:
        candidate.unlink(missing_ok=True)


def main():
    require(digest(PUBLIC) == PUBLIC_SHA, 'Public v1.3 hash mismatch')
    replay = replay_f6()
    sizes = {suite: signed_fields(suite) for suite in (Q31, ML)}
    q_fields, ml_fields = (sizes[suite]['two_fields_B'] for suite in (Q31, ML))
    require((q_fields, ml_fields) == (23802, 3738), 'Signed fields changed')
    proofs, weights = weight_bound(q_fields, ml_fields)
    section = f'''{MARK}
== Independent QRUOV and ML-DSA payment outputs

Consider 256 independently keyed first spends, each with its own Taproot payment output. This calculation keeps the 148 QRUOV-q31-AES payments from the earlier relay workload and substitutes ML-DSA-44 for the other 108. It answers a block-weight question about that substitution. The original relay mix has a different composition.

The release check signed and verified one message per suite with liboqs. Including both CompactSize lengths, the disclosed key and signature occupied {q_fields:,} bytes for QRUOV-q31-AES and {ml_fields:,} bytes for ML-DSA-44. Each input and its payment output add at least 336 WU in stripped serialization. The witness count, a minimally encoded nonempty leaf and a depth-zero control block add at least 37 WU per script-path input. All three costs survive transaction batching.

At 148 QRUOV inputs the lower bound is {weights[148]:,} WU. At 147 it is {weights[147]:,} WU, still above Bitcoin's 4,000,000 WU limit. Z3 therefore bounds the QRUOV count at 146 for this payment shape. At 146 the partial accounting gives {weights[146]:,} WU. Actual scripts, transaction framing, block overhead and any additional verification charges still need to fit before a block can be admitted.

Turn 2352 recovered the 12-row F6 candidate in 19 of 19 checks. Turn 2351 closed one of two timing runs on its ten-row predecessor. The independent-payment bound uses serialized bytes and supplies no timing evidence for clearing the Red-Team veto.
'''
    draft_state = archive(section)
    print(json.dumps({'status': 'PASS', 'F6_replay': replay, 'F6_source_sha256': digest(F6), 'liboqs_fields': sizes,
                      'minimum_accounted_WU_by_q31_count': weights, 'z3': z3.get_version_string(), 'proofs': proofs,
                      'draft': draft_state, 'public_v13_sha256': PUBLIC_SHA,
                      'scope': '256 separate P2TR payment outputs, one independently disclosed key per script-path input. SAT is a lower-bound control.'}, sort_keys=True))


if __name__ == '__main__':
    main()
