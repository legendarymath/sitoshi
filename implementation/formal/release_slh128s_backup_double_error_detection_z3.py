"""Verify an off-chain wallet backup profile for SLH-DSA-SHA2-128s.

The caller selects this profile explicitly and holds the authenticated enrolled
public key separately. Byte positions are known, and substitutions preserve
record length. Run without arguments for a read-only replay. --update-draft
adds the verified results to the archival Typst draft. Neither mode publishes.
"""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import subprocess
import sys
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
R72 = ROOT / 'specs/drafts/sit_bip_0002_r7_2_self_delimiting_ef_record.py'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
SUITE = 'SLH_DSA_PURE_SHA2_128S'
DATA = 16
WIDTH = 19


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def gf_mul(a, b):
    product = 0
    for _ in range(8):
        if b & 1:
            product ^= a
        b >>= 1
        a <<= 1
        if a & 256:
            a ^= 0x11b
    return product


MUL = tuple(bytes(gf_mul(x, y) for y in range(256)) for x in range(256))


def divide(a, b):
    return MUL[a][MUL[b].index(1)]


def parity_weights(x):
    # Interpolate the degree-0, degree-1 and degree-2 moments at x using
    # the three distinct parity coordinates. Addition in this field is XOR.
    weights = []
    for point in (17, 18, 19):
        others = [j for j in (17, 18, 19) if j != point]
        y, z = others
        weights.append(divide(MUL[x ^ y][x ^ z], MUL[point ^ y][point ^ z]))
    return weights


WEIGHTS = tuple(parity_weights(x) for x in range(1, DATA + 1))


def encode(seed):
    if len(seed) != DATA:
        raise ValueError('expected 16 seed bytes')
    parity = bytearray(3)
    for value, weights in zip(seed, WEIGHTS):
        for i, weight in enumerate(weights):
            parity[i] ^= MUL[weight][value]
    return bytes(seed) + bytes(parity)


def syndrome(record):
    # Byte at offset i has coordinate x=i+1. Pack the three independent
    # field sums in order, with the degree-zero moment in the low byte.
    s0 = s1 = s2 = 0
    for x, value in enumerate(record, 1):
        s0 ^= value
        s1 ^= MUL[x][value]
        s2 ^= MUL[MUL[x][x]][value]
    return s0 | (s1 << 8) | (s2 << 16)


def error_columns():
    columns = []
    singles = {}
    for pos in range(WIDTH):
        column = []
        for delta in range(1, 256):
            raw = bytearray(WIDTH)
            raw[pos] = delta
            key = syndrome(raw)
            require(key != 0 and key not in singles, 'ambiguous single-byte syndrome')
            singles[key] = (pos, delta)
            column.append(key)
        columns.append(column)
    return columns, singles


def decode(record, singles):
    if len(record) != WIDTH:
        raise ValueError('wrong record length')
    key = syndrome(record)
    if key == 0:
        return bytes(record[:DATA])
    correction = singles.get(key)
    if correction is None:
        raise ValueError('uncorrectable backup')
    pos, delta = correction
    corrected = bytearray(record)
    corrected[pos] ^= delta
    if encode(corrected[:DATA]) != corrected:
        raise ValueError('inconsistent parity after correction')
    return bytes(corrected[:DATA])


def exhaustive_gate(columns, singles):
    # Encoding and syndrome evaluation are GF(2)-linear by construction.
    # Check the complete payload basis. A double substitution then has the
    # XOR of two column syndromes for every payload, including parity errors.
    for bit in range(8 * DATA):
        seed = (1 << bit).to_bytes(DATA, 'little')
        require(syndrome(encode(seed)) == 0, 'nonzero basis syndrome')
    accepted = set(singles) | {0}
    count = 0
    for left, right in itertools.combinations(columns, 2):
        for a in left:
            require(accepted.isdisjoint(a ^ b for b in right), 'two-byte error accepted')
            count += len(right)
    require(len(singles) == 4845 and count == 11119275, 'incomplete enumeration')
    return count


def formal_gate():
    # Distance three lets a word two edits from A be one edit from B. A
    # decoder then owes contradictory answers. Distance four is necessary.
    # Puncturing three fixed coordinates must therefore be injective. The
    # record alone must distinguish all 2**128 possible payloads afterward.
    width = z3.Int('record_bytes')
    solver = z3.Solver()
    solver.add(width >= 3, 8 * (width - 3) >= 128)
    require(solver.check(width <= 18) == z3.unsat, 'puncturing lower bound failed')
    require(solver.check(width == 19) == z3.sat, 'width boundary inconsistent')

    # Independently check the original proposal's frozen-price accounting.
    # T2141 fixes the charges for the particular disclosure/reference pair.
    # T2475 measured physical block-record savings at 2, 8 and 16 inputs.
    n = z3.Int('inputs_with_one_shared_key')
    charged_saving = 3973 * n - (3973 + 3907 * (n - 1))
    measured = [(2, 1315), (8, 9205), (16, 19725)]
    require(all(1315 * (k - 1) == saved for k, saved in measured), 'disk anchors differ')
    solver = z3.Solver()
    solver.add(n >= 1, z3.Or(charged_saving != 66 * (n - 1),
                              1315 * (n - 1) - charged_saving != 1249 * (n - 1)))
    require(solver.check() == z3.unsat, 'reference charge identity failed')


def stock_gate(singles):
    receipts = []
    for fixture in range(2):
        with oqs.Signature(SUITE) as original:
            pk = original.generate_keypair()
            sk = original.export_secret_key()
        require(len(pk) == 32 and len(sk) == 64 and sk[32:] == pk, 'unexpected stock key layout')
        record = encode(sk[:DATA])
        require(decode(record, singles) == sk[:DATA], 'intact record failed')
        repaired = 0
        for pos in range(WIDTH):
            for delta in range(1, 256):
                damaged = bytearray(record)
                damaged[pos] ^= delta
                require(decode(damaged, singles) == sk[:DATA], 'single-byte repair failed')
                repaired += 1
        double_rejections = 0
        for a, b in itertools.combinations(range(WIDTH), 2):
            damaged = bytearray(record)
            damaged[a] ^= 0x80
            damaged[b] ^= 0x01
            try:
                decode(damaged, singles)
            except ValueError:
                double_rejections += 1
            else:
                raise RuntimeError('decoder returned a seed for a two-byte error')
        # Exercise the actual handoff for a damaged secret byte on one key
        # and a damaged parity byte on the other. No original SK.prf is used.
        damaged = bytearray(record)
        damaged[(0, WIDTH - 1)[fixture]] ^= 0xa5
        recovered = decode(damaged, singles)
        message = b'Sitoshi backup receipt/' + secrets.token_bytes(32)
        with oqs.Signature(SUITE, secret_key=recovered + secrets.token_bytes(16) + pk) as wallet:
            sig = wallet.sign(message)
        with oqs.Signature(SUITE) as verifier:
            require(verifier.verify(message, sig, pk), 'enrolled key rejected restored payment')
            require(not verifier.verify(message + b'!', sig, pk), 'changed payment accepted')
        receipts.append({'single_repairs': repaired, 'double_supports_rejected': double_rejections,
                         'signature_bytes': len(sig), 'enrolled_key_verified': True,
                         'changed_payment_rejected': True})
    return receipts


def original_replay():
    proc = subprocess.run([sys.executable, str(R72)], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=150)
    lines = [line.strip() for line in proc.stdout.splitlines() if line.startswith('PASS:')]
    expected = ('R72_SELF_DELIMITING_EF_RECORD', 'worst=2393 B', 'saved=288 B/96 records', '20/20 checks')
    require(proc.returncode == 0 and any(all(s in line for s in expected) for line in lines),
            'R7.2 replay failed: ' + proc.stdout[-1800:])
    return next(line for line in lines if all(s in line for s in expected))


def verify_archive():
    manifest = {}
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        digest, path = line.split(maxsplit=1)
        name = Path(path.lstrip('*')).name
        require(re.fullmatch(r'[0-9a-fA-F]{64}', digest) and name not in manifest, 'invalid manifest')
        manifest[name] = digest.lower()
    actual = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in RELEASES.glob('*.pdf')}
    require(actual == manifest and actual.get('Sitoshi-PQ-BTC-v1.3.pdf') == V13, 'public archive mismatch')
    return len(actual)


def update_draft():
    heading = '= Wallet backup repair and two-byte error detection'
    block = '\n'.join([heading, '',
        'A wallet holding the authenticated, enrolled 32-byte SLH-DSA-SHA2-128s public key can store its 16-byte secret seed with three parity bytes. In this off-chain format the first 16 bytes contain the seed. The final three make the field moments of degree zero, one and two vanish. Byte coordinates run from 1 through 19 in order, with field modulus `0x11b`. The wallet must identify the backup format separately.', '',
        'The decoder repaired all 4,845 single-byte substitutions on each of two enrolled keys. Across all 11,119,275 distinct two-byte error patterns, every syndrome triggered rejection before signing. Each recovered wallet signed a fresh message using a fresh secret randomization key. Stock verification accepted both signatures under the enrolled keys and rejected both changed messages.', '',
        'A record-only decoder with these guarantees needs distance four. Removing any three byte positions must leave distinct records for all possible 16-byte seeds. This requires at least 19 bytes. The result covers length-preserving substitutions. Authentication of the descriptor and protection against deliberate replacement of a complete record remain separate wallet requirements.', '',
        'For SIT-BIP-0002, the R7.2 replay reproduced the 2,393-byte maximum and saved 288 bytes of framing across 96 records. Turn 2475 measured block-record savings of 1,315, 9,205 and 19,725 bytes for two, eight and sixteen inputs sharing a key. The corresponding undo records had equal lengths within each pair. Under the frozen v1.2 charges of 3,973 WU for disclosure and 3,907 WU for a reference, each additional reference saves 66 charged WU. The R6.5 cross-CPU veto remains open.'])
    before = DRAFT.read_bytes()
    previous = before.decode('utf-8')
    if heading in previous:
        require(block in previous, 'existing draft section differs')
        return 'already recorded'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as temp:
        # Keep the input in the draft directory to preserve relative imports.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            staged = Path(handle.name)
        try:
            staged.write_bytes(before.rstrip(b'\r\n') + b'\n\n' + block.encode() + b'\n')
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(temp) / 'draft.pdf')],
                           cwd=ROOT, check=True, timeout=150)
            shutil.copymode(DRAFT, staged)
            require(DRAFT.read_bytes() == before, 'draft changed during verification')
            os.replace(staged, DRAFT)
        finally:
            staged.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    formal_gate()
    columns, singles = error_columns()
    doubles = exhaustive_gate(columns, singles)
    stock = stock_gate(singles)
    replay = original_replay()
    archives = verify_archive()
    draft = update_draft() if args.update_draft else 'read-only replay'
    print(json.dumps({'status': 'PASS', 'profile_bytes': WIDTH, 'secret_payload_bytes': DATA,
                      'double_substitutions_rejected_by_syndrome': doubles, 'enrollments': stock,
                      'record_only_minimum_bytes': 19, 'original_replay': replay,
                      'public_pdfs_verified': archives, 'v13_sha256': V13, 'draft': draft,
                      'scope': 'Off-chain backup with a separately authenticated enrolled public key. Three or more substitutions can miscorrect. Physical leakage and repeated SK.prf replacement remain open.'}))


if __name__ == '__main__':
    main()
