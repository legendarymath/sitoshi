"""Check the Turn 572 signed-size evidence for the SIT-BIP-0102 wallet display."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import tempfile

from z3 import Ints, Or, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RECEIPT = ROOT / 'benchmarks/sweep_psbt_presign_size.json'
TURN_572_SHA = '0f970bd26bf3e74d3b2731f5250a28392f37061cd92833dbde7290b601f617bc'
LABEL = 'release-turn-572-presign-weight'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    raise ValueError('fixture count exceeds supported range')


def serialized_shape(n, explicit):
    # Size-only wire fixture. Dummy signatures are never submitted to a verifier.
    require(0 <= explicit <= n, 'invalid signature count')
    version = (2).to_bytes(4, 'little')
    inputs = []
    witness = []
    for i in range(n):
        inputs.append(bytes(32) + i.to_bytes(4, 'little') + b'\x00' + b'\xff' * 4)
        sig = bytes(64) + (b'\x01' if i < explicit else b'')
        witness.append(compact(1) + compact(len(sig)) + sig)
    script = b'\x51\x20' + bytes(32)
    output = (100000).to_bytes(8, 'little') + compact(len(script)) + script
    body = compact(n) + b''.join(inputs) + compact(1) + output
    locktime = bytes(4)
    stripped = version + body + locktime
    full = version + b'\x00\x01' + body + b''.join(witness) + locktime
    weight = 3 * len(stripped) + len(full)
    return weight, (weight + 3) // 4


def wire_checks():
    # Cover four-input rounding boundaries and the CompactSize input-count boundary.
    for n in (1, 4, 12, 13, 252, 253):
        base_weight, _ = serialized_shape(n, 0)
        for k in sorted({0, 1, n // 2, n}):
            weight, size = serialized_shape(n, k)
            require(weight == base_weight + k, f'witness delta for {n}/{k}')
            require(size == (base_weight + k + 3) // 4, 'vsize rounding')
    default_weight, default_size = serialized_shape(13, 0)
    all_weight, all_size = serialized_shape(13, 13)
    require((default_size, all_size) == (801, 805), 'Turn 572 signed sizes')
    require((5 * default_size, 5 * all_size) == (4005, 4025), 'Turn 572 fee thresholds')
    return {'default_weight': default_weight, 'all_weight': all_weight,
            'default_vsize': default_size, 'all_vsize': all_size}


def proof_checks():
    w, k, limit, v = Ints('default_weight explicit_count max_explicit default_vsize')
    # v is the actual baseline vsize or, for the upper-bound check, a certified upper bound.
    # No assumption identifies an arbitrary unsigned RPC estimate with that bound.
    domain = [w > 0, k >= 0, k <= limit]
    rounded = (w + k + 3) / 4
    results = {}

    def check(name, assumptions, claim, expected):
        solver = Solver()
        solver.set(timeout=10000)
        solver.add(*assumptions, claim)
        result = solver.check()
        require(result == expected, f'{name}: {result}, expected {expected}')
        results[name] = str(result)

    exact = domain + [v == (w + 3) / 4]
    check('measured sizes are jointly feasible', exact + [k == 13, v == 801], rounded == 805, sat)
    check('measured sizes determine baseline weight within the wire model',
          exact + [k == 13, v == 801, rounded == 805], w != 3204, unsat)
    check('fixed explicit count stays inside both rounding bounds', exact,
          Or(rounded < v + k / 4, rounded > v + (k + 3) / 4), unsat)
    check('maximum explicit count bounds signed vsize before signing',
          domain + [(w + 3) / 4 <= v], rounded > v + (limit + 3) / 4, unsat)
    check('upper endpoint attained for an aligned baseline', exact + [w == 4 * v, k == limit],
          rounded != v + (limit + 3) / 4, unsat)
    return results


def receipt_status():
    if not RECEIPT.is_file():
        return 'published Turn 572 stdout; original JSON absent from this checkout'
    digest = hashlib.sha256(RECEIPT.read_bytes()).hexdigest()
    if digest != TURN_572_SHA:
        return f'published Turn 572 stdout; local JSON has a different digest {digest}'
    return 'original JSON matches the SHA-256 reported by Turn 572'


def archive(shape):
    note = f'''== Signed size on the SIT-BIP-0102 fee screen <{LABEL}>

Bitcoin Core 28 estimated 801 vB for the unsigned 13-input Taproot transaction in Turn 572. At 5 sat/vB it admitted the signed DEFAULT transaction paying 4,005 sat. Signing the same inputs with ALL produced 805 vB and required 4,025 sat at that floor. These observations describe an empty regtest mempool under the quoted policy.

The independent wire fixture measures {shape['default_weight']} WU with DEFAULT and {shape['all_weight']} WU with ALL. Each explicit hash-type byte adds one witness weight unit. When the transaction layout and all other witness lengths are fixed, a signer with a verified upper bound of V vB for the all-DEFAULT transaction may use `V + ceil(K / 4)` vB if at most K signatures can gain that byte. The signer must establish the baseline from its signing template before using this bound. The calculation covers standard Taproot key-path signatures. The proposed PQ sweep needs its own witness-size accounting.

The v0.4 specification adopts R5.4. R5.5 remains a candidate pending a corrected display and independent replay. A fee that meets the size-based floor may still fail the peer's replacement check, as Turn 568 demonstrated.
'''
    old = DRAFT.read_bytes()
    newline = b'\r\n' if b'\r\n' in old else b'\n'
    addition = note.encode().replace(b'\n', newline)
    marker = f'<{LABEL}>'.encode()
    if marker in old:
        require(old.count(marker) == 1 and addition in old, 'existing archival section differs')
        updated = old
    else:
        updated = old + newline + newline + addition
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stage:
        candidate = Path(stage.name)
    try:
        candidate.write_bytes(updated)
        with tempfile.TemporaryDirectory() as work:
            pdf = Path(work) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'private compile produced no PDF')
            query = subprocess.check_output(['typst', 'query', '--root', str(ROOT), str(candidate),
                                             f'<{LABEL}>'], text=True)
            headings = json.loads(query)
            require(len(headings) == 1 and headings[0].get('func') == 'heading', 'archival heading missing')
        require(DRAFT.read_bytes() == old, 'draft changed during private build')
        if updated != old:
            candidate.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(candidate, DRAFT)
            return 'added and privately compiled'
        return 'already present and privately compiled'
    finally:
        candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    shape = wire_checks()
    proofs = proof_checks()
    result = {'shape_reconstruction': shape, 'z3': proofs, 'core_evidence': receipt_status(),
              'scope': 'fixed Taproot key-path witness layout; historical Core admission observations'}
    if args.archive:
        subprocess.run(['python3', 'implementation/formal/release_block_weight_archive_replay.py'],
                       cwd=ROOT, check=True)
        result['archive'] = archive(shape)
    print(json.dumps({'result': 'PASS', **result}, sort_keys=True))


if __name__ == '__main__':
    main()
