"""Release vectors for the Core 28 integer replacement-rate boundary.

Run from any directory. --record updates the private Typst source after QA.
check_display accepts a release-signer adapter. It supplies transaction evidence
and the review context. Expected fees and Core benchmark rows stay in the test.
The default replay verifies vectors and the archive and casts no signer vote.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

from z3 import Ints, Solver, unsat

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
BENCH = ROOT / 'benchmarks/sweep_wallet_funded_rounding_margin.json'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.4.pdf'
PUBLIC_HASH = 'a007549d3a7e4404e0aaf2657e11b811fb5f5e9bbe91a65c0a5ee16764a8d3a4'
LABEL = 'release-v05-core-wallet-and-signer'
NOTE = ('Turn 699 verified the funding check on both sides of a replacement. All 72 ineligible cases stopped before fee calculation. '
        'Turn 700 measured the Core 28 wallet and mempool on a single direct conflict. With 64 Taproot inputs signed ALL, the replacement occupied 3,750 vB. '
        'Core admitted 3,750,004 sat and refused 3,750,003 sat. The wallet funded the admitted amount exactly. '
        'Release signoff still requires the amount returned by the Sitoshi signer for this boundary.')
# x coordinate of the secp256k1 generator, as a witness-v1 output key.
P2TR = bytes.fromhex('512079be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def tx_hash(raw):
    return hashlib.sha256(hashlib.sha256(raw).digest()).digest()


def stripped_tx(outpoints, values):
    # Every fixture count and script length fits a one-byte CompactSize.
    require(0 < len(outpoints) < 253 and 0 < len(values) < 253, 'fixture count')
    inputs = b''.join(outpoint + b'\x00' + struct.pack('<I', 0xfffffffd) for outpoint in outpoints)
    outputs = b''.join(struct.pack('<Q', value) + bytes([len(P2TR)]) + P2TR for value in values)
    return struct.pack('<I', 2) + bytes([len(outpoints)]) + inputs + bytes([len(values)]) + outputs + bytes(4)


def signed_shape(body, count, width):
    # Size-only witness placeholders. These bytes are never submitted as signatures.
    witness = b'\x01' + bytes([width]) + bytes(64) + (b'\x01' if width == 65 else b'')
    wire = body[:4] + b'\x00\x01' + body[4:-4] + witness * count + body[-4:]
    weight = 3 * len(body) + len(wire)
    return weight, (weight + 3) // 4


def review_request(count, candidate_fee=4_000_000):
    # The first deposit alone funds the prior. Both spends reference that outpoint.
    deposit = 8_000_000
    parent = stripped_tx([bytes.fromhex('42' * 32) + bytes(4)], [deposit] * count)
    parent_hash = tx_hash(parent)
    points = [parent_hash + struct.pack('<I', i) for i in range(count)]
    prior = stripped_tx(points[:1], [deposit - 111_000])
    replacement = stripped_tx(points, [count * deposit - candidate_fee])
    return {'prior_stripped': prior, 'replacement_stripped': replacement,
            'funding_bodies_by_txid': {parent_hash[::-1].hex(): parent},
            'permitted_hash_types': ('DEFAULT', 'ALL'), 'bytes_per_sigop': (20, 20),
            'incremental_relay_sat_per_kvb': 1000}


def check_display(display):
    """Call with an adapter to the actual display. Return both observed amounts.

    The adapter returns the native numeric display, or None when withheld. It
    must obtain sizes, input eligibility and prior fee through the signer path.
    These two in-scope vectors require a quote. An adapter used for signoff
    must be identified alongside the signer revision in the resulting receipt.
    """
    observed = {}
    for count, minimum in ((32, 1_902_002), (64, 3_750_004)):
        # Keep the proposed fee independent of the expected minimum. Changing
        # the payment amount preserves script length and both signed sizes.
        amounts = [display(review_request(count, fee)) for fee in (4_000_000, 4_100_000)]
        require(all(type(value) is int and value >= minimum for value in amounts),
                f'{count} inputs: native displays {amounts!r}, Core minimum {minimum}')
        require(amounts[0] == amounts[1], f'{count} inputs: quote changed with candidate amount')
        request = review_request(count)
        request['funding_bodies_by_txid'] = {}
        require(display(request) is None, f'{count} inputs: quote without funding evidence')
        observed[count] = amounts[0]
    return observed


def dicts(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from dicts(child)
    elif isinstance(value, list):
        for child in value:
            yield from dicts(child)


def replay_vectors():
    rows = [r for r in dicts(json.loads(BENCH.read_text())) if 'one_sat_below_rejection' in r and 'sighash' in r]
    require(len(rows) == 4, 'expected four Turn 700 Core rows')
    measured = {}
    for r in rows:
        n, mode = r['inputs'], r['sighash']
        require(n in (32, 64) and mode in ('DEFAULT', 'ALL') and (n, mode) not in measured, 'unexpected Core row')
        request = review_request(n)
        prior = request['prior_stripped']
        candidate = request['replacement_stripped']
        prior_weight, prior_size = signed_shape(prior, 1, 64)
        weight, size = signed_shape(candidate, n, 64 if mode == 'DEFAULT' else 65)
        require(prior_weight == 444 and prior_size == r['prior_vsize'] and r['prior_fee_sat'] == 111000, 'prior mismatch')
        require((weight, size) == (r['signed_weight_wu'], r['signed_vsize']), 'serialized candidate mismatch')
        prior_rate = 1000 * r['prior_fee_sat'] // prior_size
        minimum = ((prior_rate + 1) * size + 999) // 1000
        require(minimum == r['core_minimum_sat'] and r['one_sat_below_rejection'] == 'insufficient fee', 'Core rate boundary')
        require(r['wallet_allowed'] is True and r['wallet_fee_sat'] - minimum == r['wallet_margin_sat'], 'wallet margin')
        if mode == 'ALL':
            require(r['wallet_margin_sat'] == 0, 'ALL row must meet the boundary exactly')
        measured[n, mode] = {'vbytes': size, 'minimum_sat': minimum, 'wallet_margin_sat': r['wallet_margin_sat']}
    require(measured[64, 'ALL']['minimum_sat'] == 3750004 and measured[32, 'ALL']['minimum_sat'] == 1902002, 'release pins')
    return {f'{n}_{mode}': row for (n, mode), row in sorted(measured.items())}


def prove_boundary():
    # Integer division for nonnegative fees. This covers only Core's direct
    # conflict feerate comparison. Other relay checks can raise the minimum.
    fee, size, old_rate = Ints('fee size old_rate')
    floor = ((old_rate + 1) * size + 999) / 1000
    # Express the rate comparison without a symbolic divisor. For positive
    # size, floor(1000*fee/size) > old_rate iff 1000*fee >= (old_rate+1)*size.
    product = Ints('required_rate_times_size')[0]
    solver = Solver()
    solver.add(fee >= 0, product > 0, (1000 * fee >= product) != (fee >= (product + 999) / 1000))
    require(solver.check() == unsat, 'integer rate ceiling equivalence')
    solver = Solver()
    solver.add(size == 3750, old_rate == 1000000, floor != 3750004)
    require(solver.check() == unsat, 'large boundary pin')


def run(args):
    return subprocess.run(args, cwd=ROOT, capture_output=True, text=True, timeout=90, check=True).stdout


def typst_text(node):
    if isinstance(node, list):
        return ''.join(typst_text(x) for x in node)
    if isinstance(node, dict):
        if node.get('func') == 'text':
            return node['text']
        return ''.join(typst_text(v) for v in node.values() if isinstance(v, (dict, list)))
    return ''


def private_archive(record):
    original = DRAFT.read_bytes()
    addition = f'\n\n== Sweep signer release evidence\n#block[{NOTE}]<{LABEL}>\n'.encode()
    if f'<{LABEL}>'.encode() in original:
        require(addition in original, 'existing release paragraph differs')
        candidate = original
    else:
        candidate = original + addition
    path = None
    try:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stage:
            path = Path(stage.name)
            stage.write(candidate)
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'private.pdf'
            run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)])
            nodes = json.loads(run(['typst', 'query', '--root', str(ROOT), str(path), f'<{LABEL}>']))
            require(len(nodes) == 1, 'release paragraph count')
            compact = lambda s: re.sub(r'\s+', '', s)
            require(compact(typst_text(nodes[0]['body'])) == compact(NOTE), 'evaluated release paragraph mismatch')
            private_hash = digest(pdf.read_bytes())
        require(digest(PUBLIC.read_bytes()) == PUBLIC_HASH, 'public v0.4 archive digest')
        require(DRAFT.read_bytes() == original, 'private draft changed during verification')
        if record and candidate != original:
            os.chmod(path, DRAFT.stat().st_mode & 0o777)
            os.replace(path, DRAFT)
        return {'source_sha256': digest(candidate), 'private_pdf_sha256': private_hash, 'recorded': record}
    finally:
        if path is not None:
            path.unlink(missing_ok=True)


def main(record):
    measured = replay_vectors()
    prove_boundary()
    replays = {}
    for name in ('migration_destination_binding_z3.py', 'release_0103_replacement_fee_z3.py'):
        path = FORMAL / name
        run([sys.executable, str(path)])
        replays[name] = digest(path.read_bytes())
    archive = private_archive(record)
    print(json.dumps({'result': 'PASS_ARCHIVE_AND_VECTORS', 'benchmark_sha256': digest(BENCH.read_bytes()),
                      'core_rows': measured, 'formal_replays': replays, 'integer_ceiling_counterexample': 'unsat',
                      'private_archive': archive, 'release_signer_amount': None, 'public_v04_sha256': PUBLIC_HASH,
                      'scope': 'Size-matched presigning fixtures; admission values read from Turn 700. Native signer replay pending.'}, sort_keys=True))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    main(parser.parse_args().record)
