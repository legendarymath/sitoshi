"""Price exact signature reconstruction from addressed nodes and forward hashes.

The first successful --archive run retains public signatures for byte-exact replay.
Run without --archive to verify the retained fixture without editing the draft.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
FIXTURE = HERE / 'fixtures' / 'slh128s_bottom_forest_16.json'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
MARKER = '// release-slh128s-bottom-forest-v1'
N, K, A, HEIGHT, LAYERS, CHAINS = 16, 14, 12, 9, 7, 35


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def identifier(name):
    return re.sub('[^a-z0-9]', '', name.lower())


def profile(name):
    label = identifier(name)
    if label in {'slhdsasha2128s', 'slhdsapuresha2128s', 'slhdsasha2128spure'}:
        return 'FIPS 205 pure, empty context'
    if label == 'sphincssha2128ssimple':
        return 'SPHINCS+ SHA2-128s-simple, legacy message framing'
    raise ValueError('unsupported signature profile ' + name)


def payment(i):
    return b'Sitoshi public FORS opening fixture v1\x00' + i.to_bytes(4, 'big')


def create_fixture():
    available = []
    for name in oqs.get_enabled_sig_mechanisms():
        try:
            kind = profile(name)
        except ValueError:
            continue
        available.append((kind, name))
    require(available, 'no supported stock SHA2-128s profile')
    _, name = min(available)
    with oqs.Signature(name) as signer:
        public = signer.generate_keypair()
        signatures = [signer.sign(payment(i)).hex() for i in range(16)]
    return {'version': 1, 'mechanism': name, 'public_key': public.hex(), 'signatures': signatures}


def prove_cuts():
    # A leaf is the selected leaf or lies under exactly one authentication sibling.
    leaf, selected = z3.BitVecs('leaf selected', A)
    parts = [leaf == selected]
    for level in range(A):
        parts.append(z3.LShR(leaf, level) == (z3.LShR(selected, level) ^ 1))
    solver = z3.Solver()
    solver.add(z3.Sum([z3.If(p, 1, 0) for p in parts]) != 1)
    require(solver.check() == z3.unsat, 'authentication subtrees failed to partition the leaves')
    # Starting with only the public endpoint, a sequence of forward steps cannot
    # supply a signature state at a smaller chain index.
    digit, steps = z3.Ints('digit steps')
    solver = z3.Solver()
    solver.add(digit >= 0, digit < 15, steps >= 0, 15 + steps == digit)
    require(solver.check() == z3.unsat, 'unexpected forward path from endpoint')


def address(layer, tree, kind, keypair=0, word6=0, word7=0):
    return (bytes([layer]) + tree.to_bytes(8, 'big') + bytes([kind])
            + b''.join(x.to_bytes(4, 'big') for x in (keypair, word6, word7)))


def message_fields(randomizer, public, message, legacy):
    encoded = message if legacy else b'\x00\x00' + message
    seed = randomizer + public[:N] + sha(randomizer + public + encoded)
    digest = sha(seed + bytes(4))[:30]  # MGF1 needs just its first block.
    if legacy:
        packed = int.from_bytes(digest[:21], 'little')
        indices = [(packed >> (A * i)) & 4095 for i in range(K)]
    else:
        packed = int.from_bytes(digest[:21], 'big')
        indices = [(packed >> (A * (K - 1 - i))) & 4095 for i in range(K)]
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(digest[28:], 'big') & 511
    return indices, tree, leaf


def wots_digits(value):
    digits = [int(c, 16) for c in value.hex()]
    checksum = sum(15 - d for d in digits)
    return digits + [(checksum >> shift) & 15 for shift in (8, 4, 0)]


def reconstruct(public, signature, message, legacy):
    require(len(public) == 32 and len(signature) == 7856, 'wrong key or signature length')
    words = [signature[i:i + N] for i in range(0, len(signature), N)]
    iterator = iter(words)
    indices, tree, leaf = message_fields(next(iterator), public, message, legacy)
    bottom = (tree, leaf)
    prefix = public[:N] + bytes(64 - N)

    def thash(addr, value):
        return sha(prefix + addr + value)[:N]

    roots = []
    for forest_tree, local_index in enumerate(indices):
        index = (forest_tree << A) + local_index
        node = thash(address(0, tree, 3, leaf, 0, index), next(iterator))
        for height in range(1, A + 1):
            sibling = next(iterator)
            pair = sibling + node if index & 1 else node + sibling
            index >>= 1
            node = thash(address(0, tree, 3, leaf, height, index), pair)
        roots.append(node)
    value = thash(address(0, tree, 4, leaf), b''.join(roots))
    bottom_paid = 0
    for layer in range(LAYERS):
        digits = wots_digits(value)
        if layer == 0:
            bottom_paid = sum(d < 15 for d in digits)
        endpoints = []
        for chain, digit in enumerate(digits):
            state = next(iterator)
            for step in range(digit, 15):
                state = thash(address(layer, tree, 0, leaf, chain, step), state)
            endpoints.append(state)
        value = thash(address(layer, tree, 1, leaf), b''.join(endpoints))
        index = leaf
        for height in range(1, HEIGHT + 1):
            sibling = next(iterator)
            pair = sibling + value if index & 1 else value + sibling
            index >>= 1
            value = thash(address(layer, tree, 2, 0, height, index), pair)
        leaf, tree = tree & 511, tree >> HEIGHT
    require(next(iterator, None) is None and value == public[N:], 'independent public-root mismatch')
    return bottom, bottom_paid


def evaluate(fixture):
    require(fixture['version'] == 1 and len(fixture['signatures']) == 16, 'wrong fixture shape')
    name = fixture['mechanism']
    kind = profile(name)
    public = bytes.fromhex(fixture['public_key'])
    positions, paid = set(), []
    with oqs.Signature(name) as stock:
        for i, encoded in enumerate(fixture['signatures']):
            sig = bytes.fromhex(encoded)
            msg = payment(i)
            require(stock.verify(msg, sig, public), 'stock verification failed')
            pos, count = reconstruct(public, sig, msg, kind.startswith('SPHINCS+'))
            require(pos not in positions, 'shared bottom address requires multiproof accounting')
            positions.add(pos)
            paid.append(count)
            changed = bytearray(sig)
            changed[N] ^= 1
            require(not stock.verify(msg, bytes(changed), public), 'changed FORS opening accepted')
    # Each addressed FORS tree needs the selected secret and one source in each
    # of its A disjoint sibling subtrees. Supplying the sibling roots attains that
    # price. Each earlier WOTS+ state costs one source; the endpoint costs zero.
    fors = len(positions) * K * (1 + A) * N
    chains = sum(paid) * N
    return {'mechanism': name, 'profile': kind, 'payments': len(paid),
            'distinct_bottom_addresses': len(positions), 'bottom_paid_chains_per_payment': paid,
            'fors_source_B': fors, 'bottom_wots_source_B': chains,
            'combined_source_B': fors + chains, 'exceeds_50000_B': fors + chains > 50000,
            'stock_accepts': len(paid), 'independent_root_matches': len(paid),
            'changed_openings_rejected': len(paid)}


def verify_public_releases():
    files = {p.name: p for p in RELEASES.glob('Sitoshi-PQ-BTC-v*.pdf')}
    recorded = {}
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        names = re.findall(r'Sitoshi-PQ-BTC-v[0-9.]+\.pdf', line)
        hashes = re.findall(r'\b[0-9a-fA-F]{64}\b', line)
        require(len(names) == len(hashes) == 1 and names[0] not in recorded, 'ambiguous release manifest')
        recorded[names[0]] = hashes[0].lower()
    require(files.keys() == recorded.keys(), 'incomplete release manifest')
    require(recorded.get('Sitoshi-PQ-BTC-v1.3.pdf') == V13, 'v1.3 digest changed')
    for name, path in files.items():
        require(sha(path.read_bytes()).hex() == recorded[name], 'release digest mismatch: ' + name)
    return len(files)


def archive(result, fixture_bytes):
    # Bind the first archived result to its public fixture. Replays check both.
    digest = sha(fixture_bytes).hex()
    previous = DRAFT.read_bytes()
    source = previous.decode('utf-8')
    section = (f'\n{MARKER}\n== What the bottom layer costs for 16 SHA2-128s payments\n\n'
               f'The retained public fixture uses {result["profile"]}. All 16 signatures verified with liboqs. '
               f'An independent reconstruction reached the published root for every payment. '
               f'The 16 bottom addresses are distinct. With an empty FORS dictionary, the selected secret and '
               f'the 12 disjoint authentication subtrees in each of 14 trees require {result["fors_source_B"]:,} bytes '
               f'of addressed sources. Earlier states on the bottom WOTS+ chains require another '
               f'{result["bottom_wots_source_B"]:,} bytes even when every endpoint is free. '
               f'Together they account for {result["combined_source_B"]:,} bytes. The model prices whole 16-byte '
               'addressed values, permits forward hashes and gives away all upper layers and placement metadata. '
               'A succinct proof that verifies a different relation needs its own size measurement.\n\n'
               f'Public fixture SHA-256 ` {digest} `.\n\n'
               'For SIT-BIP-0501, T2788 confirmed the restored 35-byte P2WSH payout script on stock Core. '
               'The 71-byte signature item produced a 439 WU spend. After signature-length adjustment it saved '
               '34 WU against the embedded-opening script. The wallet must keep the recovery public key private '
               'until spending to retain the benefit of the commitment. T2780 measured the repeatability of an '
               'honest control. R6.5 still awaits paired first-connection CPU receipts from the same parent.\n')
    if MARKER in source:
        require(section in source and FIXTURE.is_file(), 'archival section differs from verified fixture')
        return 'existing section and fixture verified'
    candidate = previous + section.encode('utf-8')
    with tempfile.TemporaryDirectory() as out, tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as temp:
        path = Path(temp.name)
        try:
            temp.write(candidate)
            temp.close()
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(Path(out) / 'draft.pdf')], cwd=ROOT, check=True)
            require(DRAFT.read_bytes() == previous, 'archival draft changed during compilation')
            if not FIXTURE.exists():
                FIXTURE.parent.mkdir(exist_ok=True)
                with FIXTURE.open('xb') as retained:
                    retained.write(fixture_bytes)
            require(FIXTURE.read_bytes() == fixture_bytes, 'retained fixture changed')
            path.chmod(DRAFT.stat().st_mode)
            path.replace(DRAFT)
        finally:
            path.unlink(missing_ok=True)
    return 'public fixture retained and archival draft compiled'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    prove_cuts()
    original = HERE / 'redteam_bip84_paired_column_carries.py'
    subprocess.run([sys.executable, str(original)], cwd=ROOT, check=True)
    count = verify_public_releases()
    if FIXTURE.exists():
        fixture_bytes = FIXTURE.read_bytes()
    else:
        require(args.archive, 'first run requires --archive to retain the public fixture')
        fixture_bytes = (json.dumps(create_fixture(), sort_keys=True, separators=(',', ':')) + '\n').encode()
    result = evaluate(json.loads(fixture_bytes))
    result.update(public_fixture_sha256=sha(fixture_bytes).hex(), public_release_hashes_checked=count,
                  original_formal_replay=original.name, z3_counterexample_queries_unsat=2)
    if args.archive:
        result['draft'] = archive(result, fixture_bytes)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
