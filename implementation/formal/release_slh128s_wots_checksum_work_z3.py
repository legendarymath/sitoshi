"""Audit the SHA2-128s verification work for a pure, empty-context 32-byte payment.

Run from any directory. --record adds the verified result to the archival draft.
The operation count assumes a reusable SHA-256 state after the public seed block.
"""
import argparse
import hashlib
import io
import json
import os
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
PUBLIC_SHA = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
    'release_sr1h_scalar_range_prefix_deficits_z3.py': '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha_blocks(length):
    return (length + 9 + 63) // 64


def prove_work():
    # A 16-byte WOTS+ message has 32 base-16 digits. Its checksum has 3.
    digits = [z3.Int('message_digit_%d' % i) for i in range(32)]
    high, middle, low = z3.Ints('checksum_high checksum_middle checksum_low')
    checksum = 480 - z3.Sum(digits)
    solver = z3.Solver()
    solver.set(timeout=30000)
    for digit in digits + [high, middle, low]:
        solver.add(digit >= 0, digit <= 15)
    solver.add(checksum == 256 * high + 16 * middle + low)
    links = checksum + 45 - high - middle - low
    by_checksum = [x + 45 - sum(divmod_digit(x, shift) for shift in (8, 4, 0)) for x in range(481)]
    ceiling = max(by_checksum)
    solver.push()
    solver.add(links > ceiling)
    require(solver.check() == z3.unsat, 'WOTS+ upper bound failed')
    solver.pop()
    solver.add(links == ceiling)
    require(solver.check() == z3.sat, 'single-layer ceiling was not attained')
    # FORS has 14 leaf hashes, 14 paths of height 12 and one root compression.
    # Each XMSS layer also has one WOTS public-key compression and 9 path hashes.
    addressed = 14 * 13 + 1 + 7 * (ceiling + 1 + 9)
    suffix_blocks = (14 * (sha_blocks(22 + 16) + 12 * sha_blocks(22 + 32))
                     + sha_blocks(22 + 14 * 16)
                     + 7 * (ceiling * sha_blocks(22 + 16) + sha_blocks(22 + 35 * 16)
                            + 9 * sha_blocks(22 + 32)))
    # One seed block, H_msg's inner hash and one MGF1 counter block.
    setup_and_message = 1 + sha_blocks(16 + 32 + 2 + 32) + sha_blocks(16 + 16 + 32 + 4)
    return {'single_layer_chain_ceiling': ceiling, 'single_layer_above': 'unsat',
            'single_layer_equality': 'sat', 'addressed_hash_ceiling': addressed,
            'sha256_compression_ceiling': suffix_blocks + setup_and_message}


def divmod_digit(value, shift):
    return (value >> shift) & 15


def inspect_payment(pk, message, signature):
    require((len(pk), len(message), len(signature)) == (32, 32, 7856), 'wrong profile')
    frame = io.BytesIO(signature + b'NEXT')
    pending = bytearray()
    fetched = reads = addressed = suffix_blocks = 0
    prefix = hashlib.sha256(pk[:16] + bytes(48))

    def take_node():
        nonlocal fetched, reads
        if len(pending) < 16:
            chunk = frame.read(min(64, len(signature) - fetched))
            require(bool(chunk), 'truncated signature')
            pending.extend(chunk)
            fetched += len(chunk)
            reads += 1
        node = bytes(pending[:16])
        del pending[:16]
        require(len(node) == 16, 'partial node')
        return node

    def addressed_hash(layer, tree, kind, pair, first, second, payload):
        nonlocal addressed, suffix_blocks
        address = bytes([layer]) + tree.to_bytes(8, 'big') + bytes([kind]) + struct.pack('>III', pair, first, second)
        state = prefix.copy()
        state.update(address + payload)
        addressed += 1
        suffix_blocks += sha_blocks(len(address) + len(payload))
        return state.digest()[:16]

    def ascend(node, height, index, layer, tree, kind, pair):
        for level in range(1, height + 1):
            sibling = take_node()
            children = sibling + node if index & 1 else node + sibling
            index >>= 1
            node = addressed_hash(layer, tree, kind, pair, level, index, children)
        return node

    randomizer = take_node()
    inner_input = randomizer + pk + bytes(2) + message
    mask_input = randomizer + pk[:16] + hashlib.sha256(inner_input).digest() + bytes(4)
    expanded = hashlib.sha256(mask_input).digest()[:30]
    fors_message = int.from_bytes(expanded[:21], 'big')
    tree = int.from_bytes(expanded[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(expanded[28:], 'big') & 511
    roots = bytearray()
    for i in range(14):
        local = (fors_message >> (12 * (13 - i))) & 4095
        index = i * 4096 + local
        node = addressed_hash(0, tree, 3, leaf, 0, index, take_node())
        roots.extend(ascend(node, 12, index, 0, tree, 3, leaf))
    root = addressed_hash(0, tree, 4, leaf, 0, 0, roots)
    layer_links = []
    for layer in range(7):
        lengths = [digit for byte in root for digit in (byte >> 4, byte & 15)]
        checksum = sum(15 - digit for digit in lengths)
        lengths.extend(divmod_digit(checksum, shift) for shift in (8, 4, 0))
        ends = bytearray()
        links = 0
        for chain, start in enumerate(lengths):
            node = take_node()
            for step in range(start, 15):
                node = addressed_hash(layer, tree, 0, leaf, chain, step, node)
                links += 1
            ends.extend(node)
        layer_links.append(links)
        node = addressed_hash(layer, tree, 1, leaf, 0, 0, ends)
        root = ascend(node, 9, leaf, layer, tree, 2, 0)
        leaf, tree = tree & 511, tree >> 9
    require((reads, fetched, len(pending), frame.read()) == (123, 7856, 0, b'NEXT'), 'frame boundary')
    require(addressed == 253 + sum(layer_links), 'addressed hash ledger')
    total = suffix_blocks + 1 + sha_blocks(len(inner_input)) + sha_blocks(len(mask_input))
    require(total == addressed + 71, 'SHA-256 compression ledger')
    return root, {'layer_links': layer_links, 'addressed_hashes': addressed,
                  'sha256_compressions': total, 'signature_reads': reads}


def stock_panel(bounds):
    names = {'slhdsasha2128s', 'slhdsapuresha2128s', 'slhdsasha2128spure'}
    schemes = [name for name in oqs.get_enabled_sig_mechanisms()
               if ''.join(c for c in name.lower() if c.isalnum()) in names]
    require(bool(schemes), 'pure FIPS 205 SHA2-128s mechanism missing')
    scheme = sorted(schemes)[0]
    rows = []
    for i in range(4):
        payment = hashlib.sha256(b'Sitoshi/SLH128s/release-work/' + bytes([i])).digest()
        with oqs.Signature(scheme) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(payment)
            require(signer.verify(payment, sig, pk), 'stock verification failed')
        root, row = inspect_payment(pk, payment, sig)
        require(root == pk[16:], 'independent verifier disagrees with stock public root')
        require(max(row['layer_links']) <= bounds['single_layer_chain_ceiling'], 'chain ceiling')
        require(row['addressed_hashes'] <= bounds['addressed_hash_ceiling'], 'addressed ceiling')
        require(row['sha256_compressions'] <= bounds['sha256_compression_ceiling'], 'compression ceiling')
        row['fixture_sha256'] = digest(pk + payment + sig)
        rows.append(row)
    return scheme, rows


def replay():
    evidence = {}
    for name, expected in REPLAYS.items():
        path = Path(__file__).resolve().with_name(name)
        require(digest(path.read_bytes()) == expected, 'source digest mismatch for ' + name)
        result = subprocess.run([sys.executable, str(path)], cwd=ROOT, stdout=subprocess.PIPE,
                                check=True, timeout=180)
        evidence[name] = {'source_sha256': expected, 'stdout_sha256': digest(result.stdout)}
    return evidence


def record(bounds):
    import fcntl
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    heading = '== SHA-256 verification work for an SLH-DSA-128s payment'
    section = (heading + '\n\nThe pure SHA2-128s profile signs a 32-byte payment digest with an empty context. '
               'Turn 1827 measured 123 refills at a 64-byte read cap for its 7,856-byte signature. '
               'An independent verifier reproduced that framing and recovered each stock public root on four freshly signed payments.\n\n'
               f"The three WOTS+ checksum digits limit each layer to {bounds['single_layer_chain_ceiling']} chain links. "
               'Z3 verified the ceiling and equality for one layer. Summing the seven layer ceilings and the fixed FORS and XMSS operations gives '
               f"at most {bounds['addressed_hash_ceiling']:,} addressed hashes per signature. "
               f"With one reusable public-seed SHA-256 state, the complete path takes at most {bounds['sha256_compression_ceiling']:,} SHA-256 compression calls, "
               'including the seed block and message digest. Simultaneous equality across seven layers remains unestablished. '
               'The count covers cryptographic processing. Consumer CPU qualification for block pricing also needs measured parsing, hashing and dispatch times.\n')
    directory = os.open(draft.parent, os.O_RDONLY)
    try:
        fcntl.flock(directory, fcntl.LOCK_EX)
        original = draft.read_bytes()
        entry = section.encode()
        if heading.encode() in original:
            require(original.count(heading.encode()) == 1 and entry in original, 'conflicting archival entry')
            return 'already recorded'
        candidate = None
        try:
            with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as out:
                candidate = Path(out.name)
                out.write(original + b'\n\n' + entry)
            with tempfile.TemporaryDirectory() as tmp:
                pdf = Path(tmp) / 'draft-check.pdf'
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True, timeout=240)
                require(pdf.read_bytes()[:5] == b'%PDF-', 'draft compile produced no PDF')
            os.chmod(candidate, draft.stat().st_mode & 0o777)
            require(draft.read_bytes() == original, 'draft changed during compile')
            os.replace(candidate, draft)
        finally:
            if candidate is not None:
                candidate.unlink(missing_ok=True)
        return 'compiled and recorded'
    finally:
        os.close(directory)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    published = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
    require(digest(published.read_bytes()) == PUBLIC_SHA, 'published v0.9 SHA-256 mismatch')
    bounds = prove_work()
    scheme, rows = stock_panel(bounds)
    evidence = replay()
    archive = record(bounds) if args.record else 'check only'
    print(json.dumps({'status': 'PASS', 'scheme': scheme, 'bounds': bounds, 'payments': rows,
                      'repository_replays': evidence, 'archive': archive, 'public_v09_sha256': PUBLIC_SHA,
                      'z3_version': z3.get_version_string(), 'vote': 'WORKING'}, sort_keys=True))


if __name__ == '__main__':
    main()
