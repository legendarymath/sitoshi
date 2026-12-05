"""Check a candidate SR-1 challenge map and its opening transport, separately from the views."""
import hashlib
import itertools
import json
import math
import os
import struct
import subprocess
import sys
import tempfile
from functools import lru_cache
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
REPLAYS = {
    'release_slh128s_complete_fors_floor_z3.py': 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186',
    'release_fe1_reference_prefix_induction_z3.py': 'd04ea8f681fd715aca99c8e1dc15fe19e25fa5be7b926154b6bbdc32dbd8ba98',
}
ROUNDS = 383
PAIRS = ROUNDS // 2
DRAW = 1 << 1024
LIMIT = DRAW >> 224
TRITS = range(3)
PAIR_VALUES = tuple(itertools.product(TRITS, repeat=2))


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


@lru_cache(maxsize=None)
def suffix(pairs, equal_needed):
    # One final unpaired trit always remains. Counts are exact integers.
    if equal_needed <= 0:
        return 3 * 9 ** pairs
    if equal_needed > pairs:
        return 0
    return 3 * suffix(pairs - 1, equal_needed - 1) + 6 * suffix(pairs - 1, equal_needed)


def decode_rank(pairs, equal_needed, rank):
    need(0 <= rank < suffix(pairs, equal_needed), 'rank outside allowed set')
    result = []
    for remaining in reversed(range(pairs)):
        for a, b in PAIR_VALUES:
            next_needed = max(0, equal_needed - int(a == b))
            count = suffix(remaining, next_needed)
            if rank < count:
                result.extend((a, b))
                equal_needed = next_needed
                break
            rank -= count
        else:
            raise RuntimeError('rank traversal exhausted')
    need(equal_needed == 0 and rank < 3, 'invalid terminal state')
    return tuple(result + [rank])


def volume(pairs, threshold, equal_options, different_options, tail_options):
    return tail_options * sum(math.comb(pairs, j) * equal_options ** j * different_options ** (pairs - j) for j in range(threshold, pairs + 1))


def check_combinatorics():
    # If each round admits two trits, every pair admits four choices. At most
    # two are equal. Replacing one different option by an equal option can only
    # increase acceptance for the monotone 'at least k equal' event.
    left, right = z3.Ints('left right')
    count = z3.Sum([z3.If(z3.And(left != x, right != x), 1, 0) for x in TRITS])
    s = z3.Solver()
    s.add(left >= 0, left < 3, right >= 0, right < 3)
    s.add(count != z3.If(left == right, 2, 1))
    need(s.check() == z3.unsat, 'bad-trit intersection lemma')
    for pairs in range(3):
        words = tuple(itertools.product(TRITS, repeat=2 * pairs + 1))
        for k in range(pairs + 1):
            allowed = [w for w in words if sum(w[2*i] == w[2*i+1] for i in range(pairs)) >= k]
            decoded = [decode_rank(pairs, k, r) for r in range(suffix(pairs, k))]
            need(decoded == allowed, 'enumeration differs from lexicographic oracle')
            best = max(sum(all(x != y for x, y in zip(w, bad)) for w in allowed) for bad in words)
            need(best == volume(pairs, k, 2, 2, 2), 'wrong fixed-transcript bound')


def choose_threshold():
    rows = []
    for k in range(PAIRS + 1):
        domain = suffix(PAIRS, k)
        need(domain == volume(PAIRS, k, 3, 6, 3), 'domain count mismatch')
        admitted = volume(PAIRS, k, 2, 2, 2)
        quotient, remainder = divmod(DRAW, domain)
        # Modulo reduction gives every rank q or q+1 preimages. At most
        # min(remainder, admitted) accepted ranks receive the extra preimage.
        upper = quotient * admitted + min(remainder, admitted)
        lower = quotient * admitted  # attainable set with the same forbidden trit throughout
        rows.append((upper, lower))
    k = max(i for i, (upper, _) in enumerate(rows) if upper <= LIMIT)
    need(all(lower > LIMIT for _, lower in rows[k+1:]), 'higher threshold unresolved under modulo bias')
    return k, rows[k][0]


def h(tag, index, party, data):
    return sha(b'Sitoshi/paired-transport/fixture/v1/' + tag + struct.pack('>HB', index, party) + data)


def seeds(parent, i, party):
    return [h(b'child', i + j, party, parent) for j in range(2)]


def commitment(seed, i, party):
    # Transport fixture stand-in. A real MPC repetition commits to its actual view.
    return h(b'leaf', i, party, seed)


def fixture():
    entries, roots = [], []
    for i in range(0, ROUNDS, 2):
        for party in TRITS:
            parent = h(b'parent', i, party, b'reproducible test only')
            leaves = seeds(parent, i, party) if i + 1 < ROUNDS else [parent]
            hashes = [commitment(seed, i+j, party) for j, seed in enumerate(leaves)]
            node = h(b'pair', i, party, b''.join(hashes)) if len(hashes) == 2 else hashes[0]
            entries.append((parent, leaves, hashes, node))
            roots.append(node)
    return entries, sha(b'Sitoshi/paired-transport/root/v1' + b''.join(roots))


def encode(challenge, entries, root):
    out = bytearray(root)
    for index, (parent, leaves, hashes, node) in enumerate(entries):
        i, party = 2 * (index // 3), index % 3
        hidden = [challenge[i+j] == party for j in range(len(leaves))]
        if all(hidden):
            out.extend(node)
        elif not any(hidden):
            out.extend(parent)
        else:
            for j, hide in enumerate(hidden):
                out.extend(hashes[j] if hide else leaves[j])
    return bytes(out)


def verify_packet(challenge, packet, expected_root):
    cursor = 0
    def take():
        nonlocal cursor
        word = packet[cursor:cursor+32]
        cursor += 32
        if len(word) != 32:
            raise ValueError('short opening')
        return word
    try:
        if take() != expected_root:
            return False
        roots = []
        for i in range(0, ROUNDS, 2):
            for party in TRITS:
                hidden = [x == party for x in challenge[i:i+2]]
                if all(hidden):
                    roots.append(take())
                    continue
                if any(hidden):
                    hashes = [take() if hide else commitment(take(), i+j, party) for j, hide in enumerate(hidden)]
                else:
                    parent = take()
                    leaves = seeds(parent, i, party) if len(hidden) == 2 else [parent]
                    hashes = [commitment(seed, i+j, party) for j, seed in enumerate(leaves)]
                roots.append(h(b'pair', i, party, b''.join(hashes)) if len(hashes) == 2 else hashes[0])
        return cursor == len(packet) and sha(b'Sitoshi/paired-transport/root/v1' + b''.join(roots)) == expected_root
    except ValueError:
        return False


def transport(k):
    entries, root = fixture()
    # Equal pair: three words. Different pair: five. Tail and root: four.
    expected = 32 * (5 * PAIRS - 2 * k + 4)
    j = z3.Int('equal_pairs')
    s = z3.Solver()
    s.add(j >= k, j <= PAIRS, 32 * (5 * PAIRS - 2 * j + 4) > expected)
    need(s.check() == z3.unsat, 'packet ceiling failed')
    worst = (0, 0) * k + (0, 1) * (PAIRS - k) + (2,)
    packet = encode(worst, entries, root)
    need(len(packet) == expected and verify_packet(worst, packet, root), 'worst packet round trip')
    need(expected < 30000, 'strict transport target missed')
    for damaged in [packet[:-1], packet+b'\x00', packet[:-1]+bytes([packet[-1]^1])]:
        need(not verify_packet(worst, damaged, root), 'damaged packet accepted')
    lengths = []
    for i in range(16):
        transcript = b'Sitoshi/SR1/paired-challenge/test-v1' + root + struct.pack('>H', i)
        draw = int.from_bytes(hashlib.shake_256(transcript).digest(128), 'big')
        challenge = decode_rank(PAIRS, k, draw % suffix(PAIRS, k))
        wire = encode(challenge, entries, root)
        need(len(wire) <= expected and verify_packet(challenge, wire, root), 'derived fixture failed')
        lengths.append(len(wire))
    return {'worst_bytes': expected, 'bytes_left_for_all_other_fields': 29999-expected, 'worst_packet_sha256': sha(packet).hex(), 'derived_packet_bytes': lengths}


def replay():
    receipts = {}
    for name, digest in REPLAYS.items():
        path = Path(__file__).with_name(name)
        need(sha(path.read_bytes()).hex() == digest, 'replay source drift: ' + name)
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, text=True, timeout=240)
        need(run.returncode == 0, name + ' failed: ' + (run.stdout + run.stderr)[-1200:])
        reports = []
        for line in run.stdout.splitlines():
            try:
                obj = json.loads(line)
            except ValueError:
                continue
            if isinstance(obj, dict):
                reports.append(obj)
        need(any(r.get('status') == 'PASS' for r in reports), 'missing PASS receipt: ' + name)
        receipts[name] = digest
    return receipts


def archive(k, wire):
    marker = '// release-sr1-paired-challenge-transport-v1'
    section = (f'{marker}\n== SR-1 paired challenges and opening bytes\n'
        f'In a candidate challenge map, a fixed 1,024-bit draw selects 383 hidden parties. At least {k} of the 191 adjacent pairs must select the same party. With a 32-byte parent seed or commitment per collapsed branch, the largest serialized opening packet was {wire["worst_bytes"]:,} bytes including its root. That leaves {wire["bytes_left_for_all_other_fields"]:,} bytes under the strict 29,999-byte cap for views and every other field. The existing circuit required 5,283,150 bytes for its globally packed views alone at this repetition count.\n\n'
        'Exact counting includes the bias from reducing the draw modulo the challenge-set size. The bound applies to one fixed transcript with at most two admissible trits in every round. The changed challenge map still needs a full quantum soundness analysis, a zero-knowledge argument and integration with the MPC views. SR1-Q1 remains open.\n\n'
        'Turn 1152 measured a separate BIP-32 master HMAC encoding with 113,491 correction bits in 14,187 bytes. Its transparent correlation proof, blinding, spend binding and quantum soundness remain open. The two encodings have separate byte accounts.\n')
    old = DRAFT.read_bytes()
    eol = '\r\n' if b'\r\n' in old else '\n'
    addition = section.replace('\n', eol).encode()
    if marker.encode() in old:
        need(addition in old, 'existing section differs')
        return 'already present'
    new = old + (eol*2).encode() + addition
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as folder:
        source = Path(folder) / 'candidate.typ'
        source.write_bytes(new)
        # Keep the source beside the draft during typesetting for relative includes.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
            tmp.write(new)
            check_path = Path(tmp.name)
        try:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(check_path), str(Path(folder)/'preview.pdf')], cwd=ROOT, check=True, timeout=180)
            need(DRAFT.read_bytes() == old, 'draft changed during verification')
            os.chmod(source, DRAFT.stat().st_mode & 0o777)
            os.replace(source, DRAFT)
        finally:
            check_path.unlink(missing_ok=True)
    return 'updated'


def main():
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    need(sha(public.read_bytes()).hex() == PUBLIC_HASH, 'public v0.7 digest mismatch')
    check_combinatorics()
    k, upper = choose_threshold()
    wire = transport(k)
    receipts = replay()
    result = {'status': 'PASS', 'rounds': ROUNDS, 'minimum_equal_pairs': k, 'fixed_transcript_accepting_draws_upper': str(upper), 'draw_bits': 1024, 'acceptance_at_most_two_to_minus_224': upper <= LIMIT, 'transport': wire, 'scope': 'Fixed bad trit per round, one ideal uniform draw, fixture commitments and metadata only. Full QROM proof and real MPC views open.', 'formal_replays': receipts, 'public_v07_sha256': PUBLIC_HASH, 'z3': z3.get_version_string()}
    result['draft'] = archive(k, wire) if '--archive' in sys.argv[1:] else 'check only'
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
