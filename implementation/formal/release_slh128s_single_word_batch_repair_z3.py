import argparse
import hashlib
import json
import os
import struct
import subprocess
import tempfile
from pathlib import Path

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
ALGORITHM = 'SLH_DSA_PURE_SHA2_128S'
N = 16
# Ten enrolled roots cover all 512 top leaves. Coordinates are (height, index).
GROUPS = [(5, i) for i in range(4)] + [(6, i) for i in range(2, 8)]
MARKER = '// release-slh128s-single-word-batch-repair-v1'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def prove():
    def excludes(condition, assumptions, label):
        solver = z3.Solver()
        solver.add(*assumptions, condition)
        check(solver.check() == z3.unsat, label)

    original, changed, others = z3.BitVecs('original changed others', 128)
    delta = (original ^ others) ^ (changed ^ others)
    excludes((changed ^ delta) != original, [], 'word recovery')
    excludes(delta == 0, [original != changed], 'changed word has zero syndrome')
    for height in (5, 6):
        active = z3.IntVector('active' + str(height), height + 1)
        rules = [active[0] >= 0, active[0] <= 16]
        for level in range(height):
            rules.extend([active[level + 1] >= 0,
                          active[level + 1] <= 2 ** (height - level - 1),
                          active[level + 1] <= active[level],
                          active[level] <= 2 * active[level + 1]])
        # Each occupied parent has two children. Every unoccupied child of
        # an occupied parent contributes exactly one transmitted sibling.
        words = z3.Sum([2 * active[i + 1] - active[i] for i in range(height)])
        excludes(words > 2 ** (height - 1), rules, 'per-group candidate count')
        excludes(words > 4 * active[0] + (height - 4), rules, 'per-group affine bound')
    targets = z3.IntVector('targets', len(GROUPS))
    words = z3.IntVector('words', len(GROUPS))
    rules = [z3.Sum(targets) == 16]
    for i, (height, _) in enumerate(GROUPS):
        rules.extend([targets[i] >= 0, words[i] >= 0, words[i] <= 4 * targets[i] + height - 4])
    excludes(z3.Sum(words) > 80, rules, 'batch exceeds 80 sibling words')


def address(kind, keypair, first, second):
    # FIPS 205 SHA2 compressed address, hypertree layer 6, tree number 0.
    return bytes([6]) + bytes(8) + bytes([kind]) + struct.pack('>III', keypair, first, second)


class TopTree:
    def __init__(self, public_seed):
        self.prefix = hashlib.sha256(public_seed + bytes(64 - N))

    def digest(self, addr, value):
        hasher = self.prefix.copy()
        hasher.update(addr)
        hasher.update(value)
        return hasher.digest()[:N]

    def leaf(self, secret_seed, position):
        endpoints = bytearray()
        for chain in range(35):
            value = self.digest(address(5, position, chain, 0), secret_seed)
            for step in range(15):
                value = self.digest(address(0, position, chain, step), value)
            endpoints.extend(value)
        return self.digest(address(1, position, 0, 0), endpoints)

    def parent(self, height, index, left, right):
        return self.digest(address(2, 0, height, index), left + right)

    def enroll(self, secret_seed):
        nodes = {(0, i): self.leaf(secret_seed, i) for i in range(512)}
        for height in range(1, 10):
            for i in range(512 >> height):
                nodes[height, i] = self.parent(height, i, nodes[height - 1, 2 * i], nodes[height - 1, 2 * i + 1])
        return nodes


def authentication_path(nodes, position):
    return b''.join(nodes[h, (position >> h) ^ 1] for h in range(9))


def layout(positions):
    groups = []
    for height, index in GROUPS:
        selected = sorted(p for p in positions if p >> height == index)
        if not selected:
            continue
        siblings = []
        active = set(selected)
        for level in range(height):
            siblings.extend((level, i ^ 1) for i in sorted(active) if (i ^ 1) not in active)
            active = {i >> 1 for i in active}
        groups.append(((height, index), selected, siblings))
    return groups


def parity(words):
    total = 0
    for word in words:
        total ^= int.from_bytes(word, 'big')
    return total.to_bytes(N, 'big')


def upper_tree(tree, roots, enrolled_public_root):
    nodes = dict(roots)
    for h in range(5, 9):
        for i in range(0, 512 >> h, 2):
            if (h, i) in nodes and (h, i + 1) in nodes:
                nodes[h + 1, i >> 1] = tree.parent(h + 1, i >> 1, nodes[h, i], nodes[h, i + 1])
    check(nodes[9, 0] == enrolled_public_root, 'local enrollment root')
    return nodes


def open_group(tree, group, held, words):
    root, selected, siblings = group
    nodes = dict(zip(siblings, words, strict=True))
    active = set(selected)
    nodes.update({(0, p): held[p] for p in selected})
    for h in range(root[0]):
        active = {i >> 1 for i in active}
        for i in active:
            nodes[h + 1, i] = tree.parent(h + 1, i, nodes[h, 2 * i], nodes[h, 2 * i + 1])
    return nodes


def receive(tree, trusted, held, groups, frame):
    count = sum(len(group[2]) for group in groups)
    if len(frame) != N * (count + 1):
        return None, 0
    words = [frame[i:i + N] for i in range(0, len(frame) - N, N)]
    recovered = dict(trusted)
    failed = []
    offset = 0
    for group in groups:
        root = group[0]
        segment = words[offset:offset + len(group[2])]
        offset += len(segment)
        nodes = open_group(tree, group, held, segment)
        if nodes[root] == trusted[root]:
            recovered.update(nodes)
        else:
            failed.append((group, segment))
    if not failed:
        return recovered, 0
    if len(failed) != 1:
        return None, 0
    delta = parity(words + [frame[-N:]])
    if delta == bytes(N):
        return None, 0
    group, segment = failed[0]
    root = group[0]
    for i, value in enumerate(segment):
        candidate = segment.copy()
        candidate[i] = parity([value, delta])
        nodes = open_group(tree, group, held, candidate)
        if nodes[root] == trusted[root]:
            recovered.update(nodes)
            return recovered, i + 1
    return None, len(segment)


def encode(nodes, groups):
    words = [nodes[coord] for group in groups for coord in group[2]]
    return b''.join(words + [parity(words)])


def flip(frame, index, mask):
    start = N * index
    return frame[:start] + parity([frame[start:start + N], mask]) + frame[start + N:]


def exercise_wallet(wallet):
    with oqs.Signature(ALGORITHM) as signer:
        public = signer.generate_keypair()
        tree = TopTree(public[:N])
        host = tree.enroll(signer.export_secret_key()[:N])
        check(len(public) == 2 * N and host[9, 0] == public[N:], 'stock enrollment')
        roots = {coord: host[coord] for coord in GROUPS}
        trusted = upper_tree(tree, roots, public[N:])
        positions = {authentication_path(host, p): p for p in range(512)}
        check(len(positions) == 512, 'ambiguous stock path')
        payments = {}
        for i in range(64):
            message = hashlib.sha256(f'Sitoshi SLH batch repair/{wallet}/{i}'.encode()).digest()
            signature = signer.sign(message)
            check(len(signature) == 7856 and signer.verify(message, signature, public), 'stock signature')
            pos = positions[signature[-9 * N:]]
            payments[pos] = (message, signature)
            if len(payments) == 16:
                break
        check(len(payments) == 16, 'distinct stock positions')
        # The receiver starts with these target leaves. Enrollment and target
        # derivation are excluded from the repair count. receive has no secret.
        held = {p: host[0, p] for p in payments}
        groups = layout(held)
        frame = encode(host, groups)
        count = len(frame) // N - 1
        check(count <= 80, 'stock proof size')
        max_trials = 0
        mask = bytes(range(1, N + 1))
        for damaged in range(-1, count + 1):
            incoming = frame if damaged == -1 else flip(frame, damaged, mask)
            rebuilt, trials = receive(tree, trusted, held, groups, incoming)
            check(rebuilt is not None and trials <= 32, 'single-word repair')
            if damaged in (-1, count):
                check(trials == 0, 'intact authentication paths')
            else:
                check(trials >= 1, 'changed sibling went undetected')
            max_trials = max(max_trials, trials)
            for p, (message, signature) in payments.items():
                repaired = signature[:-9 * N] + authentication_path(rebuilt, p)
                check(repaired == signature and signer.verify(message, repaired, public), 'repaired stock payment')
        for malformed in [frame[:-1], frame + bytes(1), b'']:
            check(receive(tree, trusted, held, groups, malformed)[0] is None, 'frame length')
        # Two changes with identical deltas cancel the parity syndrome.
        check(count >= 2 and receive(tree, trusted, held, groups, flip(flip(frame, 0, mask), 1, mask))[0] is None, 'two-word fallback')
        # Use the same enrolled key to attain the wire bound and trial bound
        # separately. These controlled leaf positions are geometry fixtures.
        spread = [i * 32 for i in range(4)] + [i * 64 + j for i in range(2, 8) for j in (0, 32)]
        dense = list(range(128, 192, 4))
        for panel, expected_words, expected_trials in [(spread, 80, 10), (dense, 32, 32)]:
            fixture_groups = layout(panel)
            fixture_frame = encode(host, fixture_groups)
            check(len(fixture_frame) == (expected_words + 1) * N, 'attained sibling count')
            fixture_held = {p: host[0, p] for p in panel}
            rebuilt, trials = receive(tree, trusted, fixture_held, fixture_groups, flip(fixture_frame, expected_words - 1, mask))
            check(rebuilt is not None and trials == expected_trials, 'attained trials')
            check(all(authentication_path(rebuilt, p) == authentication_path(host, p) for p in panel), 'geometry replay')
        return {'distinct_payments': len(payments), 'ordinary_reply_B': count * N,
                'protected_reply_B': len(frame), 'changed_sibling_cases': count,
                'max_trials_on_stock_batch': max_trials, 'stock_signature_rechecks': len(payments) * (count + 2)}


def archive(rows):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    if MARKER.encode() in original:
        return 'section already present'
    samples = ' and '.join(str(row['protected_reply_B']) for row in rows)
    section = f'''\n\n{MARKER}
== Repairing one changed hash in an SLH-DSA signing reply

A paired host can append the 16-byte XOR of all sibling hashes in a batch reply. The signer holds 16 distinct target leaves and checks each occupied subtree against its authenticated enrollment root. If one subtree fails, the XOR difference gives the edit mask. The signer tries that mask on each supplied hash in the failed subtree and accepts a repair only after the root matches. A changed parity word alone leaves all authentication paths usable.

With four aligned 32-leaf subtrees followed by six 64-leaf subtrees, the ordinary reply contains at most 80 sibling hashes. The protected reply therefore occupies at most 1,296 bytes, excluding the request and transport framing. One changed sibling takes at most 32 candidate trials and zero additional WOTS+ leaves. Separate fixtures attained both ceilings. Each trial rehashes the affected group. The trial count measures candidate positions, not hash calls or device latency.

Two fresh enrolled keys produced protected replies of {samples} bytes. For each key, changing every sibling position separately preserved all 16 stock payment signatures after repair. The signer authenticates ten enrolled roots against its public key and relies on the binding of the SLH-DSA tree hash. A missing reply, an invalid length or an unresolved root mismatch still requires retry or seed-based fallback. This wallet transport result leaves the physical verifier-pricing gate open.
'''
    candidate = original + section.encode('utf-8')
    with tempfile.TemporaryDirectory(dir=draft.parent) as directory:
        pdf = Path(directory) / 'preview.pdf'
        fd, name = tempfile.mkstemp(dir=draft.parent, prefix='slh-repair-', suffix='.typ')
        temp = Path(name)
        try:
            with os.fdopen(fd, 'wb') as output:
                output.write(candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp), str(pdf)], cwd=ROOT, check=True)
            check(pdf.read_bytes().startswith(b'%PDF-'), 'draft preview')
            check(draft.read_bytes() == original, 'draft changed during preview')
            os.chmod(temp, draft.stat().st_mode & 0o777)
            os.replace(temp, draft)
        finally:
            temp.unlink(missing_ok=True)
    return 'appended and preview compiled'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    prove()
    rows = [exercise_wallet(i) for i in range(2)]
    result = {'status': 'passed', 'algorithm': ALGORITHM, 'wallets': rows,
              'parity_B': N, 'tight_protected_reply_B': 1296, 'tight_candidate_trials': 32,
              'extra_wots_leaves_per_single_word_repair': 0,
              'scope': 'One changed aligned word, fixed expected layout, intact enrollment and held targets. Structural bounds and stock signature replay. Device timing unmeasured.'}
    if args.archive:
        result['archival_draft'] = archive(rows)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
