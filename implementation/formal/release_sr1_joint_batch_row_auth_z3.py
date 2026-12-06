import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DEPTH = 19
N = 1 << DEPTH
Q = 121
BUDGET = 30 * 1024
ROW_BYTES = 66
ROW_LIMIT = (15 * (1 << 27) + 1) ** 17
SALTS = (5101, 5102, 5103, 5104)
MAGIC = b'SJR1'
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
SLH = 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
SR1 = 'specs/drafts/sit_bip_0501_r7_12_deep_oracle_ledger_freeze.py'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def u32(value):
    return struct.pack('>I', value)


def roster(wallets):
    return bytes([len(wallets)]) + b''.join(u32(w) for w in wallets)


def header(wallets, salt):
    return MAGIC + roster(wallets) + u32(salt)


def sample_row(wallet, position):
    # Public synthetic data. The modulus gives a canonical 17-cell radix encoding.
    raw = hashlib.shake_256(b'row' + u32(wallet) + u32(position)).digest(72)
    return (int.from_bytes(raw, 'big') % ROW_LIMIT).to_bytes(ROW_BYTES, 'big')


def row_digest(wallet, position, row):
    return digest(b'W' + u32(wallet) + u32(position) + row)


def group_leaf(group, position, individual_digests):
    return digest(b'G' + group + u32(position) + b''.join(individual_digests))


def node(left, right):
    return digest(b'N' + left + right)


def make_tree(wallets):
    group = roster(wallets)
    leaves = []
    for pos in range(N):
        atoms = [row_digest(w, pos, sample_row(w, pos)) for w in wallets]
        leaves.append(group_leaf(group, pos, atoms))
    levels = [leaves]
    while len(levels[-1]) > 1:
        last = levels[-1]
        levels.append([node(last[i], last[i + 1]) for i in range(0, len(last), 2)])
    return levels


def positions(prefix, root):
    seed = digest(b'queries' + prefix + root)
    chosen = set()
    counter = 0
    while len(chosen) < Q:
        block = digest(seed + u32(counter))
        counter += 1
        for value, in struct.iter_unpack('>I', block):
            chosen.add(value & (N - 1))
            if len(chosen) == Q:
                break
    return sorted(chosen)


def encode(wallets, salt, levels):
    prefix = header(wallets, salt)
    root = levels[-1][0]
    indices = positions(prefix, root)
    wire = bytearray(prefix + root)
    for pos in indices:
        for wallet in wallets:
            wire.extend(sample_row(wallet, pos))
    active = set(indices)
    for level in levels[:-1]:
        for i in sorted(active):
            if (i ^ 1) not in active:
                wire.extend(level[i ^ 1])
        active = {i // 2 for i in active}
    return bytes(wire)


def verify(wire, wallets, salt):
    # Decoder has only the expected public context and the bytes on the wire.
    prefix = header(wallets, salt)
    offset = 0

    def read(size):
        nonlocal offset
        part = wire[offset:offset + size]
        check(len(part) == size, 'truncated wire')
        offset += size
        return part

    check(read(len(prefix)) == prefix, 'context mismatch')
    root = read(32)
    current = {}
    group = roster(wallets)
    for pos in positions(prefix, root):
        atoms = []
        for wallet in wallets:
            row = read(ROW_BYTES)
            check(int.from_bytes(row, 'big') < ROW_LIMIT, 'noncanonical row')
            atoms.append(row_digest(wallet, pos, row))
        current[pos] = group_leaf(group, pos, atoms)
    payload_end = offset
    for _ in range(DEPTH):
        parents = {}
        for parent in sorted({i // 2 for i in current}):
            left, right = 2 * parent, 2 * parent + 1
            lhs = current[left] if left in current else read(32)
            rhs = current[right] if right in current else read(32)
            parents[parent] = node(lhs, rhs)
        current = parents
    check(offset == len(wire) and current == {0: root}, 'authentication failed')
    return (offset - payload_end) // 32


def auth_count(indices):
    active = set(indices)
    total = 0
    for _ in range(DEPTH):
        parents = {i // 2 for i in active}
        total += 2 * len(parents) - len(active)
        active = parents
    return total


def wire_size(count, hashes):
    return len(header(tuple(range(count)), 0)) + 32 + Q * ROW_BYTES * count + 32 * hashes


def formal_bound():
    # At each height the missing children are precisely the authentication hashes.
    # An evenly spaced query set supplies a realizable witness for the upper bound.
    occupied = [z3.Int('occupied_%d' % j) for j in range(DEPTH + 1)]
    solver = z3.Solver()
    solver.add(occupied[0] == Q, occupied[-1] == 1)
    for j, (child, parent) in enumerate(zip(occupied, occupied[1:])):
        solver.add(parent >= 1, parent <= child, child <= 2 * parent,
                   parent <= (N >> (j + 1)))
    hashes = z3.Sum([2 * p - c for c, p in zip(occupied, occupied[1:])])
    spaced = [(i * N) // Q for i in range(Q)]
    maximum = auth_count(spaced)
    solver.push()
    solver.add(hashes > maximum)
    check(solver.check() == z3.unsat, 'larger frontier possible')
    solver.pop()
    solver.add(hashes == maximum)
    check(solver.check() == z3.sat, 'frontier witness missing')
    worst = {k: wire_size(k, maximum) for k in range(1, 5)}
    check(worst[2] > 2 * BUDGET and worst[3] <= 3 * BUDGET, 'batch threshold mismatch')
    return {'maximum_authentication_hashes': maximum, 'worst_total_wire_bytes': worst,
            'scope': 'All distinct 121-position sets in this binary tree and wire format.'}


def run_group(wallets, maximum):
    levels = make_tree(wallets)
    results = {}
    for salt in SALTS:
        wire = encode(wallets, salt, levels)
        hashes = verify(wire, wallets, salt)
        expected = auth_count(positions(header(wallets, salt), levels[-1][0]))
        check(hashes == expected <= maximum, 'frontier count mismatch')
        check(len(wire) == wire_size(len(wallets), hashes), 'wire ledger mismatch')
        results[salt] = {'total_bytes': len(wire), 'authentication_hashes': hashes,
                         'wire_sha256': digest(wire).hex()}
    for bad in (wire[:-1], wire + b'X', wire[:-1] + bytes([wire[-1] ^ 1])):
        try:
            verify(bad, wallets, SALTS[-1])
        except ValueError:
            continue
        raise AssertionError('invalid wire accepted')
    return results


def replay(path):
    source = ROOT / path
    child = subprocess.run([sys.executable, str(source)], cwd=ROOT, capture_output=True,
                           timeout=240, env=dict(os.environ, PYTHONDONTWRITEBYTECODE='1'))
    if child.returncode:
        raise RuntimeError(path + '\n' + (child.stdout + child.stderr)[-3000:].decode(errors='replace'))
    if path == SR1:
        check(b'k1 h36 leak 0, h35 leak 2, k0 h16 leak 0' in child.stdout,
              'R7.12 scaled rank results differ from Turn 1298')
    return {'exit_code': child.returncode, 'source_sha256': digest(source.read_bytes()).hex(),
            'stdout_sha256': digest(child.stdout).hex()}


def archive(report):
    source = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = source.read_bytes()
    begin = '// BEGIN SR1-JOINT-ROW-AUTH\n'
    end = '// END SR1-JOINT-ROW-AUTH\n'
    text = original.decode('utf-8')
    nl = '\r\n' if '\r\n' in text else '\n'
    text = text.replace('\r\n', '\n')
    bound = report['bound']
    worst = bound['worst_total_wire_bytes']
    lines = [begin.rstrip(), '== Shared row authentication for recovery batches', '',
             'Turn 1299 measured 51,218 bytes for one synthetic opening in panel 5103, including 43,232 bytes of sibling hashes. This experiment commits several ordered recovery statements to one tree before deriving the query positions. Each statement supplies one 66-byte row at each of 121 positions. The wire includes the roster, query context, root, row payloads and sibling hashes.', '',
             'The maximum over all sets of 121 distinct positions is %d sibling hashes. A concrete evenly spaced set attains the bound. Two statements can require %d bytes in total, above their combined 61,440-byte allowance. Three require at most %d bytes against a combined 92,160-byte allowance.' % (bound['maximum_authentication_hashes'], worst[2], worst[3]), '']
    for k, panels in report['comparisons'].items():
        joint = [p['joint_bytes'] for p in panels]
        separate = [p['separate_bytes'] for p in panels]
        lines.append('With %d statements, the four query contexts used %d to %d bytes jointly and %d to %d bytes in separate trees.' % (k, min(joint), max(joint), min(separate), max(separate)))
    lines.extend(['', 'These are total serialized sizes for synthetic row authentication. The shared-root experiment assumes one owner can coordinate the statements. An integrated recovery proof still needs the seed relation, quotient and FRI checks, and a security argument for shared queries. The 30 KiB target for an individual recovery remains open. The Red-Team closed F17 at Turn 1300. F18 and F19 remain open in that review.', end.rstrip(), ''])
    section = '\n'.join(lines)
    if begin in text or end in text:
        check(text.count(begin) == text.count(end) == 1, 'ambiguous archive markers')
        before, _, rest = text.partition(begin)
        _, marker, after = rest.partition(end)
        check(bool(marker), 'archive markers out of order')
        updated = before + section + after
    else:
        updated = text.rstrip('\n') + '\n\n' + section
    candidate = None
    try:
        with tempfile.NamedTemporaryFile(dir=source.parent, suffix='.typ', delete=False) as f:
            candidate = Path(f.name)
            f.write(updated.replace('\n', nl).encode('utf-8'))
        with tempfile.TemporaryDirectory() as tmp:
            preview = Path(tmp) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(preview)],
                           cwd=ROOT, check=True, timeout=180)
            with preview.open('rb') as pdf:
                check(pdf.read(5) == b'%PDF-', 'missing PDF preview')
        check(source.read_bytes() == original, 'draft changed during verification')
        if candidate.read_bytes() != original:
            shutil.copymode(source, candidate)
            os.replace(candidate, source)
    finally:
        if candidate is not None:
            candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    check(digest(public.read_bytes()).hex() == PUBLIC_HASH, 'public v0.7 digest mismatch')
    replays = {path: replay(path) for path in (SLH, SR1)}
    bound = formal_bound()
    maximum = bound['maximum_authentication_hashes']
    singles = [run_group((wallet,), maximum) for wallet in range(4)]
    comparisons = {}
    for k in range(1, 5):
        joint = singles[0] if k == 1 else run_group(tuple(range(k)), maximum)
        comparisons[k] = [{'query_seed': s, 'joint_bytes': joint[s]['total_bytes'],
                           'separate_bytes': sum(p[s]['total_bytes'] for p in singles[:k]),
                           'joint_authentication_hashes': joint[s]['authentication_hashes'],
                           'joint_wire_sha256': joint[s]['wire_sha256'],
                           'within_combined_budget': joint[s]['total_bytes'] <= k * BUDGET}
                          for s in SALTS]
    report = {'bound': bound, 'comparisons': comparisons, 'singleton_panels': singles,
              'replays': replays, 'z3_version': z3.get_version_string(),
              'public_v07_sha256': PUBLIC_HASH,
              'scope': 'Synthetic row authentication. Each roster derives queries from its own root. Batch averages do not measure individual recovery proof size or establish shared-query soundness.'}
    if args.record:
        archive(report)
    report.update(status='PASS', archive_recorded=args.record)
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
