"""Replay the sealed payment and certify a fixed-tree endpoint commitment cost."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
PAYMENT = 'implementation/crypto/op_cat_winternitz_payment_endpoint_weight.py'
FROZEN = 'implementation/redteam/rt_t005_v12_frozen_table_disposition.py'
ARCHIVE = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
PUBLIC_HASH = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
HEADING = '== Compression cost of a fixed 68-endpoint commitment'
TO_ALT, FROM_ALT, CAT, SHA = 0x6b, 0x6c, 0x7e, 0xa8


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def compression_blocks(size):
    return (size + 9 + 63) // 64


def replay(path):
    run = subprocess.run([sys.executable, '-B', path], cwd=ROOT, text=True,
                         capture_output=True, timeout=150)
    require(run.returncode == 0, f'{path} failed\n{run.stdout[-2000:]}\n{run.stderr[-2000:]}')
    return run.stdout


def dictionaries(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from dictionaries(child)
    elif isinstance(value, list):
        for child in value:
            yield from dictionaries(child)


def sealed_payment():
    output = replay(PAYMENT)
    decoder = json.JSONDecoder()
    for start in re.finditer(r'(?m)^[ \t]*(?=\{)', output):
        try:
            report, _ = decoder.raw_decode(output, start.end())
        except ValueError:
            continue
        if report.get('status') != 'PASS':
            continue
        rows = [row for row in dictionaries(report) if row.get('mode') == 'sealed' and 'weight_WU' in row]
        if len(rows) != 1:
            continue
        row = rows[0]
        require(row['weight_WU'] == 4 * row['stripped_B'] + row['input_witness_B'] + row['marker_flag_B'], 'payment weight accounting')
        require(row['weight_WU'] == 9154 and row['weight_WU_saved_vs_literal'] == 2001, 'sealed payment fixture changed')
        require(row['script_sha256_compression_blocks'] == 590 and row['chain_sha256_calls'] == 480, 'archived SHA counts changed')
        require(row['script_sha256_calls'] == row['chain_sha256_calls'] + row['endpoint_sha256_calls'], 'unexpected explicit hash operation')
        return row
    raise ValueError('missing sealed row in the passing payment receipt')


def candidate_tree():
    # Eight sealed endpoints feed the root directly. The remaining sixty form four children.
    groups = [tuple(range(start, start + 15)) for start in range(8, 68, 15)]
    return tuple(range(8)) + tuple(groups)


def reference(tree, endpoints):
    if isinstance(tree, int):
        return digest(endpoints[tree])
    return digest(b''.join(reference(child, endpoints) for child in tree))


def emit(tree):
    if isinstance(tree, int):
        return bytes([SHA])
    return concatenate(tree) + bytes([SHA])


def concatenate(children):
    if len(children) == 1:
        return emit(children[0])
    mid = len(children) // 2
    # The rightmost input starts on top. Restore it after computing the left half.
    return (concatenate(children[mid:]) + bytes([TO_ALT]) + concatenate(children[:mid])
            + bytes([FROM_ALT, CAT]))


def execute(script, endpoints):
    require(len(endpoints) == 68 and all(len(x) == 32 for x in endpoints), 'expected 68 chain endpoints of 32 bytes')
    stack, alt = list(endpoints), []
    blocks = calls = largest_cat = cat_bytes = 0
    for op in script:
        if op == TO_ALT:
            alt.append(stack.pop())
        elif op == FROM_ALT:
            stack.append(alt.pop())
        elif op == CAT:
            right = stack.pop()
            joined = stack.pop() + right
            require(len(joined) <= 520, 'oversized CAT result')
            largest_cat = max(largest_cat, len(joined))
            cat_bytes += len(joined)
            stack.append(joined)
        elif op == SHA:
            item = stack.pop()
            blocks += compression_blocks(len(item))
            calls += 1
            stack.append(digest(item))
        else:
            raise ValueError(f'unexpected opcode {op}')
    require(len(stack) == 1 and not alt, 'fragment stack effect')
    return stack[0], {'compression_blocks': blocks, 'sha256_calls': calls, 'largest_CAT_B': largest_cat,
                      'CAT_output_bytes_summed': cat_bytes, 'fragment_B': len(script)}


def prove_minimum(measured):
    # Every internal node hashes 2..16 ordered 32-byte children. A rooted tree with
    # 68 leaves has sum((arity - 1) * node_count) = 67, whatever its depth.
    counts = {k: z3.Int(f'n_{k}') for k in range(2, 520 // 32 + 1)}
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*[v >= 0 for v in counts.values()])
    solver.add(z3.Sum([(k - 1) * v for k, v in counts.items()]) == 67)
    total = 68 + z3.Sum([compression_blocks(32 * k) * v for k, v in counts.items()])
    solver.push()
    solver.add(total < measured)
    lower = solver.check()
    solver.pop()
    solver.add(total == measured, counts[15] == 4, counts[12] == 1)
    witness = solver.check()
    require(lower == z3.unsat and witness == z3.sat, f'cost proof: lower={lower}, witness={witness}')
    return {'strictly_cheaper': str(lower), 'measured_shape': str(witness)}


def update_archive(paragraph):
    original = ARCHIVE.read_bytes()
    section = HEADING + '\n\n' + paragraph + '\n'
    existing = original.decode('utf-8').replace('\r\n', '\n')
    if HEADING in existing:
        require(existing.count(HEADING) == 1 and section in existing, 'existing archive entry differs')
        return 'already present'
    with tempfile.TemporaryDirectory(dir=ARCHIVE.parent) as temp:
        source = Path(temp) / 'candidate.typ'
        # Use a sibling source so all existing relative Typst imports keep their base.
        with tempfile.NamedTemporaryFile(dir=ARCHIVE.parent, suffix='.typ', delete=False) as handle:
            sibling = Path(handle.name)
        try:
            ending = '\r\n' if b'\r\n' in original else '\n'
            addition = ('\n\n' + section).replace('\n', ending).encode('utf-8')
            source.write_bytes(original + addition)
            shutil.copyfile(source, sibling)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(sibling), str(Path(temp) / 'preview.pdf')], cwd=ROOT, check=True, timeout=150)
            shutil.copymode(ARCHIVE, sibling)
            require(ARCHIVE.read_bytes() == original, 'archival draft changed during compilation')
            os.replace(sibling, ARCHIVE)
        finally:
            sibling.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(digest(PDF.read_bytes()).hex() == PUBLIC_HASH, 'public v1.1 SHA-256 mismatch')
    frozen = replay(FROZEN)
    require('PASS: RT-T005-V12 | RTT005_V12_SIX_REPORTS_EXCLUDED' in frozen, 'missing joint signature and SR-1 model receipt')
    row = sealed_payment()
    endpoints = [digest(b'Sitoshi endpoint fixture/' + bytes([i])) for i in range(68)]
    tree = candidate_tree()
    script = emit(tree)
    root, cost = execute(script, endpoints)
    require(root == reference(tree, endpoints), 'emitted script disagrees with ordered tree')
    for i in range(68):
        changed = list(endpoints)
        changed[i] = bytes([changed[i][0] ^ 1]) + changed[i][1:]
        changed_root, changed_cost = execute(script, changed)
        require(changed_root == reference(tree, changed) and changed_root != root and changed_cost == cost, f'endpoint {i} control')
    require(cost['compression_blocks'] == 107 and cost['sha256_calls'] == 73, 'candidate hash accounting')
    proof = prove_minimum(cost['compression_blocks'])
    baseline = row['script_sha256_compression_blocks'] - row['chain_sha256_calls']
    paragraph = (f'The Turn 2143 sealed payment replayed at {row["weight_WU"]:,} WU. Its explicit SHA-256 operations used {baseline} compression blocks for the endpoint commitment and 480 for the signature chains. '
                 f'A separate executable commitment fragment used {cost["compression_blocks"]} compression blocks. It seals each of the 68 endpoints once, hashes four groups of 15 seals, then hashes the four group digests with the eight remaining seals in a fixed order. '
                 'Z3 excluded a cheaper fixed tree in which every internal node hashes the direct concatenation of two to sixteen 32-byte children and every leaf receives one SHA-256 seal. '
                 'The new tree changes the commitment root. Its full payment weight and native verification time remain unmeasured.')
    archive = update_archive(paragraph) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'frozen_signature_and_SR1_model': 'replayed', 'payment_WU': row['weight_WU'], 'archived_endpoint_blocks': baseline, 'candidate_fragment': cost, 'endpoint_mutations_checked': 68, 'proof': proof, 'archive': archive, 'public_v1_1_sha256': PUBLIC_HASH}, sort_keys=True))


if __name__ == '__main__':
    main()
