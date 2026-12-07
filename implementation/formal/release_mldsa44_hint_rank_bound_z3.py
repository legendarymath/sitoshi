"""Verify the byte ceiling for a framed ML-DSA-44 hint set. Run with --record to archive a passing receipt."""
import argparse
from bisect import bisect_right
import hashlib
import json
from math import comb
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
POLYS, DEGREE, OMEGA = 4, 256, 80
N = POLYS * DEGREE
STOCK = 2420
PREFIX = STOCK - OMEGA - POLYS
COUNTS = (16, 64, 256, 1024)
# Each entry starts the interval of subsets having exactly that population.
BASE = [0]
for population in range(OMEGA + 1):
    BASE.append(BASE[-1] + comb(N, population))
TOTAL = BASE[-1]
WIDTH = ((TOTAL - 1).bit_length() + 7) // 8


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rank_hint(positions):
    require(len(positions) <= OMEGA and all(0 <= p < N for p in positions), 'hint domain')
    require(all(a < b for a, b in zip(positions, positions[1:])), 'hint order')
    value = BASE[len(positions)] + sum(comb(p, j) for j, p in enumerate(positions, 1))
    return value.to_bytes((value.bit_length() + 7) // 8, 'little')


def unrank_hint(data):
    require(len(data) <= WIDTH and (not data or data[-1] != 0), 'noncanonical rank length')
    value = int.from_bytes(data, 'little')
    require(value < TOTAL, 'rank outside hint domain')
    count = bisect_right(BASE, value) - 1
    remainder = value - BASE[count]
    ceiling = N
    result = [0] * count
    for j in range(count, 0, -1):
        lo, hi = j - 1, ceiling
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if comb(mid, j) <= remainder:
                lo = mid
            else:
                hi = mid
        result[j - 1] = lo
        remainder -= comb(lo, j)
        ceiling = lo
    require(remainder == 0, 'unranking residue')
    return result


def read_stock_hint(sig):
    require(len(sig) == STOCK, 'stock length')
    indices = sig[PREFIX:PREFIX + OMEGA]
    positions = []
    start = 0
    for poly, end in enumerate(sig[-POLYS:]):
        require(start <= end <= OMEGA, 'stock row endpoint')
        row = indices[start:end]
        require(all(a < b for a, b in zip(row, row[1:])), 'stock row order')
        positions.extend(poly * DEGREE + i for i in row)
        start = end
    require(not any(indices[start:]), 'stock hint padding')
    return positions


def stock_tail(positions):
    indices = bytes(p % DEGREE for p in positions)
    ends = bytes(sum(p < (poly + 1) * DEGREE for p in positions) for poly in range(POLYS))
    return indices.ljust(OMEGA, b'\x00') + ends


def unsat(name, *constraints):
    solver = z3.Solver()
    solver.add(*constraints)
    require(solver.check() == z3.unsat, name)


def check_bound():
    # At (n,k), subsets excluding position n-1 precede subsets including it.
    # The second interval starts at C(n-1,k), exactly the rank summand for n-1.
    a, b, r, s = z3.Ints('exclude_size include_size rank local_rank')
    unsat('intervals overlap', a >= 0, b >= 0, r >= 0, r < a, s >= 0, s < b, r == a + s)
    local = z3.If(r < a, r, r - a)
    limit = z3.If(r < a, a, b)
    unsat('unranking leaves interval', a >= 0, b >= 0, r >= 0, r < a + b, z3.Or(local < 0, local >= limit))
    unsat('interval inverse', a >= 0, b >= 0, r >= 0, r < a + b, z3.If(r < a, local, a + local) != r)
    for n in range(1, N + 1):
        require(comb(n, 0) == 1, 'empty subset')
        for k in range(1, min(n, OMEGA) + 1):
            require(comb(n, k) == comb(n - 1, k) + comb(n - 1, k - 1), 'Pascal split')
    # The frame reveals the length for free. Count even the empty string and
    # every shorter byte string when testing whether the ceiling can be lowered.
    shorter_strings = (256 ** WIDTH - 1) // 255
    unsat('shorter code capacity', z3.IntVal(TOTAL) <= shorter_strings)
    unsat('rank exceeds width', r >= 0, r < TOTAL, r >= 256 ** WIDTH)
    for k in range(OMEGA + 1):
        for positions, endpoint in ((list(range(k)), BASE[k]), (list(range(N - k, N)), BASE[k + 1] - 1)):
            encoded = rank_hint(positions)
            require(int.from_bytes(encoded, 'little') == endpoint and unrank_hint(encoded) == positions, 'population endpoint')
    for bad in (b'\x00', b'\x01\x00', TOTAL.to_bytes(WIDTH, 'little'), b'\x01' * (WIDTH + 1)):
        try:
            unrank_hint(bad)
        except ValueError:
            continue
        raise ValueError('invalid rank accepted')


def replay_tree():
    path = ROOT / 'implementation/formal/release_wallet_lost_topology_root_search_z3.py'
    run = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, text=True, timeout=120)
    require(run.returncode == 0, 'T2619 replay failed\n' + run.stderr[-1200:])
    for line in run.stdout.splitlines():
        if not line.lstrip().startswith('{'):
            continue
        data = json.loads(line)
        if 'independent_direct_root_fixtures' not in data:
            continue
        observed = sorted((f['leaves'], f['root_candidates'], f['target_hits'], f['absent_root_hits'], f['paths_recovered']) for f in data['independent_direct_root_fixtures'])
        require(data.get('status') == 'passed' and data['z3_split_index_cases_unsat'] == 23, 'T2619 solver receipt')
        require(observed == [(8, 135135, 1, 0, 8), (9, 2027025, 1, 0, 9)], 'T2619 search receipt')
        return
    raise ValueError('missing T2619 receipt')


def sample():
    rows = []
    stock_bytes = rank_bytes = checked = 0
    with oqs.Signature('ML-DSA-44') as verifier:
        for key_index in range(16):
            with oqs.Signature('ML-DSA-44') as signer:
                pk = signer.generate_keypair()
                for index in range(64):
                    msg = hashlib.sha256(f'Sitoshi/hint-rank/{key_index}/{index}'.encode()).digest()
                    sig = signer.sign(msg)
                    relay = sig[:PREFIX] + rank_hint(read_stock_hint(sig))
                    require(253 <= len(relay) <= 65535, 'three-byte CompactSize domain')
                    frame = b'\xfd' + len(relay).to_bytes(2, 'little') + relay
                    length = int.from_bytes(frame[1:3], 'little')
                    require(frame[0] == 253 and length == len(frame) - 3, 'frame boundary')
                    body = frame[3:3 + length]
                    restored = body[:PREFIX] + stock_tail(unrank_hint(body[PREFIX:]))
                    require(restored == sig and verifier.verify(msg, restored, pk), 'stock signature round trip')
                    checked += 1
                    stock_bytes += 3 + len(sig)
                    rank_bytes += len(frame)
                    if checked in COUNTS:
                        rows.append({'signatures': checked, 'stock_B': stock_bytes, 'rank_B': rank_bytes, 'saved_B': stock_bytes - rank_bytes})
    require([row['stock_B'] for row in rows] == [38768, 155072, 620288, 2481152], 'T2627 stock framing')
    return rows


def check_manifest():
    folder = ROOT / 'specs/releases'
    listed = set()
    for line in (folder / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        digest, raw_name = line.split(None, 1)
        name = Path(raw_name.strip().lstrip('*')).name
        require(name not in listed and hashlib.sha256((folder / name).read_bytes()).hexdigest() == digest.lower(), 'manifest ' + name)
        listed.add(name)
    expected = {f'Sitoshi-PQ-BTC-v0.{i}.pdf' for i in range(1, 10)} | {f'Sitoshi-PQ-BTC-v1.{i}.pdf' for i in range(4)}
    require(listed == expected == {p.name for p in folder.glob('*.pdf')}, 'release inventory changed')
    require(hashlib.sha256((folder / 'Sitoshi-PQ-BTC-v1.3.pdf').read_bytes()).hexdigest() == '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8', 'v1.3 fingerprint')


def record(rows):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    old = draft.read_bytes()
    marker = '// release-mldsa44-hint-rank-bound-v1'
    if marker.encode() in old:
        return 'first passing receipt already archived'
    sizes = ', '.join(f"{r['rank_B']:,}" for r in rows)
    section = f'''\n\n{marker}
= How many bytes identify an ML-DSA-44 hint set?

The stock signature reserves 84 bytes for up to 80 hint positions across four polynomials. Order the subsets first by population, then by largest differing position. The resulting integer occupies at most {WIDTH} bytes. Even if the receiver knows the field length, all byte strings shorter than {WIDTH} bytes together are too few to distinguish the valid sets of positions. This bound assumes the hint decoder receives no information about the positions from the signature prefix or another payment. It describes the syntax and makes no claim about which hint sets a signer typically produces.

The RunPod check verified the interval split and its inverse in Z3, checked Pascal's recurrence over the parameter range, and tested both rank endpoints at every population. For 16, 64, 256 and 1,024 fresh signatures, the framed rank encoding used {sizes} bytes, respectively. All 1,024 decoded signatures matched the stock bytes and passed liboqs verification. The signature prefix and the three-byte CompactSize frame are included in every total.

Turn 2627 used a separate signature sample. At the same four batch sizes its stock frames used 38,768, 155,072, 620,288 and 2,481,152 bytes. Trimming used 38,521, 153,984, 615,901 and 2,463,467 bytes. Elias–Fano used 38,212, 152,791, 611,134 and 2,444,458 bytes. Median paired verifier CPU ratios were 1.01737 for trimming and 1.05776 for Elias–Fano relative to stock. The rank experiment measures transport bytes. A paired native timing comparison remains open. Bitcoin witness serialization and consensus pricing continue to use the stock signature.

The SIT-BIP-0002 wallet-tree replay reproduced all 23 unsatisfiable split-index checks and one matching root per fixture across 135,135 eight-leaf candidates and 2,027,025 nine-leaf candidates. The R6.5 veto remains open. The five current T-005 reports have zero peer confirmations, their timing references and production reachability remain unresolved, and the frozen verifier rows still await physical Linux arm64, Apple M and riscv64 receipts.
'''
    with tempfile.TemporaryDirectory(dir=draft.parent) as tmp:
        candidate = Path(tmp) / 'receipt.typ'
        # Keep the source beside the draft so Typst resolves relative imports identically.
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as source:
            sibling = Path(source.name)
        try:
            candidate.write_bytes(old + section.encode())
            shutil.copyfile(candidate, sibling)
            shutil.copymode(draft, sibling)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(sibling), str(Path(tmp) / 'preview.pdf')], cwd=ROOT, check=True, timeout=120)
            require(draft.read_bytes() == old, 'archival draft changed during preview')
            os.replace(sibling, draft)
        finally:
            sibling.unlink(missing_ok=True)
    return 'preview compiled and first passing receipt archived'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    check_manifest()
    check_bound()
    replay_tree()
    rows = sample()
    archive = record(rows) if args.record else 'verification only'
    print(json.dumps({'status': 'passed', 'public_version': 'v1.3', 'manifest_pdfs_verified': 13, 'rank_worst_B': WIDTH, 'stock_hint_B': 84, 'worst_framed_signature_B': 3 + PREFIX + WIDTH, 'hint_populations_checked': OMEGA + 1, 'T2619_z3_cases_replayed': 23, 'stock_signatures_reconstructed_and_verified': 1024, 'framed_bytes': rows, 'archive': archive, 'scope': 'Single-signature relay fields with explicit frame length. Fresh randomized signatures. Native rank-decoder CPU and physical verifier pricing remain open.'}))


if __name__ == '__main__':
    main()
