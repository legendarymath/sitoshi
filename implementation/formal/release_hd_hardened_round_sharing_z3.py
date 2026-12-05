"""Verify and count shared SHA-512 round work for hardened BIP-32 siblings."""
import argparse
import hashlib
import hmac
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from math import isqrt
from pathlib import Path

import z3
from sympy import integer_nthroot

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PREVIOUS = Path('implementation/formal/release_hd_shared_hardened_hmac_z3.py')
MASK = (1 << 64) - 1
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
PRIMES = [n for n in range(2, 410) if all(n % d for d in range(2, isqrt(n) + 1))]
IV = tuple(isqrt(p << 128) & MASK for p in PRIMES[:8])
K = tuple(int(integer_nthroot(p << 192, 3)[0]) & MASK for p in PRIMES)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def rotate(x, n):
    return (x >> n) | ((x << (64 - n)) & MASK)


def schedule(block):
    words = list(struct.unpack('>16Q', block))
    for j in range(16, 80):
        x, y = words[j - 15], words[j - 2]
        s0 = rotate(x, 1) ^ rotate(x, 8) ^ (x >> 7)
        s1 = rotate(y, 19) ^ rotate(y, 61) ^ (y >> 6)
        words.append((words[j - 16] + s0 + words[j - 7] + s1) & MASK)
    return words


def rounds(state, words, start, stop, counter):
    for j in range(start, stop):
        a, b, c, d, e, f, g, h = state
        upper = rotate(e, 14) ^ rotate(e, 18) ^ rotate(e, 41)
        lower = rotate(a, 28) ^ rotate(a, 34) ^ rotate(a, 39)
        t1 = h + upper + ((e & f) ^ (~e & g)) + K[j] + words[j]
        t2 = lower + ((a & b) ^ (a & c) ^ (b & c))
        state = ((t1 + t2) & MASK, a, b, c, (d + t1) & MASK, e, f, g)
        counter['rounds'] += 1
    return state


def finish(initial, state):
    return tuple((x + y) & MASK for x, y in zip(initial, state))


def compress(initial, block, counter):
    return finish(initial, rounds(initial, schedule(block), 0, 80, counter))


def tail(data):
    check(len(data) <= 111, 'expected a single final block after one HMAC pad block')
    return data + b'\x80' + bytes(111 - len(data)) + ((128 + len(data)) * 8).to_bytes(16, 'big')


def child_message(parent, index):
    check(0 <= index < 2**31, 'child index outside hardened range')
    return b'\x00' + parent + ((1 << 31) | index).to_bytes(4, 'big')


def verify_batch(parent, chain, indices):
    check(len(set(indices)) == len(indices), 'duplicate child index')
    pad_count = {'rounds': 0}
    padded_key = chain.ljust(128, b'\x00')
    inner, outer = [compress(IV, bytes(b ^ pad for b in padded_key), pad_count) for pad in (0x36, 0x5c)]
    ordinary, shared = {'rounds': 0}, {'rounds': 0}
    # W[4] contains the low 31 index bits at bit positions 24 through 54.
    base_words = schedule(tail(child_message(parent, 0)))
    base = rounds(inner, base_words, 0, 5, shared)
    transcript = hashlib.sha256()
    additions = 0
    for index in indices:
        message = child_message(parent, index)
        words = schedule(tail(message))
        delta = index << 24
        check(words[:4] == base_words[:4] and words[4] == base_words[4] + delta, 'index layout')
        state = list(base)
        for limb in (0, 4):
            state[limb] = (state[limb] + delta) & MASK
            additions += 1
        shared_inner = finish(inner, rounds(tuple(state), words, 5, 80, shared))
        ordinary_inner = finish(inner, rounds(inner, words, 0, 80, ordinary))
        check(shared_inner == ordinary_inner, 'inner digest mismatch')
        results = []
        for digest, counter in ((ordinary_inner, ordinary), (shared_inner, shared)):
            block = tail(struct.pack('>8Q', *digest))
            results.append(struct.pack('>8Q', *compress(outer, block, counter)))
        expected = hmac.digest(chain, message, 'sha512')
        check(results[0] == results[1] == expected, 'child HMAC mismatch')
        tweak = int.from_bytes(results[1][:32], 'big')
        scalar = (int.from_bytes(parent, 'big') + tweak) % ORDER
        check(tweak < ORDER and scalar != 0, 'invalid BIP-32 child in fixture')
        reference_scalar = (int.from_bytes(parent, 'big') + int.from_bytes(expected[:32], 'big')) % ORDER
        child = scalar.to_bytes(32, 'big') + results[1][32:]
        check(child == reference_scalar.to_bytes(32, 'big') + expected[32:], 'child key or chain code')
        transcript.update(index.to_bytes(4, 'big') + child)
    n = len(indices)
    check((pad_count['rounds'], ordinary['rounds'], shared['rounds'], additions) == (160, 160*n, 5 + 155*n, 2*n), 'round accounting')
    return {'children': n, 'common_pad_setup_rounds': pad_count['rounds'], 'ordinary_child_rounds': ordinary['rounds'], 'shared_child_rounds': shared['rounds'], 'rounds_saved': ordinary['rounds'] - shared['rounds'], 'index_injection_additions': additions, 'children_sha256': transcript.hexdigest()}


def prove():
    result = {}
    def query(name, expr, expected):
        solver = z3.Solver()
        solver.set(timeout=15000)
        solver.add(expr)
        answer = solver.check()
        check(answer == expected, f'{name} returned {answer}')
        result[name] = str(answer)
    bits = z3.BitVecVal
    key, idx = z3.BitVec('parent_key', 256), z3.BitVec('index', 31)
    def block(i):
        return z3.Concat(bits(0, 8), key, bits(1, 1), i, bits(128, 8), bits(0, 74*8), bits(1320, 128))
    def word(b, j):
        return z3.Extract(1023 - 64*j, 960 - 64*j, b)
    fixed, variable = block(bits(0, 31)), block(idx)
    delta = z3.ZeroExt(33, idx) << 24
    query('index_changes_only_input_word_four', z3.Or(*[word(fixed, j) != word(variable, j) for j in range(16) if j != 4]), z3.unsat)
    query('word_four_offset', word(variable, 4) != word(fixed, 4) + delta, z3.unsat)
    # u is T1 at index zero. v is T2. All three base limbs range over every 64-bit value.
    u, v, d = z3.BitVecs('base_t1 t2 d', 64)
    query('inject_after_fifth_round', z3.Or((u + delta) + v != (u + v) + delta, d + (u + delta) != (d + u) + delta), z3.unsat)
    query('omitting_e_injection_changes_state', d + u + delta != d + u, z3.sat)
    return result


def replay():
    # The earlier verifier can typeset its own appendix. Give it a private draft.
    with tempfile.TemporaryDirectory() as directory:
        checkout = Path(directory)
        for name in ('specs', 'implementation', 'benchmarks'):
            shutil.copytree(ROOT / name, checkout / name, ignore=shutil.ignore_patterns('__pycache__', 'target', '.venv'))
        run = subprocess.run([sys.executable, str(PREVIOUS)], cwd=checkout, stdout=subprocess.PIPE, text=True, check=True, timeout=600)
    decoder = json.JSONDecoder()
    for match in re.finditer(r'(?m)^\s*\{', run.stdout):
        try:
            receipt, _ = decoder.raw_decode(run.stdout[match.start():].lstrip())
        except ValueError:
            continue
        if isinstance(receipt, dict) and 'turn990_wire_bytes' in receipt:
            break
    else:
        raise ValueError('Turn 995 replay produced no recognizable receipt')
    check(receipt.get('status') == 'PASS', 'Turn 995 status')
    wire = receipt['turn990_wire_bytes']
    check(wire == {'39_spread': 49558, '40_spread': 50776, '41_spread': 51994, '44_adjacent': 49568, '45_adjacent': 50722, '46_adjacent': 51812}, 'LMS byte counts changed')
    scope = receipt['sitoshi_key_scope']
    check(scope['admitted_key_counts_for_distinct_digests'] == [16] and scope['atomic_ledger_transition'] == 'proved' and scope['cached_digest_control'] == 'passed', 'SIT-BIP-0002 key-scope replay')
    return {'lms_wire_bytes': wire, 'sitoshi_key_scope': scope}


def release_hashes():
    folder = ROOT / 'specs/releases'
    manifest = (folder / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines()
    hashes = {}
    for minor in range(1, 8):
        name = f'Sitoshi-PQ-BTC-v0.{minor}.pdf'
        digest = hashlib.sha256((folder / name).read_bytes()).hexdigest()
        records = [line for line in manifest if name in line]
        check(len(records) == 1 and re.search(r'(?i)\b' + digest + r'\b', records[0]), 'manifest mismatch for ' + name)
        hashes[name] = digest
    return hashes


def archive(row):
    title = '= Shared SHA-512 rounds for hardened BIP-32 siblings'
    section = f'''{title}

For children of one parent, the first 32 message bytes are identical. The child index first enters SHA-512 in the fifth 64-bit word. The verifier computes the first five rounds at the base hardened index, then adds the index offset to two working words before continuing each child. Z3 checked the word layout and both additions modulo $2^64$. Python HMAC independently reproduced every child key and chain code in the fixtures.

For {row['children']} children, the ordinary inner and outer final blocks executed {row['ordinary_child_rounds']:,} rounds. Sharing the prefix reduced that count to {row['shared_child_rounds']:,} rounds and required {row['index_injection_additions']} extra 64-bit additions. Both schedules also used {row['common_pad_setup_rounds']} rounds to prepare the parent’s two HMAC pads. These counts exclude message expansion and seed-to-parent derivation. A recovery circuit still needs to bind the derived key to the Bitcoin output. Proof bytes and verifier time remain open.

== Council decisions carried forward

SIT-BIP-0413 remains under review. In Turn 996 the R5 model bound hash type `0x42` to a named anchor outpoint and admitted a fee bump by its holder. Turn 998 separately exercised a fixed Taproot parent on Bitcoin Core 28. Two 281-vB packages reused the recipient signature and paid 2,000 and 8,000 sat. The node mined the latter. Independent review of R5 remains open.

SIT-BIP-0412 R5 also remains under review. Turn 999 found a six-coin minimum for choosing one exact whole rate from 2 through 10 sat/vB, using at most two confirmed sponsor inputs. The modeled challenges were 293 and 350 vB. The inventory covers alternative fee quotes for one challenge. It does not establish funding for simultaneous challenges.

For Falcon-padded-512, Turn 997 tested a 256-byte mutable polynomial workspace using an enrolled key and repeated reads of stable input. The measurement excludes the parser, sponge, stack frames and firmware. Physical peak signer RAM and signing leakage remain open.
'''
    original = DRAFT.read_bytes()
    addition = section.encode('utf-8')
    if title.encode() in original:
        check(addition in original, 'existing appendix differs')
        candidate = original
    else:
        candidate = original + b'\n\n' + addition
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as file:
        path = Path(file.name)
    try:
        path.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as temp:
            pdf = Path(temp) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)], cwd=ROOT, check=True, timeout=240)
            check(pdf.read_bytes()[:5] == b'%PDF-', 'draft PDF header')
        check(DRAFT.read_bytes() == original, 'draft changed during verification')
        if candidate != original:
            shutil.copymode(DRAFT, path)
            os.replace(path, DRAFT)
    finally:
        path.unlink(missing_ok=True)
    return hashlib.sha256(candidate).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    proofs = prove()
    rows = {}
    for family in range(3):
        seed = hashlib.sha512(f'Sitoshi public hardened-round fixture {family}'.encode()).digest()
        master = hmac.digest(b'Bitcoin seed', seed, 'sha512')
        check(0 < int.from_bytes(master[:32], 'big') < ORDER, 'invalid fixture parent')
        for n in (1, 16, 64):
            indices = [0] if n == 1 else [j * ((1 << 31) - 1) // (n - 1) for j in range(n)]
            rows[f'parent_{family}_n_{n}'] = verify_batch(master[:32], master[32:], indices)
    prior = replay()
    hashes = release_hashes()
    report = {'status': 'PASS', 'z3': proofs, 'fixtures': rows, 'repository_replay': prior, 'public_pdf_sha256': hashes, 'scope': 'SHA-512 round calls and additional index injections in child HMAC. No circuit constraints, serialized proof, latency or ownership-proof claim.'}
    if args.archive:
        report['archival_typst_sha256'] = archive(rows['parent_0_n_64'])
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
