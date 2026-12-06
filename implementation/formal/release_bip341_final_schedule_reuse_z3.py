"""Check final SHA-256 schedule reuse for BIP-341 default script-path spends.

Run from any directory. --archive also validates a staged Typst draft before
installing it. This verifier uses deterministic fixtures and measures work counts.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.2.pdf'
DATA = ROOT / 'benchmarks/pq_batch_tapsighash_prefix_state.json'
PDF_SHA = '36bc8ea020a31376dfedcd37ecee1ec1f66e754369ef3c77696ecf5c2d3de158'
DATA_SHA = 'c49c1cf803e611da79bde177bc160d4bae150bf1040d1e464ee27713022f99fd'
MASK = 0xffffffff
IV = (0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19)
K = tuple(int(word, 16) for word in '''428a2f98 71374491 b5c0fbcf e9b5dba5 3956c25b 59f111f1 923f82a4 ab1c5ed5
 d807aa98 12835b01 243185be 550c7dc3 72be5d74 80deb1fe 9bdc06a7 c19bf174
 e49b69c1 efbe4786 0fc19dc6 240ca1cc 2de92c6f 4a7484aa 5cb0a9dc 76f988da
 983e5152 a831c66d b00327c8 bf597fc7 c6e00bf3 d5a79147 06ca6351 14292967
 27b70a85 2e1b2138 4d2c6dfc 53380d13 650a7354 766a0abb 81c2c92e 92722c85
 a2bfe8a1 a81a664b c24b8b70 c76c51a3 d192e819 d6990624 f40e3585 106aa070
 19a4c116 1e376c08 2748774c 34b0bcb5 391c0cb3 4ed8aa4a 5b9cca4f 682e6ff3
 748f82ee 78a5636f 84c87814 8cc70208 90befffa a4506ceb bef9a3f7 c67178f2'''.split())


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def rotr(value, amount):
    return ((value >> amount) | (value << (32 - amount))) & MASK


def expand(block):
    words = list(struct.unpack('>16I', block))
    for i in range(16, 64):
        x, y = words[i - 15], words[i - 2]
        s0 = rotr(x, 7) ^ rotr(x, 18) ^ (x >> 3)
        s1 = rotr(y, 17) ^ rotr(y, 19) ^ (y >> 10)
        words.append((words[i - 16] + s0 + words[i - 7] + s1) & MASK)
    return words


def compress(state, schedule):
    a, b, c, d, e, f, g, h = state
    for k, word in zip(K, schedule, strict=True):
        choose = (e & f) ^ (~e & g)
        majority = (a & b) ^ (a & c) ^ (b & c)
        t1 = h + (rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)) + choose + k + word
        t2 = (rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)) + majority
        a, b, c, d, e, f, g, h = (t1 + t2) & MASK, a, b, c, (d + t1) & MASK, e, f, g
    return tuple((old + new) & MASK for old, new in zip(state, (a, b, c, d, e, f, g, h)))


def le32(n):
    return struct.pack('<I', n)


def le64(n):
    return struct.pack('<Q', n)


def common_prefix(n):
    prevouts, amounts, scripts, sequences, outputs = (bytearray() for _ in range(5))
    for i in range(n):
        key = sha(b'payment' + le32(i))
        script = b'\x22\x52\x20' + key  # CompactSize and 34-byte scriptPubKey
        prevouts.extend(sha(b'prevout' + le32(i)) + le32(i))
        amounts.extend(le64(10000 + i))
        scripts.extend(script)
        sequences.extend(le32(0xfffffffd))
        outputs.extend(le64(9000 + i) + script)
    hashes = b''.join(sha(field) for field in (prevouts, amounts, scripts, sequences, outputs))
    # Epoch, SIGHASH_DEFAULT, nVersion, nLockTime, five hashes, spend_type=2.
    return b'\x00\x00' + le32(2) + le32(0) + hashes + b'\x02'


TAG = sha(b'TapSighash') * 2
TAG_STATE = compress(IV, expand(TAG))
LEAF_TAG = sha(b'TapLeaf') * 2
LEAF = sha(LEAF_TAG + b'\xc0\x01\x51')
OTHER_LEAF = sha(LEAF_TAG + b'\xc0\x01\x52')
NO_SEPARATOR = 0xffffffff


def check_panel(name, fields):
    prefix = common_prefix(len(fields))
    require(len(prefix) == 171, 'common prefix length')
    expansions = compressions = 0

    def counted_expand(block):
        nonlocal expansions
        expansions += 1
        return expand(block)

    def counted_compress(state, schedule):
        nonlocal compressions
        compressions += 1
        return compress(state, schedule)

    start = TAG_STATE
    for offset in (0, 64):
        start = counted_compress(start, counted_expand(prefix[offset:offset + 64]))
    cached_block = cached_schedule = None
    tail_keys = []
    distinct_digests = set()
    for index, (leaf, position) in enumerate(fields):
        extension = leaf + b'\x00' + le32(position)
        msg = prefix + le32(index) + extension
        size = len(TAG) + len(msg)
        padding = b'\x80' + bytes((55 - size) % 64) + struct.pack('>Q', 8 * size)
        pending = msg[128:] + padding
        require(len(msg) == 212 and len(pending) == 128, 'padded message layout')
        state = counted_compress(start, counted_expand(pending[:64]))
        final_block = pending[64:]
        tail_keys.append((leaf[17:], position))
        require(final_block == leaf[17:] + b'\x00' + le32(position) + padding, 'tail split')
        if cached_block != final_block:
            cached_schedule = counted_expand(final_block)
            cached_block = final_block
        state = counted_compress(state, cached_schedule)
        digest = struct.pack('>8I', *state)
        require(digest == sha(TAG + msg), f'{name} digest {index}')
        distinct_digests.add(digest)
    n = len(fields)
    runs = 1 + sum(a != b for a, b in zip(tail_keys, tail_keys[1:]))
    require(len(distinct_digests) == n, 'fixture digest count')
    require(compressions == 2 + 2 * n and expansions == 2 + n + runs, 'work counts')
    return dict(panel=name, inputs=n, runs=runs, compressions=compressions,
                prefix_only_expansions=compressions, cached_expansions=expansions)


def prove_cache_rule():
    # Model SHA expansion and compression as total functions. The cache invariant
    # is that the stored schedule was expanded from the stored exact block.
    block_t, sched_t, state_t = z3.BitVecSort(512), z3.DeclareSort('Schedule'), z3.BitVecSort(256)
    expand_fn = z3.Function('expand', block_t, sched_t)
    step = z3.Function('compress', state_t, sched_t, state_t)
    leaf_a, leaf_b = z3.BitVecs('leaf_a leaf_b', 256)
    sep_a, sep_b = z3.BitVecs('wire_sep_a wire_sep_b', 32)
    state = z3.Const('current_input_state', state_t)
    pad = int.from_bytes(b'\x80' + bytes(35) + struct.pack('>Q', 276 * 8), 'big')

    def block(leaf, sep):
        return z3.Concat(z3.Extract(119, 0, leaf), z3.BitVecVal(0, 8), sep, z3.BitVecVal(pad, 352))

    old, new = block(leaf_a, sep_a), block(leaf_b, sep_b)
    valid = z3.Bool('cache_valid')
    hit = z3.And(valid, old == new)
    used = z3.If(hit, expand_fn(old), expand_fn(new))
    checks = {}
    for label, violation, expected in (
        ('exact_cache_changes_state', step(state, used) != step(state, expand_fn(new)), z3.unsat),
        ('tail_key_disagrees_with_block', (old == new) != z3.And(z3.Extract(119, 0, leaf_a) == z3.Extract(119, 0, leaf_b), sep_a == sep_b), z3.unsat),
        ('omitting_separator_can_change_state', z3.And(leaf_a == leaf_b, sep_a != sep_b, step(state, expand_fn(old)) != step(state, expand_fn(new))), z3.sat),
    ):
        solver = z3.Solver()
        solver.add(violation)
        result = solver.check()
        require(result == expected, label)
        checks[label] = str(result)
    return checks


MARK = '// Release evidence: BIP341 final SHA-256 schedule reuse, revision 1'
SECTION = '''// Release evidence: BIP341 final SHA-256 schedule reuse, revision 1
== SHA-256 work in a batch of script-path payments

For the BIP-341 default hash type with a tapscript extension and no annex, each input commits to its own index. After the precomputed TapSighash tag block, the message has 212 bytes. The first 171 bytes are common within the transaction. Sharing the first two compression results leaves two compression calls per input. Each call still uses the chaining state for that input.

The last padded block contains the final 15 bytes of the tapleaf hash, the key version, the four-byte code-separator position and SHA-256 padding. A verifier can compare that block with the preceding input's final block and reuse its 64-word message schedule on an exact match. For 16 consecutive matching tails, this takes 19 schedule expansions and 34 compression calls. For 64 it takes 67 expansions and 130 compression calls. Alternating different tails saves zero expansions with this one-entry cache. These counts exclude the tag midstate and the five transaction component hashes.

Turn 2165 measured the earlier prefix-sharing implementation at 0.5991 times baseline digest CPU time for 16 inputs on the Core pod. The additional final-block optimization has an executable digest-equivalence check and an operation count. Its native CPU cost remains unmeasured.
'''


def archive_section():
    original = DRAFT.read_bytes()
    normalized = original.decode('utf-8').replace('\r\n', '\n')
    if MARK in normalized:
        require(normalized.count(MARK) == 1 and SECTION in normalized, 'existing archive section differs')
        return 'already present'
    newline = '\r\n' if b'\r\n' in original else '\n'
    addition = ('\n\n' + SECTION).replace('\n', newline).encode()
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        staged = Path(f.name)
    try:
        staged.write_bytes(original + addition)
        shutil.copymode(DRAFT, staged)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(tmp) / 'check.pdf')], cwd=ROOT, check=True)
        require(DRAFT.read_bytes() == original, 'draft changed during staging')
        os.replace(staged, DRAFT)
    finally:
        staged.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(sha(PDF.read_bytes()).hex() == PDF_SHA, 'published v1.2 hash')
    raw = DATA.read_bytes()
    require(sha(raw).hex() == DATA_SHA, 'Turn 2165 raw benchmark hash')
    json.loads(raw)
    checks = prove_cache_rule()
    rows = []
    for n in (1, 16, 64):
        rows.append(check_panel('one leaf', [(LEAF, NO_SEPARATOR)] * n))
    rows.append(check_panel('alternating leaves', [(LEAF if i % 2 else OTHER_LEAF, NO_SEPARATOR) for i in range(16)]))
    rows.append(check_panel('separator changes and returns', [(LEAF, p) for p in (0, 0, 1, 1, NO_SEPARATOR, 0)]))
    # Synthetic hash fields with equal final 15 bytes exercise exactly which
    # bytes may differ. No claim of finding TapLeaf hash preimages is needed.
    synthetic = bytes([LEAF[0] ^ 1]) + LEAF[1:]
    rows.append(check_panel('different full fields with the same tail', [(LEAF, 0), (synthetic, 0)]))
    require([r['cached_expansions'] for r in rows] == [4, 19, 67, 34, 12, 5], 'panel controls')
    archive = archive_section() if args.archive else 'check only'
    print(json.dumps(dict(status='PASS', z3=checks, panels=rows, archive=archive,
                          benchmark_sha256=DATA_SHA, public_v12_sha256=PDF_SHA,
                          native_retiming=False), sort_keys=True))


if __name__ == '__main__':
    main()
