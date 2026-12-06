"""Verify a transaction-scoped two-block TapSighash cache and update the archive."""
import hashlib
import json
import os
import subprocess
import tempfile
import urllib.request
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
TYPES = (0, 1, 2, 3, 0x81, 0x82, 0x83)
TAG = hashlib.sha256(b'TapSighash').digest() * 2
TAG_STATE = hashlib.sha256(TAG)
CORE_URL = 'https://raw.githubusercontent.com/bitcoin/bitcoin/v27.1/src/test/data/bip341_wallet_vectors.json'
PUBLIC_HASH = '36bc8ea020a31376dfedcd37ecee1ec1f66e754369ef3c77696ecf5c2d3de158'
PREFIX_RECEIPT = 'c49c1cf803e611da79bde177bc160d4bae150bf1040d1e464ee27713022f99fd'


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def formal():
    ht, other, spend = z3.BitVecs('ht other spend', 8)
    version, locktime = z3.BitVecs('version locktime', 32)
    prev, amounts, scripts, seq, outputs = z3.BitVecs('prev amounts scripts seq outputs', 256)
    epoch = z3.BitVecVal(0, 8)

    def through_sequences(t):
        return z3.Concat(epoch, t, version, locktime, prev, amounts, scripts, seq)

    def first_two_blocks(bits):
        return z3.Extract(bits.size() - 1, bits.size() - 1024, bits)

    def saved(t):
        return z3.Concat(epoch, t, version, locktime, prev, amounts, scripts, z3.Extract(255, 80, seq))

    full = z3.Concat(through_sequences(ht), outputs, spend)
    short = z3.Concat(through_sequences(ht), spend)
    wire_prefix = z3.If(z3.ULE(ht, 1), first_two_blocks(full), first_two_blocks(short))
    acp = (ht & 128) != 0
    mode = ht & 3
    prefix_length = 11 + z3.If(acp, 0, 128) + z3.If(z3.ULE(mode, 1), 32, 0)
    valid = z3.Or(*[ht == val for val in TYPES])
    obligations = {
        'saved_bytes_differ_from_serialized_prefix': [z3.ULE(ht, 3), saved(ht) != wire_prefix],
        'distinct_cached_types_have_identical_prefix_bytes': [z3.ULE(ht, 3), z3.ULE(other, 3), ht != other, saved(ht) == saved(other)],
        'wrong_number_of_complete_common_blocks': [valid, prefix_length / 64 != z3.If(acp, 0, 2)],
    }
    results = {}
    for name, terms in obligations.items():
        solver = z3.Solver()
        solver.add(*terms)
        result = solver.check()
        require(result == z3.unsat, f'{name}: {result}')
        results[name] = str(result)
    return results


class TransactionCache:
    """Each instance owns one immutable transaction's common 126 bytes after epoch/type."""
    def __init__(self, common):
        require(len(common) == 126, 'transaction prefix size')
        self.common = bytes(common)
        self.states = {}
        self.hits = 0

    def digest(self, msg):
        require(len(msg) >= 2 and msg[0] == 0 and msg[1] in TYPES, 'unsupported message header')
        ht = msg[1]
        if ht & 128:
            state = TAG_STATE.copy()
            state.update(msg)
            return state.digest()
        require(len(msg) >= 139 and msg[2:128] == self.common, 'message belongs to a different transaction context')
        if ht not in self.states:
            state = TAG_STATE.copy()
            state.update(bytes((0, ht)) + self.common)
            self.states[ht] = state
        else:
            self.hits += 1
        state = self.states[ht].copy()
        state.update(msg[128:])
        return state.digest()


def core_vectors():
    local = os.environ.get('BIP341_WALLET_VECTORS')
    if local:
        raw = Path(local).read_bytes()
    else:
        with urllib.request.urlopen(CORE_URL, timeout=30) as response:
            raw = response.read()
    digest = hashlib.sha256(raw).hexdigest()
    require(digest.startswith('403e19fb81dd1f31'), 'Core vector fingerprint differs from Turn 2168')
    checked = 0
    types = set()
    for group in json.loads(raw)['keyPathSpending']:
        rows = [item['intermediary'] for item in group['inputSpending']]
        messages = [bytes.fromhex(row['sigMsg']) for row in rows]
        common = next(msg[2:128] for msg in messages if not msg[1] & 128)
        cache = TransactionCache(common)
        for row, msg in zip(rows, messages):
            expected = bytes.fromhex(row['sigHash'])
            require(hashlib.sha256(TAG + msg).digest() == expected, 'Core vector reference digest')
            require(cache.digest(msg) == expected, 'cached Core vector digest')
            types.add(msg[1])
            checked += 1
    require(checked == 7 and types == set(TYPES), 'Core hash-type coverage')
    return {'matched': checked, 'file_sha256': digest}


def mixed_panel(tx_id):
    def field(name):
        return hashlib.sha256(f'{tx_id}/{name}'.encode()).digest()

    header = (2).to_bytes(4, 'little') + tx_id.to_bytes(4, 'little')
    input_hashes = b''.join(field(key) for key in ('outpoints', 'amounts', 'scriptpubkeys', 'sequences'))
    common = (header + input_hashes)[:126]
    outputs = field('outputs')
    classes = [(ht, spend) for ht in TYPES for spend in range(4)]
    if tx_id % 2:
        classes.reverse()
    cache = TransactionCache(common)
    for index, (ht, spend) in enumerate(classes):
        msg = bytes((0, ht)) + header
        if not ht & 128:
            msg += input_hashes
        if ht & 3 in (0, 1):
            msg += outputs
        msg += bytes((spend,))
        if ht & 128:
            outpoint = field('outpoint') + index.to_bytes(4, 'little')
            script = b'\x22\x51\x20' + field(f'key/{index}')
            msg += outpoint + (1000 + index).to_bytes(8, 'little') + script + bytes.fromhex('fdffffff')
        else:
            msg += index.to_bytes(4, 'little')
        if spend & 1:
            msg += field(f'annex/{index}')
        if ht & 3 == 3:
            msg += field(f'single/{index}')
        if spend >> 1:
            msg += field(f'leaf/{index}') + b'\x00' + (index + tx_id).to_bytes(4, 'little')
        require(cache.digest(msg) == hashlib.sha256(TAG + msg).digest(), f'mixed digest {tx_id}/{index}')
    require(set(cache.states) == {0, 1, 2, 3} and cache.hits == 12, 'cold-cache accounting')
    return {'inputs': len(classes), 'states_built': len(cache.states), 'two_block_hits': cache.hits, 'compressions_saved': 2 * cache.hits}


ARCHIVE = '''= Mixed-input TapSighash verification and wallet measurements

A SIT-BIP-0002 verifier may share the first 128 message bytes after the TapSighash tag within one immutable transaction. For each non-ANYONECANPAY hash type, those bytes contain the epoch, hash type, version, locktime, three complete transaction hashes and the first 22 bytes of the sequence hash. The verifier resumes at byte 128 and consumes the complete remaining message for each input. ANYONECANPAY takes the ordinary tagged-hash path. Discard the cache when its transaction or spent-output context changes.

RT-SPX matched 37,131 reference digests with a cache keyed by hash type and spend type. The earlier boundary at byte 128 lets all four spend types share one chaining value per non-ANYONECANPAY hash type. The release check matched all seven Bitcoin Core v27.1 key-path vectors and all 28 hash-type and spend-type combinations in each of two synthetic transactions. Each cold mixed batch built four states and reused them 12 times, saving 24 SHA-256 compression calls. The four chaining values occupy 128 bytes before hash-context and container overhead. These operation counts supply no end-to-end timing estimate.

For ML-DSA-44, W8 measured a 328,768-byte prepared-key payload at a 16-record cap. Its 32-input witness rebuilt 16 keys at that cap and used 0.740524 times the cacheless CPU time. The nine-key cycle at an eight-record cap rebuilt on all 36 inputs and measured 0.997893 times the cacheless CPU time. The cap is a verifier implementation choice.

For SLH-DSA-SHA2-128s, Turn 2174 verified 32 complete experimental signatures on a pinned host CPU. All 16 cached and uncached pairs were byte-identical. On the second key, the 1,024-byte public cache reduced median signing time from 138.17553 to 120.57690 ms. The median paired saving was 17.56306 ms and setup plus import was repaid in two payments under that timing model. Device RAM, flash I/O and physical leakage remain unmeasured.
'''


def update_archive():
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    newline = '\r\n' if b'\r\n' in original else '\n'
    section = ARCHIVE.replace('\n', newline).encode()
    marker = section.splitlines()[0]
    if marker in original:
        require(original.count(marker) == 1 and section in original, 'existing archive section differs')
        return 'already present'
    candidate = original + (newline * 2).encode() + section
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as handle:
        staged = Path(handle.name)
        handle.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as directory:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(directory) / 'draft.pdf')], cwd=ROOT, check=True)
        require(draft.read_bytes() == original, 'draft changed during verification')
        os.chmod(staged, draft.stat().st_mode & 0o777)
        os.replace(staged, draft)
        return 'updated'
    finally:
        staged.unlink(missing_ok=True)


def main():
    receipts = {'specs/releases/Sitoshi-PQ-BTC-v1.2.pdf': PUBLIC_HASH, 'benchmarks/pq_batch_tapsighash_prefix_state.json': PREFIX_RECEIPT}
    for name, expected in receipts.items():
        require(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == expected, f'receipt changed: {name}')
    proofs = formal()
    vectors = core_vectors()
    panels = [mixed_panel(key) for key in (1, 2)]
    archive = update_archive()
    print(json.dumps({'status': 'PASS', 'proofs': proofs, 'core_vectors': vectors, 'mixed_transactions': panels, 'archive': archive, 'receipt_sha256': receipts, 'timing_measured': False}, sort_keys=True))


if __name__ == '__main__':
    main()
