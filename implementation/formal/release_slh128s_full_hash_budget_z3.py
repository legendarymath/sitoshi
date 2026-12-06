"""Prove the SHA-256 work envelope and independently replay pure SHA2-128s payments."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
METHOD = 'SLH_DSA_PURE_SHA2_128S'
PUBLISHED = 'a13db4e347aedf30a487bc180ec117407df5733371c7feb2a6686d872e473ef8'
MARKER = '// release-slh128s-full-hash-budget-v1'
N = 16


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def padded_blocks(size):
    return (size + 9 + 63) // 64


def fixed_budget():
    # Exactly one full public-seed prefix block. The pure empty-context prefix is 00 00.
    return {
        'public_seed_prefix': 1,
        'message_hash': padded_blocks(3 * N + 2 + 32),
        'mgf1_single_digest': padded_blocks(2 * N + 32 + 4),
        'fors_leaf_and_path': 14 * (1 + 12) * padded_blocks(22 + 2 * N),
        'fors_roots_compression': padded_blocks(22 + 14 * N),
        'seven_wots_public_keys': 7 * padded_blocks(22 + 35 * N),
        'seven_xmss_paths': 7 * 9 * padded_blocks(22 + 2 * N),
    }


def formal(fixed):
    digits = z3.IntVector('message_digit', 32)
    high, middle, low = z3.Ints('checksum_high checksum_middle checksum_low')
    checksum = z3.Sum([15 - d for d in digits])
    assumptions = [z3.And(d >= 0, d <= 15) for d in list(digits) + [high, middle, low]]
    assumptions.append(checksum == 256 * high + 16 * middle + low)
    steps = checksum + 45 - high - middle - low

    def check(name, constraints, expected):
        solver = z3.Solver()
        solver.set(timeout=8000)
        solver.add(*constraints)
        result = solver.check()
        require(result == expected, f'{name}: {result}, expected {expected}')
        return str(result)

    proofs = {
        'layer_outside_envelope': check('layer envelope', assumptions + [z3.Or(steps < 45, steps > 510)], z3.unsat),
        'minimum_layer': check('minimum layer', assumptions + [steps == 45], z3.sat),
        'maximum_layer': check('maximum layer', assumptions + [steps == 510], z3.sat),
    }
    layers = z3.IntVector('layer_steps', 7)
    bounds = [z3.And(s >= 45, s <= 510) for s in layers]
    total = fixed + z3.Sum(layers)
    proofs['full_count_outside_envelope'] = check('full envelope', bounds + [z3.Or(total < 639, total > 3894)], z3.unsat)
    return proofs


def address(layer, tree, kind, keypair, height_or_chain=0, index_or_step=0):
    return struct.pack('>BQ BIII', layer, tree, kind, keypair, height_or_chain, index_or_step)


class Replay:
    def __init__(self, pk):
        self.prefix = hashlib.sha256(pk[:N] + bytes(64 - N))
        self.blocks = 1
        self.pk = pk

    def digest(self, data):
        self.blocks += padded_blocks(len(data))
        return hashlib.sha256(data).digest()

    def tweak(self, addr, data):
        require(len(addr) == 22, 'compressed address length')
        state = self.prefix.copy()
        state.update(addr)
        state.update(data)
        self.blocks += padded_blocks(len(addr) + len(data))
        return state.digest()[:N]

    def path(self, node, position, siblings, layer, tree, kind, keypair):
        for height, sibling in enumerate(siblings, start=1):
            children = sibling + node if position & 1 else node + sibling
            position >>= 1
            node = self.tweak(address(layer, tree, kind, keypair, height, position), children)
        return node

    def verify(self, message, sig):
        require(len(message) == 32 and len(sig) == 7856 and len(self.pk) == 32, 'fixture framing')
        parts = iter(sig[i:i + N] for i in range(0, len(sig), N))
        randomizer = next(parts)
        inner = self.digest(randomizer + self.pk + bytes(2) + message)
        digest = self.digest(randomizer + self.pk[:N] + inner + bytes(4))[:30]
        forest = int.from_bytes(digest[:21], 'big')
        tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
        leaf = int.from_bytes(digest[28:], 'big') & 511
        roots = []
        for number in range(14):
            index = (number << 12) | ((forest >> (12 * (13 - number))) & 4095)
            node = self.tweak(address(0, tree, 3, leaf, 0, index), next(parts))
            roots.append(self.path(node, index, [next(parts) for _ in range(12)], 0, tree, 3, leaf))
        node = self.tweak(address(0, tree, 4, leaf), b''.join(roots))
        layer_counts = []
        for layer in range(7):
            digits = [d for byte in node for d in (byte >> 4, byte & 15)]
            checksum = sum(15 - d for d in digits)
            digits.extend((checksum >> 8, (checksum >> 4) & 15, checksum & 15))
            endpoints = []
            before = self.blocks
            for chain, start in enumerate(digits):
                value = next(parts)
                for step in range(start, 15):
                    value = self.tweak(address(layer, tree, 0, leaf, chain, step), value)
                endpoints.append(value)
            layer_counts.append(self.blocks - before)
            node = self.tweak(address(layer, tree, 1, leaf), b''.join(endpoints))
            node = self.path(node, leaf, [next(parts) for _ in range(9)], layer, tree, 2, 0)
            leaf, tree = tree & 511, tree >> 9
        require(next(parts, None) is None and tree == 0, 'signature or tree framing')
        return node, layer_counts


def panel(fixed):
    totals = []
    seen = set()
    transcript = hashlib.sha256()
    for i in range(32):
        message = hashlib.sha256(b'Sitoshi SLH full hash budget v1' + i.to_bytes(4, 'big')).digest()
        altered = bytes([message[0] ^ 1]) + message[1:]
        with oqs.Signature(METHOD) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(message)
            require(signer.verify(message, sig, pk), 'stock rejected payment')
            require(not signer.verify(altered, sig, pk), 'stock accepted altered payment')
        require(pk not in seen, 'repeated public key')
        seen.add(pk)
        for payload, expected in ((message, True), (altered, False)):
            replay = Replay(pk)
            root, counts = replay.verify(payload, sig)
            require((root == pk[N:]) == expected, 'independent root disagrees with stock')
            require(all(45 <= n <= 510 for n in counts), 'layer outside envelope')
            require(replay.blocks == fixed + sum(counts), 'hash accounting mismatch')
            require(639 <= replay.blocks <= 3894, 'full verification outside envelope')
            if expected:
                totals.append(replay.blocks)
                transcript.update(pk + message + sig)
    return {'independent_keys': len(seen), 'accepted': len(totals), 'altered_rejected': 32, 'accepted_compressions': totals, 'panel_sha256': transcript.hexdigest()}


def archive(result):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    release = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.8.pdf'
    require(hashlib.sha256(release.read_bytes()).hexdigest() == PUBLISHED, 'published v0.8 checksum')
    original = draft.read_bytes()
    if MARKER.encode() in original:
        return 'first verified panel already recorded'
    sample = result['panel']
    counts = sample['accepted_compressions']
    section = f'''\n\n{MARKER}
= SHA-256 work in a complete SLH-DSA payment verification

For pure SLH-DSA-SHA2-128s over a 32-byte payment digest and an empty context, a verifier that prepares the public-seed state once spends 324 fixed SHA-256 compressions. The seven WOTS+ layers account for the remaining work. Each layer reads 32 message digits and three checksum digits in base 16. The checksum restricts verification to 45–510 chain steps per layer. Each step adds one compression. The resulting full-verification upper bound is 3,894 compressions. Both layer endpoints are attainable for a layer message. Simultaneous attainment across seven linked layers remains unestablished.

An independent decoder reconstructed all {sample['accepted']} public roots and rejected all {sample['altered_rejected']} altered payments. Valid signatures in the first panel used {min(counts)}–{max(counts)} compressions. The count includes message hashing, FORS, WOTS+ and all authentication paths. It measures SHA-256 work in this implementation. The SIT-BIP-0002 R6.5 mixed-block check retains its own CPU calibration.

Turn 1611 measured an eight-lane to scalar full-verification CPU-time ratio of 0.978608 over 64 independently keyed payments. Turn 1613 measured a paired to single FORS full-verification CPU-time ratio of 1.00742 over 24 payments. Each ratio compares the implementations in its own pinned x86 replay.
'''
    updated = original + section.encode('utf-8')
    with tempfile.TemporaryDirectory() as out:
        with tempfile.NamedTemporaryFile(dir=draft.parent, prefix='.slh-hash-budget-', suffix='.typ', delete=False) as f:
            staged = Path(f.name)
        try:
            staged.write_bytes(updated)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(out) / 'private.pdf')], cwd=ROOT, check=True, timeout=60)
            require(draft.read_bytes() == original, 'archival draft changed during typesetting')
            shutil.copymode(draft, staged)
            os.replace(staged, draft)
        finally:
            staged.unlink(missing_ok=True)
    return 'first verified panel privately typeset and recorded'


def main():
    fixed = fixed_budget()
    require(sum(fixed.values()) == 324 and padded_blocks(22 + N) == 1, 'fixed ledger')
    result = {'z3': z3.get_version_string(), 'method': METHOD, 'fixed_compressions': fixed, 'proofs': formal(sum(fixed.values())), 'panel': panel(sum(fixed.values()))}
    original = ROOT / 'implementation/formal/release_r65_mixed_row_work_bound_z3.py'
    subprocess.run([sys.executable, str(original)], cwd=ROOT, check=True, timeout=55)
    result['r65_mixed_row_replay'] = 'passed'
    result['archive'] = archive(result)
    result.update(status='PASS', full_upper_bound=3894, native_timing_measured=False, public_release=False)
    print(json.dumps(result), flush=True)


if __name__ == '__main__':
    main()
