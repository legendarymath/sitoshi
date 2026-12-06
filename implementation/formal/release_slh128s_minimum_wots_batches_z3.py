from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
PUBLIC_HASH = 'a13db4e347aedf30a487bc180ec117407df5733371c7feb2a6686d872e473ef8'
MARKER = '// release-editor: slh128s-minimum-wots-batches-v1'
ALG = 'SLH_DSA_PURE_SHA2_128S'
WIDTH = 8
N = 16


def require(ok, message):
    if not ok:
        raise ValueError(message)


def disprove(name, assumptions, violation):
    solver = z3.Solver()
    solver.set(timeout=5000)
    solver.add(*assumptions)
    require(solver.check() == z3.sat, name + ' has empty premises')
    solver.add(violation)
    result = solver.check()
    require(result == z3.unsat, f'{name}: {result}')
    return str(result)


def formal():
    steps, longest, t = z3.Ints('steps longest t')
    ceiling = (steps + WIDTH - 1) / WIDTH
    optimum = z3.If(longest > ceiling, longest, ceiling)
    inputs = [longest >= 0, steps >= longest]
    result = {}
    result['capacity_at_bound'] = disprove('capacity', inputs,
        z3.Or(steps > WIDTH * optimum, longest > optimum))
    result['shorter_schedule'] = disprove('shorter', inputs + [t >= 0, t < optimum],
        z3.And(steps <= WIDTH * t, longest <= t))
    # A chain occupies a contiguous interval in a lane-major rectangle.
    # At a lane boundary it splits into the end of one lane and the start
    # of the next. Those pieces must occupy distinct rounds.
    c, length, r = z3.Ints('column length round')
    piece = z3.If(length <= t - c, length, t - c)
    tail = length - piece
    domain = [t > 0, c >= 0, c < t, length >= 0, length <= t]
    result['split_fits'] = disprove('fit', domain,
        z3.Or(piece < 0, tail < 0, c + piece > t, tail > c, piece + tail != length))
    result['same_chain_twice_in_round'] = disprove('overlap', domain,
        z3.And(r >= c, r < c + piece, r >= 0, r < tail))
    return result


def plan(lengths):
    total = sum(lengths)
    rounds = max(max(lengths, default=0), (total + WIDTH - 1) // WIDTH)
    schedule = [[] for _ in range(rounds)]
    cursor = 0
    for chain, length in enumerate(lengths):
        for slot in range(cursor, cursor + length):
            lane, tick = divmod(slot, rounds)
            require(lane < WIDTH, 'lane overflow')
            schedule[tick].append(chain)
        cursor += length
    for jobs in schedule:
        require(len(set(jobs)) == len(jobs) <= WIDTH, 'invalid round')
    return schedule


def digits(root):
    data = [x for byte in root for x in (byte >> 4, byte & 15)]
    require(len(data) == 32, 'WOTS message length')
    checksum = sum(15 - x for x in data)
    return data + [(checksum >> shift) & 15 for shift in (8, 4, 0)]


def grouped_cost(lengths):
    return sum(sorted(lengths, reverse=True)[::WIDTH])


def address(layer, tree, kind, keypair, field, index):
    return (bytes([layer]) + tree.to_bytes(8, 'big') + bytes([kind]) +
            keypair.to_bytes(4, 'big') + field.to_bytes(4, 'big') + index.to_bytes(4, 'big'))


class Hashes:
    def __init__(self, seed):
        self.prefix = hashlib.sha256(seed + bytes(64 - N))

    def h(self, layer, tree, kind, keypair, field, index, data):
        ctx = self.prefix.copy()
        ctx.update(address(layer, tree, kind, keypair, field, index))
        ctx.update(data)
        return ctx.digest()[:N]


def ascend(h, layer, tree, kind, keypair, idx, node, path):
    for height, sibling in enumerate(path, 1):
        pair = sibling + node if idx & 1 else node + sibling
        idx >>= 1
        node = h(layer, tree, kind, keypair, height, idx, pair)
    return node


def reconstruct(pk, msg, sig):
    require(len(pk) == 32 and len(sig) == 7856, 'unexpected parameter set')
    seed = pk[:N]
    h = Hashes(seed).h
    randomizer = sig[:N]
    # Pure FIPS 205 external signing interface with an empty context.
    digest = hashlib.sha256(randomizer + pk + bytes(2) + msg).digest()
    mgf_seed = randomizer + seed + digest
    expanded = hashlib.sha256(mgf_seed + bytes(4)).digest()[:30]
    md = int.from_bytes(expanded[:21], 'big')
    tree = int.from_bytes(expanded[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(expanded[28:], 'big') & 511
    pos = N

    def take(count):
        nonlocal pos
        end = pos + N * count
        require(end <= len(sig), 'truncated signature')
        parts = [sig[i:i + N] for i in range(pos, end, N)]
        pos = end
        return parts

    fors = []
    for i in range(14):
        idx = (i << 12) | ((md >> (12 * (13 - i))) & 4095)
        node = h(0, tree, 3, leaf, 0, idx, take(1)[0])
        fors.append(ascend(h, 0, tree, 3, leaf, idx, node, take(12)))
    root = h(0, tree, 4, leaf, 0, 0, b''.join(fors))
    counts = []
    for layer in range(7):
        starts = digits(root)
        lengths = [15 - start for start in starts]
        original = take(35)
        state = original.copy()
        next_step = starts.copy()
        schedule = plan(lengths)
        # Execute in chronological order. A chain that wraps to another
        # lane must continue from its current state and hash address.
        for jobs in schedule:
            for chain in jobs:
                state[chain] = h(layer, tree, 0, leaf, chain, next_step[chain], state[chain])
                next_step[chain] += 1
        require(next_step == [15] * 35, 'unfinished chain')
        for chain, node in enumerate(original):
            for step in range(starts[chain], 15):
                node = h(layer, tree, 0, leaf, chain, step, node)
            require(node == state[chain], 'scheduled WOTS endpoint differs')
        grouped = grouped_cost(lengths)
        require(len(schedule) <= grouped, 'schedule exceeds grouped cost')
        counts.append((sum(lengths), grouped, len(schedule)))
        node = h(layer, tree, 1, leaf, 0, 0, b''.join(state))
        root = ascend(h, layer, tree, 2, 0, leaf, node, take(9))
        leaf, tree = tree & 511, tree >> 9
    require(pos == len(sig) and tree == 0, 'incomplete traversal')
    return root, counts


def panel():
    require(ALG in oqs.get_enabled_sig_mechanisms(), 'required pure FIPS 205 mechanism missing')
    records = []
    keys = set()
    fingerprint = hashlib.sha256()
    for i in range(16):
        msg = hashlib.sha256(b'Sitoshi/WOTS-batch-release/v1' + bytes([i])).digest()
        with oqs.Signature(ALG) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
            require(signer.verify(msg, sig, pk), 'stock rejection')
            root, counts = reconstruct(pk, msg, sig)
            require(root == pk[N:], 'public root differs')
            if i == 0:
                changed = bytes([msg[0] ^ 1]) + msg[1:]
                altered_root, _ = reconstruct(pk, changed, sig)
                require(altered_root != pk[N:] and not signer.verify(changed, sig, pk),
                        'altered payment accepted')
        keys.add(bytes(pk))
        fingerprint.update(pk + msg + sig)
        records.extend(counts)
    require(len(keys) == 16 and len(records) == 112, 'panel scope')
    return {'independent_keys': len(keys), 'layers': len(records), 'panel_sha256': fingerprint.hexdigest(),
            'scalar_chain_steps': sum(x[0] for x in records), 'length_grouped_batches': sum(x[1] for x in records),
            'minimum_batches': sum(x[2] for x in records), 'strictly_improved_layers': sum(x[2] < x[1] for x in records)}


def archive(measured):
    public = RELEASES / 'Sitoshi-PQ-BTC-v0.8.pdf'
    require(hashlib.sha256(public.read_bytes()).hexdigest() == PUBLIC_HASH, 'v0.8 digest mismatch')
    manifest = (RELEASES / 'SHA256SUMS.txt').read_text(encoding='utf-8')
    require(any(PUBLIC_HASH in line and public.name in line for line in manifest.splitlines()), 'manifest mismatch')
    original = DRAFT.read_bytes()
    if MARKER.encode() in original:
        return 'first verified panel already archived'
    entry = f'''\n\n{MARKER}
== Eight-lane verification of independent SLH-DSA payments

Turn 1607 measured a median paired verification-time ratio of 0.634801531 for length-grouped versus ordered AVX2 on one x86 host with 32 independent keys. Both paths checked complete signatures.

A separate replay checked {measured['independent_keys']} independently keyed 32-byte payment digests with stock liboqs. Across {measured['layers']} hypertree layers, length grouping needed {measured['length_grouped_batches']} eight-lane WOTS+ batches. Allowing unfinished chains to move between lanes needed {measured['minimum_batches']} batches for the same {measured['scalar_chain_steps']} chain steps. Every scheduled chain endpoint matched scalar reconstruction and every final root matched its public key.

Within one layer, the longest remaining chain and total steps divided by eight (rounded up) each bound the round count from below. Packing the chains across eight lanes attains the larger bound when states can move between lanes at round boundaries. The count covers WOTS+ chain hashes. Native state movement, address preparation and end-to-end verification time for this schedule still require measurement. The experiment uses stock signature bytes and assigns no consensus discount.

First verified panel SHA-256: #raw("{measured['panel_sha256']}").
'''
    staged = None
    try:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.wots-batches-', suffix='.typ', delete=False) as f:
            staged = Path(f.name)
            f.write(original + entry.encode('utf-8'))
        with tempfile.TemporaryDirectory() as out:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(out) / 'private.pdf')],
                           cwd=ROOT, check=True, timeout=90)
        require(DRAFT.read_bytes() == original, 'draft changed during typesetting')
        shutil.copymode(DRAFT, staged)
        os.replace(staged, DRAFT)
    finally:
        if staged is not None:
            staged.unlink(missing_ok=True)
    return 'first verified panel privately typeset and archived'


def main():
    proofs = formal()
    lengths = [15 - x for x in digits(bytes(8) + bytes([255]) * 8)]
    control = (sum(lengths), grouped_cost(lengths), len(plan(lengths)))
    require(control == (270, 45, 34), 'deterministic checksum fixture')
    require(plan([0] * 35) == [], 'empty schedule')
    measured = panel()
    archival = archive(measured)
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'proofs': proofs,
                      'control_steps_grouped_minimum': control, 'fresh_panel': measured,
                      'unit': 'one round of up to eight WOTS+ chain hashes within a single layer',
                      'native_timing_measured': False, 'archive': archival, 'public_release': False}))


if __name__ == '__main__':
    main()
