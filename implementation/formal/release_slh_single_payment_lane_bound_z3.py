"""Check single-payment SLH-DSA hash schedules and replay the BIP32 formal control.

Run without arguments for verification. --archive also compiles a private draft
and installs the checked Typst source. The public release directory is read-only.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
LANES = 8
MARKER = '<release-slh-single-payment-lanes>'
PROFILES = {'128s': (7, 9, 14, 12, 7856), '128f': (22, 3, 33, 6, 17088)}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def prove():
    work, longest, shorter = z3.Ints('work longest shorter')
    by_capacity = (work + LANES - 1) / LANES
    horizon = z3.If(longest > by_capacity, longest, by_capacity)
    start, length, width = z3.Ints('start length width')
    obligations = {
        'no shorter feasible horizon': [work >= 0, longest >= 0, shorter >= 0, shorter < horizon, LANES * shorter >= work, shorter >= longest],
        'split chain never needs two lanes in the same tick': [width > 0, start >= 0, start < width, length > 0, length <= width, start + length > width, start + length - width > start],
    }
    for name, terms in obligations.items():
        solver = z3.Solver()
        solver.add(*terms)
        require(solver.check() == z3.unsat, name)
    return list(obligations)


def plan(lengths):
    order = sorted(range(len(lengths)), key=lambda i: (-lengths[i], i))
    positive = [i for i in order if lengths[i]]
    grouped = sum(lengths[i] for i in positive[::LANES])
    fixed = [[] for _ in range(LANES)]
    for i in positive:
        lane = min(fixed, key=len)
        lane.extend([i] * lengths[i])
    refill = max(map(len, fixed))
    horizon = max(max(lengths), (sum(lengths) + LANES - 1) // LANES)
    if refill == horizon:
        lanes = fixed
        splits = 0
    else:
        # McNaughton's wrap-around schedule. A split chain runs its low-time
        # fragment first. The chain step is assigned during chronological replay.
        flat = [i for i in positive for _ in range(lengths[i])]
        lanes = [flat[j*horizon:(j+1)*horizon] for j in range(LANES)]
        splits = sum(bool(lanes[j]) and bool(lanes[j+1]) and lanes[j][-1] == lanes[j+1][0] for j in range(LANES-1))
    ticks = [[lane[t] for lane in lanes if t < len(lane)] for t in range(horizon)]
    counts = [0] * len(lengths)
    for active in ticks:
        require(len(active) == len(set(active)) and 0 < len(active) <= LANES, 'concurrent use of chain')
        for i in active:
            counts[i] += 1
    require(counts == lengths and horizon <= min(refill, grouped), 'schedule coverage or bound')
    return ticks, grouped, refill, splits


def check_scheduler():
    # Nine equal two-step chains force a split to attain three ticks on eight lanes.
    for lengths in ([0]*35, [15]+[0]*34, [2]*9+[0]*26, [15]*35):
        ticks, _, _, splits = plan(lengths)
        if lengths.count(2) == 9:
            require(len(ticks) == 3 and splits > 0, 'wrap-around regression')


def addr(layer, tree, kind, keypair=0, x=0, y=0):
    return struct.pack('>BQ BIII', layer, tree, kind, keypair, x, y)


def digits(raw, width, count):
    bits = int.from_bytes(raw, 'big')
    mask = (1 << width) - 1
    return [(bits >> (8*len(raw) - (i+1)*width)) & mask for i in range(count)]


def public_root(profile, pk, message, signature, stats):
    layers, height, trees, a, size = PROFILES[profile]
    require(len(pk) == 32 and len(signature) == size, 'SLH wire length')
    seed = pk[:16]
    seeded = hashlib.sha256(seed + bytes(48))

    def th(address, data):
        state = seeded.copy()
        state.update(address + data)
        return state.digest()[:16]

    def ascend(node, path, idx, layer, tree, kind, keypair):
        for level, sibling in enumerate(path, 1):
            pair = sibling + node if idx & 1 else node + sibling
            idx >>= 1
            node = th(addr(layer, tree, kind, keypair, level, idx), pair)
        return node

    pos = 0

    def take():
        nonlocal pos
        result = signature[pos:pos+16]
        require(len(result) == 16, 'truncated signature')
        pos += 16
        return result

    r = take()
    digest = hashlib.sha256(r + pk + bytes(2) + message).digest()
    md_bytes = (trees*a + 7)//8
    tree_bits = height*(layers-1)
    tree_bytes = (tree_bits+7)//8
    leaf_bytes = (height+7)//8
    needed = md_bytes + tree_bytes + leaf_bytes
    mgf_seed = r + seed + digest
    hashed = b''.join(hashlib.sha256(mgf_seed + j.to_bytes(4, 'big')).digest() for j in range((needed+31)//32))[:needed]
    tree = int.from_bytes(hashed[md_bytes:md_bytes+tree_bytes], 'big') % (1 << tree_bits)
    leaf = int.from_bytes(hashed[-leaf_bytes:], 'big') % (1 << height)
    roots = []
    for j, idx in enumerate(digits(hashed[:md_bytes], a, trees)):
        absolute = (j << a) + idx
        node = th(addr(0, tree, 3, leaf, 0, absolute), take())
        roots.append(ascend(node, [take() for _ in range(a)], absolute, 0, tree, 3, leaf))
    node = th(addr(0, tree, 4, leaf), b''.join(roots))
    for layer in range(layers):
        starts = digits(node, 4, 32)
        checksum = sum(15-v for v in starts)
        starts.extend([(checksum >> shift) & 15 for shift in (8, 4, 0)])
        ticks, grouped, refill, splits = plan([15-v for v in starts])
        endpoints = [take() for _ in starts]
        for active in ticks:
            for i in active:
                endpoints[i] = th(addr(layer, tree, 0, leaf, i, starts[i]), endpoints[i])
                starts[i] += 1
        require(starts == [15]*35, 'unfinished WOTS chain')
        if stats is not None:
            stats['layers'] += 1
            stats['hash_steps'] += sum(map(len, ticks))
            stats['fixed_group_ticks'] += grouped
            stats['fixed_lane_refill_ticks'] += refill
            stats['minimum_ticks'] += len(ticks)
            stats['layers_requiring_split_in_this_schedule'] += int(splits > 0)
            stats['chain_transfers'] += splits
        node = th(addr(layer, tree, 1, leaf), b''.join(endpoints))
        node = ascend(node, [take() for _ in range(height)], leaf, layer, tree, 2, 0)
        leaf = tree % (1 << height)
        tree >>= height
    require(pos == len(signature), 'trailing signature bytes')
    return node


def run_profile(profile):
    target = 'SLHDSAPURESHA2' + profile.upper()
    schemes = [s for s in oqs.get_enabled_sig_mechanisms() if re.sub('[^A-Z0-9]', '', s.upper()) == target]
    require(len(schemes) == 1, 'missing or ambiguous pure SHA2 scheme ' + profile)
    stats = dict.fromkeys(('layers', 'hash_steps', 'fixed_group_ticks', 'fixed_lane_refill_ticks', 'minimum_ticks', 'layers_requiring_split_in_this_schedule', 'chain_transfers'), 0)
    seen = set()
    for i in range(16):
        msg = hashlib.sha256(f'Sitoshi public schedule fixture/{profile}/{i}'.encode()).digest()
        with oqs.Signature(schemes[0]) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
            require(pk not in seen and signer.verify(msg, sig, pk), 'stock positive control')
            seen.add(pk)
            require(public_root(profile, pk, msg, sig, stats) == pk[16:], 'scheduled verifier root mismatch')
            if i == 0:
                changed = msg + bytes(1)
                require(not signer.verify(changed, sig, pk) and public_root(profile, pk, changed, sig, None) != pk[16:], 'changed message accepted')
    require(stats['layers'] == 16*PROFILES[profile][0], 'layer count')
    return dict(profile=profile, distinct_keys=len(seen), **stats)


def replay_original():
    path = ROOT / 'implementation/formal/release_bip32_sibling_inner_rounds_z3.py'
    output = subprocess.run([sys.executable, str(path)], cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True).stdout
    for line in reversed(output.splitlines()):
        try:
            report = json.loads(line)
        except ValueError:
            continue
        if isinstance(report, dict) and 'T2719_compressions' in report:
            require(report.get('status') == 'verified' and report['T2719_compressions'] == [1536,780,654], 'BIP32 replay baseline')
            panels = {p['mode']: p for p in report['panels'] if p['siblings'] == 64}
            require(set(panels) == {'normal','hardened'} and all(p['saved'] == {'rounds':252,'expanded_words':189} for p in panels.values()), 'BIP32 sibling replay')
            return
    raise ValueError('missing BIP32 replay receipt')


def public_manifest():
    directory = ROOT / 'specs/releases'
    entries = {}
    for line in (directory/'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        digest, name = line.split(maxsplit=1)
        name = Path(name.strip().lstrip('*')).name
        require(re.fullmatch(r'[a-fA-F0-9]{64}', digest) and name not in entries, 'invalid release manifest')
        actual = hashlib.sha256((directory/name).read_bytes()).hexdigest()
        require(actual == digest.lower(), 'public checksum mismatch ' + name)
        entries[name] = actual
    require(set(entries) == {p.name for p in directory.glob('*.pdf')} and 'Sitoshi-PQ-BTC-v1.3.pdf' in entries, 'release manifest coverage')
    return entries


def archive(rows, manifest):
    source = ROOT/'specs/drafts/SIT-BIP-0001.typ'
    old = source.read_bytes()
    if MARKER.encode() in old:
        return 'previous measured panel already archived'
    lines = ['', '= Single-payment SLH-DSA verification ' + MARKER, '', 'Each panel used 16 independent signing keys. The verifier finished one signature before starting the next. It reproduced every stock public root. One tick permits eight independent, addressed SHA-256 chain steps. The counts cover Winternitz chains only. CPU time, lane-transfer cost and Bitcoin block validation remain unmeasured in this experiment.', '']
    for r in rows:
        lines.append('SHA2-{profile} used {fixed_group_ticks} ticks with fixed groups sorted by length and {fixed_lane_refill_ticks} with longest-first assignment to fixed lanes. The minimum schedule used {minimum_ticks} ticks across {layers} layers and transferred a chain between lanes {chain_transfers} times. All schedules account for the same {hash_steps} chain hashes.'.format(**r))
        lines.append('')
    lines += ['The lower bound for a layer is the larger of its longest chain and its total hash count divided by eight, rounded up. The replay attains this bound in every tested layer. Z3 checked the capacity bound and the disjoint execution intervals of a split chain.', '', 'Turn 2722 separately measured a median 35.95 ms for grouped verification of 64 independent SHA2-128f payments and 80.42 ms for stock verification on one warm CPU. The single-payment experiment measures scheduling opportunities. Its time per payment is still open.', '', 'The SIT-BIP-0501 replay reproduced 252 rounds and 189 message-word expansions saved per 64-child sibling group in both derivation modes. The size of a proof connecting an enrolled output to its seed remains open.', '']
    candidate = old + ('\n' + '\n'.join(lines)).encode()
    fd, name = tempfile.mkstemp(dir=source.parent, prefix='.slh-lanes-', suffix='.typ')
    tmp = Path(name)
    try:
        with os.fdopen(fd, 'wb') as f:
            f.write(candidate)
        with tempfile.TemporaryDirectory() as d:
            subprocess.run(['typst','compile','--root',str(ROOT),str(tmp),str(Path(d)/'draft.pdf')], cwd=ROOT, check=True)
        require(public_manifest() == manifest and source.read_bytes() == old, 'archive inputs changed')
        os.chmod(tmp, source.stat().st_mode & 0o777)
        os.replace(tmp, source)
    finally:
        tmp.unlink(missing_ok=True)
    return 'compiled and archived'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    manifest = public_manifest()
    proofs = prove()
    check_scheduler()
    rows = [run_profile(profile) for profile in PROFILES]
    replay_original()
    require(public_manifest() == manifest, 'release set changed during replay')
    result = archive(rows, manifest) if args.archive else 'verification only'
    print(json.dumps(dict(status='verified', z3_unsat=proofs, T2723_reproduced=True, public_pdf_hashes_checked=len(manifest), archive=result, panels=rows, scope='Scalar chronological replay of eight logical lanes. Random stock signatures can change totals. Each layer must independently attain its exact bound. No native SIMD time or consensus charge inferred.')))


if __name__ == '__main__':
    main()
