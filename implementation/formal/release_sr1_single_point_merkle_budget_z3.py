"""Measure the single-point alternative in SR1-F18 with an ordinary binary Merkle tree.

The verifier knows the queried indices and the Merkle root. Charge neither to the wire.
Each disclosed row has 17 BabyBear cells encoded as one fixed-width radix-p integer.
The authentication-only bound also applies if the row data are supplied for free.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
HEIGHT = 19
DEPTH = 9
DRAWS = 121
LIMIT = 30 * 1024
P = 2013265921
ROW_SPACE = P ** 17
ROW_BYTES = ((ROW_SPACE - 1).bit_length() + 7) // 8
PUBLIC = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
F18 = 'implementation/redteam/sit_bip_0501_sr1_f18_sha512_row_state_floor_audit.py'
RADIX = 'implementation/formal/release_sr1_two_row_radix_wire_z3.py'
SLH = 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
SLH_SHA = 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186'


def digest(data):
    return hashlib.sha256(data).digest()


def row(index):
    material = hashlib.shake_256(b'SR1 single point row v1' + index.to_bytes(4, 'big')).digest(80)
    return (int.from_bytes(material, 'big') % ROW_SPACE).to_bytes(ROW_BYTES, 'big')


def tree():
    levels = [[digest(b'\x00' + row(i)) for i in range(1 << HEIGHT)]]
    while len(levels[-1]) > 1:
        prev = levels[-1]
        levels.append([digest(b'\x01' + prev[i] + prev[i + 1]) for i in range(0, len(prev), 2)])
    return levels


def indices(seed):
    stream = hashlib.shake_256(b'SR1 single point query v1' + seed.to_bytes(4, 'big')).digest(3 * DRAWS)
    return [int.from_bytes(stream[i:i + 3], 'big') & ((1 << HEIGHT) - 1) for i in range(0, len(stream), 3)]


def encode(levels, sites):
    active = set(sites)
    wire = bytearray(b''.join(row(i) for i in sorted(active)))
    for level in levels[:-1]:
        for sibling in sorted({i ^ 1 for i in active} - active):
            wire.extend(level[sibling])
        active = {i // 2 for i in active}
    return bytes(wire)


def accepts(root, sites, wire):
    # Derive the sibling order from the public positions, independently of the encoder.
    cursor = 0
    active = {}
    for i in sorted(set(sites)):
        if not 0 <= i < 1 << HEIGHT:
            return False
        raw = wire[cursor:cursor + ROW_BYTES]
        if len(raw) != ROW_BYTES or int.from_bytes(raw, 'big') >= ROW_SPACE:
            return False
        active[i] = digest(b'\x00' + raw)
        cursor += ROW_BYTES
    for _ in range(HEIGHT):
        parents = {}
        for j in sorted({i >> 1 for i in active}):
            children = []
            for i in (2 * j, 2 * j + 1):
                value = active.get(i)
                if value is None:
                    value = wire[cursor:cursor + 32]
                    if len(value) != 32:
                        return False
                    cursor += 32
                children.append(value)
            parents[j] = digest(b'\x01' + children[0] + children[1])
        active = parents
    return cursor == len(wire) and active.get(0) == root


def occupancy_certificate(row_bytes, first_excluded):
    # n[i] counts occupied prefixes at depth DEPTH+i. Every occupied parent has
    # two children. An unoccupied child of an occupied parent needs one hash.
    n = z3.IntVector('n', HEIGHT - DEPTH + 1)
    s = z3.Solver()
    s.add(n[0] >= first_excluded, n[-1] <= DRAWS)
    for a, b in zip(n, n[1:]):
        s.add(a <= b, b <= 2 * a)
    below = z3.Sum([2 * a - b for a, b in zip(n, n[1:])])
    s.add(32 * below + row_bytes * n[-1] <= LIMIT)
    if s.check() != z3.unsat:
        raise AssertionError('depth-nine occupancy threshold failed')


def fit_probability_bound(cap):
    # Count draw strings exactly. Each draw independently chooses one of 512
    # equal prefixes with replacement. Every wire that fits must occupy <= cap.
    boxes = 1 << DEPTH
    ways = [1]
    for _ in range(DRAWS):
        nxt = [0] * (len(ways) + 1)
        for used, count in enumerate(ways):
            nxt[used] += used * count
            nxt[used + 1] += (boxes - used) * count
        ways = nxt
    denominator = boxes ** DRAWS
    assert sum(ways) == denominator
    numerator = sum(ways[:cap + 1])
    return {'max_occupied_prefixes_if_fit': cap, 'numerator': str(numerator), 'denominator': str(denominator), 'upper_bound': numerator / denominator}


def panel(levels, name, draws):
    sites = sorted(set(draws))
    root = levels[-1][0]
    wire = encode(levels, draws)
    row_size = ROW_BYTES * len(sites)
    auth = len(wire) - row_size
    occupied = len({i >> (HEIGHT - DEPTH) for i in sites})
    assert auth % 32 == 0 and accepts(root, sites, wire)
    assert auth >= 32 * ((HEIGHT - DEPTH + 1) * occupied - len(sites))
    assert not accepts(root, sites, wire[:-1]) and not accepts(root, sites, wire + b'\x00')
    for pos in (0, row_size, len(wire) - 1):
        changed = bytearray(wire)
        changed[pos] ^= 1
        assert not accepts(root, sites, changed)
    invalid_row = ROW_SPACE.to_bytes(ROW_BYTES, 'big') + wire[ROW_BYTES:]
    assert not accepts(root, sites, invalid_row)
    return {'panel': name, 'distinct_rows': len(sites), 'occupied_prefixes': occupied, 'row_bytes': row_size, 'authentication_bytes': auth, 'wire_bytes': len(wire), 'wire_sha256': digest(wire).hex()}


def run_replay(repo, rel):
    run = subprocess.run([sys.executable, str(repo / rel)], cwd=repo, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if run.returncode:
        raise RuntimeError(rel + '\n' + run.stdout[-3500:])
    return run.stdout


def result_object(output, key):
    for line in output.splitlines(keepends=True):
        if line.lstrip().startswith('{'):
            start = output.find(line)
            try:
                obj, _ = json.JSONDecoder().raw_decode(output[start:].lstrip())
            except ValueError:
                continue
            if isinstance(obj, dict) and key in obj:
                return obj
    raise ValueError('missing replay result ' + key)


def replays(scratch):
    # Earlier release verifiers can preview or amend a draft. Replay in a private
    # repository copy so their archive side effects never reach the live draft.
    replica = scratch / 'repo'
    for folder in ('implementation', 'specs', 'benchmarks'):
        shutil.copytree(ROOT / folder, replica / folder, ignore=shutil.ignore_patterns('__pycache__'))
    f18 = run_replay(replica, F18)
    assert 'PASS' in f18 and all(n in f18 for n in ('61952', '30976', '7744'))
    radix = result_object(run_replay(replica, RADIX), 'native')
    assert radix['status'] == 'PASS'
    assert digest((replica / SLH).read_bytes()).hex() == SLH_SHA == radix['source_sha256'][SLH]
    expected = {'3901': [255509, 218357], '3902': [254069, 216885]}
    assert any(p.get('bytes_by_seed') == expected for p in radix['native'])
    assert {p['columns']: p['radix_bytes'] for p in radix['wire']} == {8: 29918, 9: 33658}
    # Run the external-signature Z3 check independently and require its exit status.
    slh = run_replay(replica, SLH)
    return {'native_bytes_by_seed': expected, 'slh_stdout_sha256': digest(slh.encode()).hex(), 'sources': {p: digest((replica / p).read_bytes()).hex() for p in (F18, RADIX, SLH)}}


def archive(panels, bounds, scratch):
    target = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    old = target.read_bytes()
    begin = '// BEGIN SR1 single-point binary Merkle budget v1'
    end = '// END SR1 single-point binary Merkle budget v1'
    measured = panels[:4]
    sizes = ', '.join(f"{v['wire_bytes']:,}" for v in measured)
    hashes = ', '.join(f"{v['authentication_bytes']:,}" for v in measured)
    note = '\n'.join([begin, '= Authenticating one SHA-512 row per query', '',
        'SR1-F18 (Turn 1295) recovered each 64-byte test seed from the round-eight state. Its direct-row model needs at least 17 BabyBear cells at that boundary. One read at each of 121 distinct sites gives a 7,744-byte information floor. The following measurement uses an ordinary binary SHA-256 tree with 524,288 leaves and one fixed-width 66-byte encoding per synthetic row.', '',
        f'For public seeds 5101 through 5104, the verifier consumed {sizes} bytes, respectively. Authentication hashes contributed {hashes} bytes. The verifier received the root and query positions separately. A clustered control with 121 adjacent sites consumed {panels[4]["wire_bytes"]:,} bytes.', '',
        f'At 99 occupied depth-nine subtrees, sibling hashes below that depth alone exceed 30 KiB for any set of at most 121 leaves. With 66 bytes per distinct row, 80 occupied subtrees suffice. Under 121 independent uniform draws with replacement, exact occupancy counting bounds the respective probabilities of fitting by {bounds[0]["upper_bound"]:.6e} and {bounds[1]["upper_bound"]:.6e} (rounded for display). These bounds concern ordinary binary authentication from one root. A complete recovery proof would also need the remaining commitments, openings and relation checks.', '',
        'Turn 1293 checked trace-mask gates of 968, 988 and 1,008 dimensions for zero, one and two degree-ten out-of-domain points at two row offsets. Turn 1296 separately varied 20 coordinates of the FRI mask at two eligible points with the first fold fixed. The tested sharp degrees were 486 for 121 opened quartets and 970 for 242. Joint quotient privacy remains open.', '',
        'For the external Falcon comparison, Turn 1294 tested four seeds under four rounding modes on one liboqs build. Signing from an archived key yielded four signatures accepted by the funding key and twelve rejected. Seed regeneration yielded four funding-key accepts and twelve four-second key-generation timeouts. Physical signer behavior and restoration across builds remain open.', end, ''])
    text = old.decode('utf-8')
    if begin in text or end in text:
        if text.count(begin) != 1 or text.count(end) != 1 or text.index(end) <= text.index(begin):
            raise ValueError('ambiguous archive section')
        first = text.index(begin)
        last = text.index(end, first) + len(end)
        candidate = text[:first] + note.rstrip('\n') + text[last:]
    else:
        candidate = text + '\n\n' + note
    with tempfile.NamedTemporaryFile(dir=target.parent, suffix='.typ', delete=False) as handle:
        staged = Path(handle.name)
        handle.write(candidate.encode('utf-8'))
    try:
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(scratch / 'preview.pdf')], cwd=ROOT, check=True)
        if target.read_bytes() != old:
            raise RuntimeError('archival draft changed during preview')
        if staged.read_bytes() != old:
            os.chmod(staged, target.stat().st_mode & 0o777)
            os.replace(staged, target)
    finally:
        staged.unlink(missing_ok=True)


def main():
    if not __debug__:
        raise RuntimeError('run with Python assertions enabled')
    assert ROW_BYTES == 66
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    assert digest(pdf.read_bytes()).hex() == PUBLIC
    occupancy_certificate(0, 99)
    occupancy_certificate(ROW_BYTES, 80)
    bounds = [fit_probability_bound(k) for k in (98, 79)]
    levels = tree()
    panels = [panel(levels, str(s), indices(s)) for s in range(5101, 5105)]
    panels.append(panel(levels, 'clustered', list(range(DRAWS))))
    assert panels[-1]['wire_bytes'] <= LIMIT
    assert accepts(levels[-1][0], [0, 0, 1], encode(levels, [0, 1]))
    root_hex = levels[-1][0].hex()
    del levels
    with tempfile.TemporaryDirectory() as temp:
        scratch = Path(temp)
        replay = replays(scratch)
        archive(panels, bounds, scratch)
    print(json.dumps({'status': 'PASS', 'tree_root': root_hex, 'panels': panels, 'fit_probability_upper_bounds': bounds, 'replays': replay, 'z3_version': z3.get_version_string(), 'public_v07_sha256': PUBLIC, 'scope': 'Standalone synthetic single-point row openings with public positions and root. Probability bounds assume independent uniform draws. No recovery prover or query-soundness claim.'}, sort_keys=True))


if __name__ == '__main__':
    main()
