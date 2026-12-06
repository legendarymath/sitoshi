"""Replay Turn 1896's size controls and measure script-path framing in Core."""
import hashlib
import json
import os
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
from contextlib import contextmanager
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
PDF_SHA = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
BLOCK_LIMIT = 4_000_000
# Turn 1896: block weight less sweep weight, holding its coinbase fixed.
BLOCK_OVERHEAD = 3_997_014 - 3_996_126
N = 496
SIGNATURE_FIELD = bytes(7856)
ARCHIVED = {498: 3997014, 499: 4005038, 508: 4077254, 595: 4775342}
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': ('2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c', 'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': ('058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb', '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def compact(n):
    if n < 253:
        return bytes([n])
    return b'\xfd' + struct.pack('<H', n)


def field(data):
    return compact(len(data)) + data


def sweep(n, script_bytes=0, depths=()):
    # Size fixtures only. Core decodes the transaction without executing a leaf.
    require(len(depths) <= n and all(0 <= d <= 128 for d in depths), 'depth vector')
    inputs = bytearray()
    witnesses = bytearray()
    item = field(SIGNATURE_FIELD)
    for i in range(n):
        inputs.extend((i + 1).to_bytes(32, 'little') + bytes(5) + b'\xff' * 4)
        witnesses.extend((b'\x03' if script_bytes else b'\x01') + item)
        if script_bytes:
            depth = depths[i] if i < len(depths) else 0
            witnesses.extend(field(b'\x51' * script_bytes))
            witnesses.extend(field(b'\xc0' + bytes(32 + 32 * depth)))
    output = struct.pack('<Q', 1000) + field(b'\x00\x14' + bytes(20))
    stripped = struct.pack('<I', 2) + compact(n) + inputs + b'\x01' + output + bytes(4)
    raw = stripped[:4] + b'\x00\x01' + stripped[4:-4] + witnesses + stripped[-4:]
    return raw, 3 * len(stripped) + len(raw)


@contextmanager
def decoder():
    tx_tool = shutil.which('bitcoin-tx')
    if tx_tool:
        def decode(raw):
            p = subprocess.run([tx_tool, '-json', '-'], input=raw.hex(), text=True, capture_output=True, check=True, timeout=30)
            return json.loads(p.stdout)['weight']
        yield decode
        return
    with tempfile.TemporaryDirectory(prefix='slh496-core-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = ['-regtest', '-datadir=' + tmp, '-rpcport=' + str(port)]
        cli = ['bitcoin-cli', *args]
        with subprocess.Popen(['bitcoind', *args, '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-printtoconsole=0']) as node:
            try:
                subprocess.run([*cli, '-rpcwait', '-rpcwaittimeout=20', 'getblockchaininfo'], check=True, stdout=subprocess.DEVNULL, timeout=25)
                def decode(raw):
                    p = subprocess.run([*cli, '-stdin', 'decoderawtransaction'], input=raw.hex() + '\ntrue\n', text=True, capture_output=True, check=True, timeout=30)
                    return json.loads(p.stdout)['weight']
                yield decode
            finally:
                if node.poll() is None:
                    node.terminate()


def check_size(decode, n, script_bytes=0, depths=()):
    raw, independent = sweep(n, script_bytes, depths)
    core = decode(raw)
    require(core == independent, f'Core weight {core} differs from serializer {independent}')
    return core + BLOCK_OVERHEAD


def size_panel():
    with decoder() as decode:
        controls = {n: check_size(decode, n) for n in ARCHIVED}
        require(controls == ARCHIVED, 'Turn 1896 size controls')
        base = check_size(decode, N)
        rows = {}
        for length, maximum in [(1, 36), (2, 21), (3, 5), (4, -1)]:
            # Each input changes from one witness item to three. Both counts
            # have a one-byte encoding. The minimum control field weighs 34 WU.
            floor = base + N * (1 + length + 34)
            siblings, extra = z3.Ints('siblings extra')
            solver = z3.Solver()
            solver.add(siblings >= 0, extra >= 0, siblings > maximum,
                       floor + 32 * siblings + extra <= BLOCK_LIMIT)
            require(solver.check() == z3.unsat, f'universal upper bound for length {length}')
            counts = [maximum, maximum + 1] if maximum >= 0 else [0]
            weights = {k: check_size(decode, N, length, [1] * k) for k in counts}
            for k, weight in weights.items():
                require(weight == floor + 32 * k, 'boundary weight')
                require((weight <= BLOCK_LIMIT) == (k <= maximum), 'boundary classification')
            rows[length] = {'largest_fitting_sibling_count': maximum if maximum >= 0 else None, 'core_block_wu_with_fixed_overhead': weights}
        require(rows[1]['core_block_wu_with_fixed_overhead'] == {36: 3999974, 37: 4000006}, 'one-byte leaf boundary')
        # Concentrating siblings on one path can widen its CompactSize prefix.
        deep = {k: check_size(decode, N, 1, [k]) for k in (6, 7)}
        require(deep[7] - deep[6] == 34, 'control-field prefix at depth seven')
    return {'carrier_controls': controls, 'carrier_496_wu': base, 'script_lengths': rows, 'single_path_wu': deep}


def pinned_replays():
    results = {}
    for name, (source_hash, output_hash) in REPLAYS.items():
        path = FORMAL / name
        require(sha(path.read_bytes()) == source_hash, 'source hash ' + name)
        p = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, check=True, timeout=45)
        require(output_hash in {sha(p.stdout), sha(p.stdout.strip())}, 'stdout hash ' + name)
        results[name] = {'source_sha256': source_hash, 'stdout_sha256': output_hash}
    return results


def archive():
    require(sha(PDF.read_bytes()) == PDF_SHA, 'public v0.9 hash')
    heading = '= Taproot path bytes in the 496-input SLH-DSA size control'
    section = '''Each input in the Turn 1896 carrier contains a 7,856-byte signature item. With its coinbase and transaction layout fixed, the 496-input carrier weighs 3,980,966 WU. Adding a one-byte script and a depth-zero control block to every input costs 36 WU per input. This leaves 1,178 WU for Merkle siblings and other witness data.

At one sibling per populated path, 36 siblings bring the block to 3,999,974 WU and 37 bring it to 4,000,006 WU. Each sibling costs at least 32 WU. The prefix for a single control block grows by another two bytes at depth seven. With two-byte scripts throughout, at most 21 siblings fit. With three-byte scripts, five fit. Four-byte scripts already exceed the limit at depth zero.

Bitcoin Core decoded synthetic transactions matching four archived carrier weights. Z3 checked the upper bounds, and Core decoded examples on both sides of each attainable boundary. The figures describe serialization with the Turn 1896 block overhead held fixed. Executing a proposed PQ leaf, measuring verifier CPU time, and qualifying the Red-Team timing gate require separate evidence.'''
    original = DRAFT.read_bytes()
    addition = (heading + '\n\n' + section + '\n').encode()
    if heading.encode() in original:
        require(original.count(heading.encode()) == 1 and addition in original, 'existing archive entry differs')
        candidate = original
    else:
        candidate = original.rstrip(b'\r\n') + b'\n\n' + addition
    with tempfile.TemporaryDirectory(dir=DRAFT.parent, prefix='slh496-') as tmp:
        # Keep the source beside the original so relative Typst imports resolve.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            source = Path(f.name)
            f.write(candidate)
        try:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(Path(tmp) / 'check.pdf')], cwd=ROOT, check=True, timeout=60)
            require(DRAFT.read_bytes() == original, 'draft changed during compile')
            if candidate != original:
                shutil.copymode(DRAFT, source)
                os.replace(source, DRAFT)
        finally:
            source.unlink(missing_ok=True)
    return sha(candidate)


def main():
    sizes = size_panel()
    replays = pinned_replays()
    draft_hash = archive()
    print(json.dumps({'status': 'PASS', 'size_panel': sizes, 'replays': replays, 'draft_sha256': draft_hash, 'public_v09_sha256': PDF_SHA, 'z3_version': z3.get_version_string(), 'vote': 'WORKING'}, sort_keys=True))


if __name__ == '__main__':
    main()
