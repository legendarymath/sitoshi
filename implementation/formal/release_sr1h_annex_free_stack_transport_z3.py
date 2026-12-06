"""Check the byte cost of carrying the frozen SR-1H envelope in ordinary tapscript arguments."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import stat
import subprocess
import sys
import tempfile
from contextlib import contextmanager

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
PUBLIC_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
ENVELOPE = 393859
STANDARD_WEIGHT = 400000
STACK_LIMIT = 1000
KEY = bytes.fromhex('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
FORMAL = {
    'release_mldsa44_hint_reference_crossover_z3.py': ('2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c', 'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': ('058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb', '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    return b'\xfe' + n.to_bytes(4, 'little')


def item(data):
    return compact(len(data)) + data


def ceiling(a, b):
    return (a + b - 1) // b


def repository_replays():
    result = {}
    for name, (source_hash, stdout_hash) in FORMAL.items():
        path = Path(__file__).with_name(name)
        require(sha(path.read_bytes()) == source_hash, f'source pin changed: {name}')
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, check=True, timeout=90)
        observed = sha(run.stdout)
        require(observed == stdout_hash, f'archived stdout differs: {name}: {observed}')
        result[name] = {'source_sha256': source_hash, 'stdout_sha256': observed}
    return result


def prove_layout_bounds():
    # Each carrier starts with one signature below its data chunks. The leaf removes
    # pairs with OP_2DROP and an odd final chunk with OP_DROP, then checks the signature.
    # Removing pairs across carrier boundaries is allowed in the relaxation, making
    # the lower bound conservative for every distribution of chunks among inputs.
    payload, chunks, carriers, drops, weight = z3.Ints('payload chunks carriers drops weight')
    base = [payload >= 1, carriers >= 1, chunks >= carriers, chunks <= (STACK_LIMIT - 1) * carriers,
            drops >= 0, 2 * drops >= chunks, weight >= payload + chunks + drops]
    def check(extra, expected):
        solver = z3.Solver()
        solver.add(*(base + extra))
        outcome = solver.check()
        require(outcome == expected, f'Z3 returned {outcome}, expected {expected}')
        return str(outcome)
    relay = [payload <= 80 * chunks]
    min_chunks = ceiling(ENVELOPE, 80)
    floor = ENVELOPE + min_chunks + ceiling(min_chunks, 2)
    claims = {
        'one_relay_carrier_at_envelope_size': check(relay + [payload == ENVELOPE, carriers == 1], z3.unsat),
        'any_relay_carrier_count_below_partial_weight_floor': check(relay + [payload == ENVELOPE, weight < floor], z3.unsat),
        'envelope_at_standard_weight_in_relay_layout': check(relay + [payload == ENVELOPE, weight <= STANDARD_WEIGHT], z3.unsat),
        'one_520_byte_carrier_has_enough_argument_slots': check([payload == ENVELOPE, payload <= 520 * chunks, carriers == 1], z3.sat),
    }
    return {'z3': claims, 'single_signed_carrier_payload_at_80_bytes': (STACK_LIMIT - 1) * 80,
            'minimum_80_byte_layout_chunks': min_chunks, 'payload_prefix_and_drop_floor_wu': floor}


def fixture(payload, chunk_size):
    chunks = [payload[i:i + chunk_size] for i in range(0, len(payload), chunk_size)]
    per_input = STACK_LIMIT - 1
    groups = [chunks[i:i + per_input] for i in range(0, len(chunks), per_input)]
    require(b''.join(chunk for group in groups for chunk in group) == payload, 'payload reconstruction')
    inputs = bytearray(compact(len(groups)))
    witnesses = bytearray()
    for index, group in enumerate(groups):
        prev_hash = hashlib.sha256(b'SR1H size fixture' + index.to_bytes(4, 'little')).digest()
        inputs.extend(prev_hash + bytes(4) + b'\x00' + bytes.fromhex('fdffffff'))
        # The signature, internal key and control parity are size fixtures. No prevout is claimed.
        script = b'\x6d' * (len(group) // 2) + b'\x75' * (len(group) % 2) + item(KEY) + b'\xac'
        stack = [bytes(64), *group, script, b'\xc0' + KEY]
        witnesses.extend(compact(len(stack)))
        for value in stack:
            witnesses.extend(item(value))
    output = b'\x01' + (10000).to_bytes(8, 'little') + item(b'\x51\x20' + KEY)
    version = (2).to_bytes(4, 'little')
    body = bytes(inputs) + output
    stripped = version + body + bytes(4)
    wire = version + b'\x00\x01' + body + bytes(witnesses) + bytes(4)
    return wire, stripped, [len(g) for g in groups]


def binary(name):
    found = shutil.which(name)
    if found:
        return found
    daemon = shutil.which('bitcoind')
    if daemon:
        sibling = Path(daemon).with_name(name)
        if sibling.is_file():
            return str(sibling)
    raise RuntimeError(f'{name} is required for the Core weight cross-check')


@contextmanager
def core_decoder():
    daemon, cli = binary('bitcoind'), binary('bitcoin-cli')
    with tempfile.TemporaryDirectory(prefix='sr1h_core_weight_') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        flags = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
        proc = subprocess.Popen([daemon, *flags, '-listen=0', '-connect=0', '-dnsseed=0', '-server=1', '-printtoconsole=0'], stdout=subprocess.DEVNULL)
        try:
            base = [cli, *flags]
            info = subprocess.check_output([*base, '-rpcwait', '-rpcwaittimeout=40', 'getnetworkinfo'], timeout=50)
            def decode(wire):
                # stdin keeps the hex transaction below the operating system's argv limit.
                raw = subprocess.check_output([*base, '-stdin', 'decoderawtransaction'], input=wire.hex().encode() + b'\ntrue\n', timeout=30)
                return json.loads(raw)
            yield json.loads(info)['subversion'], decode
        finally:
            if proc.poll() is None:
                proc.terminate()
            try:
                proc.wait(timeout=15)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()


def measure():
    require(sha(PUBLIC.read_bytes()) == PUBLIC_HASH, 'public v0.9 digest mismatch')
    replays = repository_replays()
    bounds = prove_layout_bounds()
    payload = hashlib.shake_256(b'SR1H R9.11 opaque envelope size fixture v1').digest(ENVELOPE)
    rows = {}
    with core_decoder() as (version, decode):
        for name, data, cut in [('small_control', payload[:80], 80), ('relay_items', payload, 80), ('script_items', payload, 520)]:
            wire, stripped, counts = fixture(data, cut)
            tx = decode(wire)
            weight = 3 * len(stripped) + len(wire)
            require((tx['size'], tx['weight'], tx['vsize']) == (len(wire), weight, ceiling(weight, 4)), f'Core size disagreement: {name}')
            require([len(v['txinwitness']) - 3 for v in tx['vin']] == counts, 'Core item-count disagreement')
            recovered = b''.join(bytes.fromhex(h) for v in tx['vin'] for h in v['txinwitness'][1:-2])
            require(recovered == data, 'Core decoded a different payload')
            rows[name] = {'chunk_limit_bytes': cut, 'chunks_per_input': counts, 'stripped_bytes': len(stripped),
                          'wire_bytes': len(wire), 'weight_wu': weight, 'wire_sha256': sha(wire)}
    require(rows['relay_items']['weight_wu'] >= bounds['payload_prefix_and_drop_floor_wu'] > STANDARD_WEIGHT, 'relay weight gate')
    require(len(rows['script_items']['chunks_per_input']) == 1 and rows['script_items']['weight_wu'] < STANDARD_WEIGHT, '520-byte control weight gate')
    return {'core': version, 'z3_version': z3.get_version_string(), 'envelope_bytes': ENVELOPE, 'bounds': bounds,
            'fixtures': rows, 'formal_replays': replays, 'public_v09_sha256': PUBLIC_HASH,
            'scope': 'Depth-zero annex-free tapscript with one 64-byte signature per carrier, ordinary data arguments and pairwise drops. The 80-byte argument and 400,000 WU transaction limits are policy inputs. Core decodes exact wire bytes. Funding, script acceptance, mempool admission and recovery verification are outside this check.'}


def archive(result):
    marker = '// release-sr1h-annex-free-stack-transport-v1'
    bounds, rows = result['bounds'], result['fixtures']
    count = len(rows['relay_items']['chunks_per_input'])
    section = (f'\n{marker}\n== SR-1H recovery envelope in ordinary tapscript arguments\n\n'
               f'The frozen R9.11 envelope contains {ENVELOPE:,} bytes. In this layout each carrier reserves one stack slot for its signature. '
               f'At 80 bytes per data argument, one carrier holds at most {bounds["single_signed_carrier_payload_at_80_bytes"]:,} payload bytes. '
               f'The envelope needs at least {bounds["minimum_80_byte_layout_chunks"]:,} arguments. Counting the payload, one length byte per argument and one drop opcode per pair already costs at least {bounds["payload_prefix_and_drop_floor_wu"]:,} WU. '
               f'This exceeds the 400,000 WU standard transaction limit before signatures and transaction framing.\n\n'
               f'Bitcoin Core decoded the {count}-input fixture at {rows["relay_items"]["weight_wu"]:,} WU. Using chunks of up to 520 bytes gave a single-input fixture of {rows["script_items"]["weight_wu"]:,} WU. '
               'That fixture exceeds the 80-byte relay argument limit. Both transactions carry deterministic opaque bytes. The check measures serialization. An independently verified payment proof and a specified carrier remain open under F36 and F47.\n')
    before = DRAFT.read_bytes()
    addition = section.encode()
    if marker.encode() in before:
        require(before.count(marker.encode()) == 1 and addition in before, 'existing archive entry differs')
        return 'exact entry already present'
    candidate = before + addition
    with tempfile.TemporaryDirectory(prefix='sr1h_private_pdf_') as scratch:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
            path = Path(tmp.name)
        try:
            path.write_bytes(candidate)
            pdf = Path(scratch) / 'check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)], cwd=ROOT, check=True, timeout=180)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'private compile missing PDF')
            require(DRAFT.read_bytes() == before, 'archive changed during compile')
            require(sha(PUBLIC.read_bytes()) == PUBLIC_HASH, 'public release changed during check')
            path.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(path, DRAFT)
        finally:
            path.unlink(missing_ok=True)
    return 'added after private compile'


if __name__ == '__main__':
    result = measure()
    result['archive'] = archive(result)
    result['status'] = 'PASS'
    print(json.dumps(result, sort_keys=True))
