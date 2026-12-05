"""Check SR-2 block packing with Core transaction weights and a concrete coinbase."""
import hashlib
import json
import os
import socket
import stat
import struct
import subprocess
import tempfile
from contextlib import contextmanager
from pathlib import Path

import z3


ROOT = Path(__file__).resolve().parents[2]
LIMIT = 4_000_000
HEIGHT = 1_000_000
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
TAG = '// release-0501-complete-block-budget-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    for tag, fmt, limit in [(253, '<H', 2**16), (254, '<I', 2**32), (255, '<Q', 2**64)]:
        if n < limit:
            return bytes([tag]) + struct.pack(fmt, n)
    raise ValueError('CompactSize overflow')


def vector(data):
    return compact(len(data)) + data


def hash256(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def merkle(leaves):
    level = list(leaves)
    while len(level) > 1:
        if len(level) % 2:
            level.append(level[-1])
        level = [hash256(level[i] + level[i + 1]) for i in range(0, len(level), 2)]
    return level[0]


def tx(parts_in, parts_out, witnesses):
    body = compact(len(parts_in)) + b''.join(parts_in) + compact(len(parts_out)) + b''.join(parts_out)
    version = struct.pack('<I', 2)
    locktime = bytes(4)
    stripped = version + body + locktime
    stack = b''.join(compact(len(w)) + b''.join(vector(item) for item in w) for w in witnesses)
    return stripped, version + b'\x00\x01' + body + stack + locktime


def txout(amount, script):
    return struct.pack('<Q', amount) + vector(script)


PAYOUT = b'\x51\x20' + bytes.fromhex('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')


def sweep(number, inputs, proof_bytes):
    vin = []
    for index in range(inputs):
        prev = hash256(b'SR2 sizing fixture' + struct.pack('<II', number, index))
        vin.append(prev + bytes(4) + vector(b'') + b'\xff' * 4)
    witnesses = [[bytes(89), bytes(proof_bytes)]] + [[bytes(24)] for _ in range(inputs - 1)]
    return tx(vin, [txout(1000, PAYOUT)], witnesses)


def coinbase(commitment):
    height_script = vector(HEIGHT.to_bytes(3, 'little'))
    vin = bytes(32) + b'\xff' * 4 + vector(height_script) + b'\xff' * 4
    commit_script = bytes.fromhex('6a24aa21a9ed') + commitment
    return tx([vin], [txout(1, PAYOUT), txout(0, commit_script)], [[bytes(32)]])


def weight(pair):
    return 3 * len(pair[0]) + len(pair[1])


@contextmanager
def core():
    with tempfile.TemporaryDirectory(prefix='sr2-weight-node-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        common = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(port)]
        proc = subprocess.Popen(['bitcoind', *common, '-server=1', '-networkactive=0', '-listen=0', '-printtoconsole=0'])
        try:
            cli = ['bitcoin-cli', *common]
            version = json.loads(subprocess.check_output([*cli, '-rpcwait', '-rpcwaittimeout=45', 'getnetworkinfo'], timeout=55))['subversion']

            def decode(pair):
                result = subprocess.run([*cli, '-stdin', 'decoderawtransaction'], input=pair[1].hex() + '\ntrue\n', text=True, capture_output=True, check=True, timeout=30)
                row = json.loads(result.stdout)
                require(row['weight'] == weight(pair) and row['size'] == len(pair[1]), 'Core serialization mismatch')
                require(row['txid'] == hash256(pair[0])[::-1].hex(), 'Core stripped hash mismatch')
                require(row['hash'] == hash256(pair[1])[::-1].hex(), 'Core witness hash mismatch')
                return row['weight']

            yield version, decode
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def block_fixture(count, proof_bytes):
    sweeps = [sweep(i, 1, proof_bytes) for i in range(count)]
    witness_root = merkle([bytes(32)] + [hash256(wire) for _, wire in sweeps])
    cb = coinbase(hash256(witness_root + bytes(32)))
    transactions = [cb, *sweeps]
    root = merkle([hash256(base) for base, _ in transactions])
    header = struct.pack('<I', 4) + bytes(32) + root + bytes(12)
    prefix = header + compact(len(transactions))
    stripped = prefix + b''.join(base for base, _ in transactions)
    wire = prefix + b''.join(full for _, full in transactions)
    return weight((stripped, wire)), hashlib.sha256(wire).hexdigest()


def solver_result(predicate, expected):
    solver = z3.Solver()
    solver.add(predicate)
    actual = solver.check()
    require(actual == expected, f'expected {expected}, got {actual}')
    return str(actual)


def replay_formal():
    # These repository entry points cover external PQ frame sizes and original OTS key references.
    from sys import executable
    names = ['release_pq_frame_overhead_z3.py', 'release_ots_key_reference_scope_z3.py']
    rows = {}
    for name in names:
        path = Path(__file__).with_name(name)
        run = subprocess.run([executable, str(path)], cwd=ROOT, capture_output=True, text=True, timeout=180)
        if run.returncode:
            raise RuntimeError(f'{name} exited {run.returncode}: {run.stderr[-1200:]} {run.stdout[-1200:]}')
        receipt = json.loads(run.stdout.strip().splitlines()[-1])
        if name == names[0]:
            schemes = receipt['schemes']
            expected = {'Falcon-padded-512': 1570, 'ML-DSA-44': 3739, 'SQIsign-p324-3': 286}
            require(all(schemes[k]['verified_frame_bytes'] == v for k, v in expected.items()), 'external frame replay drift')
        else:
            require(receipt['admitted_key_counts_for_distinct_digests'] == [16] and receipt['distinct_fixture_digests'] == 16, 'OTS scope replay drift')
        rows[name] = {'source_sha256': hashlib.sha256(path.read_bytes()).hexdigest(), 'receipt': receipt}
    return rows


def archive(section):
    path = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = path.read_bytes()
    addition = (TAG + '\n' + section.strip() + '\n').encode()
    if TAG.encode() in before:
        require(before.count(TAG.encode()) == 1 and addition in before, 'existing archival receipt differs')
        return 'already recorded'
    with tempfile.TemporaryDirectory(dir=path.parent, prefix='sr2-archive-') as out:
        # Keep source beside the original so relative Typst imports and images still resolve.
        with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as temp:
            candidate = Path(temp.name)
        try:
            candidate.write_bytes(before.rstrip(b'\r\n') + b'\n\n' + addition)
            pdf = Path(out) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True, timeout=180)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'missing typeset draft')
            require(path.read_bytes() == before, 'archive changed during verification; retry against current draft')
            os.chmod(candidate, stat.S_IMODE(path.stat().st_mode))
            os.replace(candidate, path)
        finally:
            candidate.unlink(missing_ok=True)
    return 'typeset and recorded'


def main():
    release = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(hashlib.sha256(release.read_bytes()).hexdigest() == V07, 'public v0.7 digest mismatch')
    replays = replay_formal()
    with core() as (version, decode):
        cb_wu = decode(coinbase(bytes(32)))
        observed = {n: decode(sweep(0, n, 30_000)) for n in (1, 8, 64)}
        require(observed == {1: 30_472, 8: 31_802, 64: 42_442}, 'Turn 1040 transaction replay differs')
        for p in (252, 253, 30_778, 65_535, 65_536):
            require(decode(sweep(0, 1, p)) == p + 469 + len(compact(p)), 'proof length prefix mismatch')
        require(decode(sweep(0, 253, 30_000)) - decode(sweep(0, 252, 30_000)) == 198, 'input-count CompactSize transition')
    overhead = 4 * (80 + len(compact(129))) + cb_wu
    fixed = observed[1] - 30_000
    cap = (LIMIT - overhead) // 128 - fixed
    p = z3.Int('serialized_proof_bytes')
    prefix_len = z3.If(p < 253, 1, z3.If(p <= 65535, 3, z3.If(p < 2**32, 5, 9)))
    total = overhead + 128 * (p + fixed - 3 + prefix_len)
    certificates = {
        'larger_proof_fits_profile': solver_result(z3.And(p > cap, p < 2**64, total <= LIMIT), z3.unsat),
        'boundary_fits_profile': solver_result(z3.And(p == cap, total <= LIMIT), z3.sat),
        'old_boundary_fits_even_with_header_only': solver_result(z3.And(p == 30778, 4 * 80 + 128 * (p + fixed) <= LIMIT), z3.unsat),
    }
    max_sweeps = (LIMIT - overhead) // observed[1]
    require(len(compact(max_sweeps + 1)) == len(compact(max_sweeps + 2)) == 1, 'block count prefix changed')
    rows = []
    for count, size, fits in [(128, cap, True), (128, cap + 1, False), (128, 30778, False), (max_sweeps, 30000, True), (max_sweeps + 1, 30000, False)]:
        wu, digest = block_fixture(count, size)
        require(wu == overhead + count * (fixed + size) and (wu <= LIMIT) == fits, 'serialized block disagrees with solver boundary')
        rows.append({'sweeps': count, 'proof_bytes': size, 'block_wu': wu, 'fits_weight': fits, 'fixture_sha256': digest})
    require(max_sweeps == 131, 'activation-target count changed')
    section = f'''= SIT-BIP-0501 R2: block space for seed recovery

At a proof length of 30,778 bytes, each single-input BIP-86 sweep weighs 31,250 WU. A set of 128 consumes the entire 4,000,000 WU before a miner adds the header or coinbase. Turn 1040's transaction weights reproduce at one, eight and 64 inputs: {observed[1]:,}, {observed[8]:,} and {observed[64]:,} WU respectively with a 30,000-byte proof.

For a block at height 1,000,000, the measured coinbase weighs {cb_wu:,} WU. It carries a minimal height script, one Taproot payout, one witness commitment and a 32-byte reserved value. The header, transaction count and coinbase together cost {overhead:,} WU. With this layout the largest proof that permits 128 single-input sweeps is {cap:,} bytes. One additional byte per proof exceeds the block limit. The 30,000-byte activation target permits {max_sweeps} such transactions in an otherwise empty block. Miner coinbase data and other transactions consume part of that space.

Proof fields in these weight fixtures contain placeholder bytes. Turn 1037 separately measured a 3,140,293-byte proof for the full master HMAC relation with a reversed final round, down from 3,168,069 bytes in its paired forward circuit. Obtaining a transaction-bound recovery proof within the activation target and preserving access for holders across the proposed signature sunset remain open release conditions.'''
    result = {'status': 'PASS', 'core': version, 'public_v07_sha256': V07, 'core_transaction_wu_at_30000': observed, 'coinbase_wu': cb_wu, 'block_overhead_wu': overhead, 'max_proof_for_128_in_profile': cap, 'z3': certificates, 'serialized_blocks': rows, 'repository_replays': replays, 'scope': 'BIP-141 serialization and weight only. Synthetic outpoints, record contents, proof strings and header. No proof validation, mining, relay or sunset authorization is asserted.'}
    result['archive'] = archive(section)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
