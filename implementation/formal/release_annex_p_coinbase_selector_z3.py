"""Check BIP-141 commitment selection for Annex P against accepted Core blocks."""
import hashlib
import io
import json
import os
from pathlib import Path
import socket
import subprocess
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
V08 = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.8.pdf'
V08_SHA = 'a13db4e347aedf30a487bc180ec117407df5733371c7feb2a6686d872e473ef8'
PREFIX = bytes.fromhex('6a24aa21a9ed')
ZERO = bytes(32)


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def hash256(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def qualifies(script):
    return len(script) >= 38 and script.startswith(PREFIX)


def prove_selection():
    # best is the last qualifying output in [0, end), or -1 for an empty set.
    end, best, j = z3.Ints('end best j')
    matches = z3.Array('matches', z3.IntSort(), z3.BoolSort())

    def invariant(n, b):
        return z3.And(n >= 0, b >= -1, b < n,
                      z3.Implies(b >= 0, matches[b]),
                      z3.ForAll([j], z3.Implies(z3.And(j >= 0, j < n, matches[j]), j <= b)))

    obligations = {
        'empty_prefix': z3.Not(invariant(0, -1)),
        'append_one_output': z3.And(invariant(end, best),
            z3.Not(invariant(end + 1, z3.If(matches[end], end, best))))
    }
    results = {}
    for name, counterexample in obligations.items():
        solver = z3.Solver()
        solver.set(timeout=15000)
        solver.add(counterexample)
        results[name] = str(solver.check())
        require(results[name] == 'unsat', f'{name}: {results[name]}')
    return results


def exact(stream, size):
    data = stream.read(size)
    require(len(data) == size, 'truncated coinbase')
    return data


def small_count(stream):
    # The fixture builder only uses single-byte CompactSize counts and lengths.
    size = exact(stream, 1)[0]
    require(size < 253, 'fixture exceeded one-byte framing')
    return size


def compact(size):
    require(0 <= size < 253, 'fixture exceeded one-byte framing')
    return bytes([size])


def extract_coinbase(raw):
    stream = io.BytesIO(raw)
    version = exact(stream, 4)
    require(exact(stream, 2) == b'\x00\x01', 'expected witness coinbase')
    require(small_count(stream) == 1, 'expected one coinbase input')
    prevout = exact(stream, 36)
    require(prevout == ZERO + b'\xff' * 4, 'expected null coinbase outpoint')
    script = exact(stream, small_count(stream))
    txin = b'\x01' + prevout + compact(len(script)) + script + exact(stream, 4)
    outputs = []
    for _ in range(small_count(stream)):
        value = exact(stream, 8)
        outputs.append((value, exact(stream, small_count(stream))))
    require(small_count(stream) == 1 and small_count(stream) == 32, 'coinbase witness shape')
    reserved = exact(stream, 32)
    locktime = exact(stream, 4)
    require(stream.read() == b'', 'unexpected coinbase suffix')
    return version, txin, outputs, reserved, locktime


def solved_header(original, tx_root):
    header = bytearray(original)
    require(len(header) == 80, 'header length')
    bits = int.from_bytes(header[72:76], 'little')
    require(bits == 0x207fffff, 'expected isolated regtest difficulty')
    target = (bits & 0x007fffff) << (8 * ((bits >> 24) - 3))
    header[36:68] = tx_root
    for nonce in range(1 << 20):
        header[76:80] = nonce.to_bytes(4, 'little')
        if int.from_bytes(hash256(header), 'little') <= target:
            return bytes(header)
    raise RuntimeError('regtest nonce search exhausted')


def accepted_case(rpc, address, count):
    spend_id = rpc('sendtoaddress', address, '0.01')
    payment = bytes.fromhex(rpc('getrawtransaction', spend_id))
    require(payment[4:6] == b'\x00\x01', 'fixture payment must carry witness data')
    template = json.loads(rpc('generateblock', address, json.dumps([spend_id]), 'false'))
    raw = bytes.fromhex(template['hex'])
    require(raw[80:81] == b'\x02' and raw.endswith(payment), 'unexpected block template')
    version, txin, outputs, old_reserved, locktime = extract_coinbase(raw[81:-len(payment)])
    witness_root = hash256(ZERO + hash256(payment))
    old_matches = [s for _, s in outputs if qualifies(s)]
    require(old_matches and old_matches[-1][6:38] == hash256(witness_root + old_reserved),
            'original Core template commitment differs')
    require(all(v == bytes(8) for v, s in outputs if qualifies(s)), 'nonzero commitment value')
    retained = [(v, s) for v, s in outputs if not qualifies(s)]
    reserved = ZERO if count == 1 else hashlib.sha256(f'reserved-{count}'.encode()).digest()
    digest = hash256(witness_root + reserved)
    for index in range(count - 1):
        earlier = hashlib.sha256(f'earlier-{index}'.encode()).digest()
        require(earlier != digest, 'fixture commitments must be distinct')
        retained.append((bytes(8), PREFIX + earlier))
    expected_index = len(retained)
    suffix = b'' if count == 1 else b'\x00\x01'
    retained.append((bytes(8), PREFIX + digest + suffix))
    retained.append((bytes(8), PREFIX + digest[:31]))
    body = txin + compact(len(retained)) + b''.join(v + compact(len(s)) + s for v, s in retained)
    coinbase = version + b'\x00\x01' + body + b'\x01\x20' + reserved + locktime
    cb_txid = hash256(version + body + locktime)
    tx_root = hash256(cb_txid + bytes.fromhex(spend_id)[::-1])
    header = solved_header(raw[:80], tx_root)
    block = header + b'\x02' + coinbase + payment
    result = rpc('submitblock', block.hex())
    require(result in ('', 'null'), f'Core submission result: {result}')
    block_id = hash256(header)[::-1].hex()
    require(rpc('getbestblockhash') == block_id, 'submitted block did not become tip')
    require(bytes.fromhex(rpc('getblock', block_id, '0')) == block, 'Core block readback differs')
    accepted = json.loads(rpc('getblock', block_id, '2'))
    cb, spend = accepted['tx']
    require(cb['txid'] == cb_txid[::-1].hex() and spend['txid'] == spend_id, 'Core txid mismatch')
    require(accepted['merkleroot'] == tx_root[::-1].hex(), 'Core header Merkle root differs')
    require(spend['hash'] == hash256(payment)[::-1].hex(), 'Core payment wtxid differs')
    scripts = [bytes.fromhex(out['scriptPubKey']['hex']) for out in cb['vout']]
    selected = -1
    match_count = 0
    for index, script in enumerate(scripts):
        if qualifies(script):
            selected = index
            match_count += 1
    require(selected == expected_index and match_count == count, 'unexpected output selection')
    require(len(scripts[-1]) == 37 and scripts[-1].startswith(PREFIX), 'near-match lost')
    stack = cb['vin'][0]['txinwitness']
    require(stack == [reserved.hex()], 'Core coinbase witness differs')
    readback_root = hash256(ZERO + bytes.fromhex(spend['hash'])[::-1])
    require(scripts[selected][6:38] == hash256(readback_root + bytes.fromhex(stack[0])),
            'accepted commitment differs from reconstructed commitment')
    return {'qualifying_outputs': count, 'selected_index': selected,
            'selected_script_bytes': len(scripts[selected]), 'reserved_nonzero': reserved != ZERO,
            'accepted_block': block_id, 'header_merkle_root': accepted['merkleroot'],
            'witness_commitment': scripts[selected][6:38].hex()}


def core_replay():
    with tempfile.TemporaryDirectory(prefix='release-annex-selector-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        flags = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
        node = subprocess.Popen(['bitcoind', *flags, '-listen=0', '-connect=0', '-dnsseed=0',
                                 '-fallbackfee=0.0002', '-printtoconsole=0'])

        def rpc(*args):
            return subprocess.check_output(['bitcoin-cli', *flags, *args], text=True, timeout=90).strip()

        try:
            rpc('-rpcwait', '-rpcwaittimeout=45', 'getblockchaininfo')
            core = json.loads(rpc('getnetworkinfo'))['subversion']
            rpc('createwallet', 'selector')
            address = rpc('getnewaddress', '', 'bech32')
            rpc('generatetoaddress', '101', address)
            return {'version': core, 'blocks': [accepted_case(rpc, address, n) for n in (1, 2, 3)]}
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()


def archive(core):
    marker = '// release-annex-p-coinbase-output-selection'
    section = f'''{marker}
== Selecting the Annex P witness commitment

Bitcoin Core {core['version']} accepted three regtest blocks with one, two and three qualifying coinbase outputs. Each contained one witness payment. The receiver selected the highest-index script of at least 38 bytes beginning with `6a24aa21a9ed` and compared bytes 6 through 37, inclusive, with the reconstructed commitment. A 37-byte output with the same prefix followed the selected output in every block. Two blocks also carried trailing bytes in the selected script and a nonzero 32-byte witness reserved value.

The replay matched the transaction Merkle root in each accepted header and the witness commitment in each accepted coinbase. Z3 proved that a forward scan retaining the last qualifying index selects the highest such index for every finite output list. The proof assumes the Boolean qualification predicate. The Core fixtures exercise its byte-level implementation. These checks cover commitment selection during Annex P reconstruction. The council still tracks the Annex P and T-018 vetoes separately.
'''
    original = DRAFT.read_bytes()
    payload = section.encode('utf-8')
    if marker.encode() in original:
        require(original.count(marker.encode()) == 1 and payload in original, 'archive section differs')
        candidate = original
    else:
        candidate = original.rstrip(b'\r\n') + b'\n\n' + payload
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
        staged = Path(stream.name)
    try:
        staged.write_bytes(candidate)
        with tempfile.TemporaryDirectory(prefix='selector-typeset-') as directory:
            pdf = Path(directory) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)],
                           cwd=ROOT, check=True, timeout=150)
            with pdf.open('rb') as rendered:
                require(rendered.read(5) == b'%PDF-', 'private typeset failed')
        require(DRAFT.read_bytes() == original, 'draft changed during verification')
        if candidate != original:
            staged.chmod(DRAFT.stat().st_mode & 0o777)
            os.replace(staged, DRAFT)
    finally:
        staged.unlink(missing_ok=True)


def main():
    require(hashlib.sha256(V08.read_bytes()).hexdigest() == V08_SHA, 'published v0.8 digest differs')
    formal = prove_selection()
    core = core_replay()
    archive(core)
    print(json.dumps({'status': 'PASS', 'z3_version': z3.get_version_string(), 'formal': formal,
                      'core': core, 'v08_sha256': V08_SHA, 'private_typeset': True,
                      'public_release': False}))


if __name__ == '__main__':
    main()
