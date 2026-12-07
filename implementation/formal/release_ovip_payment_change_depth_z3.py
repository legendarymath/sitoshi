"""Verify the scope of the OV-Ip first-spend relay ceiling on an isolated Core node."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import urllib.request

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
LIMIT = 400_000
DEPTH0_OVERHEAD = 449  # RT-Q3D.17 one-input, one-P2TR-output accounting convention
MAX_DEPTH = 128
KEY = bytes.fromhex('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
MARKER = '// release-ovip-payment-change-depth-v1'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    raise ValueError('fixture length out of range')


def item(data):
    return compact(len(data)) + data


def output(version, amount):
    program = bytes([0x50 + version, 32]) + KEY
    return amount.to_bytes(8, 'little') + item(program)


def fixture(depth, destination_version, change):
    version = (2).to_bytes(4, 'little')
    txin = bytes.fromhex('11' * 32) + bytes(4) + item(b'') + bytes.fromhex('ffffffff')
    outputs = [output(destination_version, 2000)]
    if change:
        outputs.append(output(1, 1000))
    body = compact(1) + txin + compact(len(outputs)) + b''.join(outputs)
    control = b'\xc0' + KEY + bytes(32 * depth)
    witness = compact(2) + item(b'\x51') + item(control)
    stripped = version + body + bytes(4)
    raw = version + b'\x00\x01' + body + witness + bytes(4)
    return raw.hex(), 3 * len(stripped) + len(raw)


def rpc_batch(url, auth, requests):
    req = urllib.request.Request(url, data=json.dumps(requests).encode(), headers={'Content-Type': 'application/json', 'Authorization': auth})
    with urllib.request.urlopen(req, timeout=30) as reply:
        rows = json.load(reply)
    require(isinstance(rows, list) and len(rows) == len(requests), 'incomplete Core batch')
    results = {}
    for row in rows:
        require(row.get('error') is None and row['id'] not in results, f'Core reply error or duplicate id {row}')
        results[row['id']] = row['result']
    require(set(results) == {r['id'] for r in requests}, 'incorrect Core response ids')
    return results


def core_weights():
    weights = {}
    cases = [(d, v, c) for d in range(MAX_DEPTH + 1) for v in (1, 2) for c in (False, True)]
    with tempfile.TemporaryDirectory(prefix='sitoshi-depth-core-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = ['-regtest', f'-datadir={tmp}', f'-rpcport={port}']
        node = subprocess.Popen(['bitcoind', *args, '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-printtoconsole=0'], stdout=subprocess.DEVNULL)
        try:
            cli = ['bitcoin-cli', *args, '-rpcconnect=127.0.0.1']
            info = json.loads(subprocess.check_output([*cli, '-rpcwait', '-rpcwaittimeout=30', 'getnetworkinfo'], timeout=40))
            cookie = (Path(tmp) / 'regtest/.cookie').read_bytes().strip()
            auth = 'Basic ' + base64.b64encode(cookie).decode()
            for start in range(0, len(cases), 24):
                batch, expected = [], {}
                for i, case in enumerate(cases[start:start + 24], start):
                    raw, expected[i] = fixture(*case)
                    batch.append({'jsonrpc': '1.0', 'id': i, 'method': 'decoderawtransaction', 'params': [raw, True]})
                decoded = rpc_batch(f'http://127.0.0.1:{port}/', auth, batch)
                for i, tx in decoded.items():
                    depth, version, change = cases[i]
                    require(tx['weight'] == expected[i], f'wire weight mismatch at {cases[i]}')
                    require(len(tx['vout']) == 1 + int(change), 'wrong output count')
                    require(len(bytes.fromhex(tx['vin'][0]['txinwitness'][-1])) == 33 + 32 * depth, 'wrong control block length')
                    weights[depth, version, change] = tx['weight']
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()
    return info['subversion'], weights


def overhead(depth, change):
    # The control-block item first needs a three-byte CompactSize at depth 7.
    return DEPTH0_OVERHEAD + 32 * depth + 2 * int(depth >= 7) + 172 * int(change)


def verify_wire(weights):
    base = weights[0, 1, False]
    for (d, v, c), w in weights.items():
        require(w - base == overhead(d, c) - DEPTH0_OVERHEAD, f'Core delta at {(d, v, c)}')
    require(len(weights) == 516, 'incomplete depth grid')
    require(weights[7, 1, False] - weights[6, 1, False] == 34, 'CompactSize transition')
    # Independently reproduce the published RT-Q3D.17 endpoints from Core deltas.
    totals = [399000 + DEPTH0_OVERHEAD + weights[d, 1, False] - base for d in range(129)]
    require(totals[18] == 400027 and [d for d, w in enumerate(totals) if w > LIMIT] == list(range(18, 129)), 'T2412 depth series')
    require(321441 + overhead(128, False) == 325988, 'T2412 baseline endpoint')


def prove_bounds():
    depth, price, admitted, change = z3.Ints('depth price admitted change')
    domain = [depth >= 0, depth <= MAX_DEPTH, change >= 0, change <= 1]
    extra = DEPTH0_OVERHEAD + 32 * depth + z3.If(33 + 32 * depth >= 253, 2, 0) + 172 * change
    ceiling = 395453 - 172 * change
    proofs = {}

    def exclude(name, *terms):
        solver = z3.Solver()
        solver.add(*domain, *terms)
        result = solver.check()
        require(result == z3.unsat, f'{name} returned {result}')
        proofs[name] = str(result)

    exclude('all_depths_fit_at_or_below_the_shape_ceiling', price >= 0, price <= ceiling, price + extra > LIMIT)
    exclude('one_more_wu_fails_at_depth_128', depth == 128, price == ceiling + 1, price + extra <= LIMIT)
    exclude('one_output_ceiling_with_change_fits_exactly_through_depth_122', change == 1, (395453 + extra <= LIMIT) != (depth <= 122))
    # Integer feasibility at 1.2x under the all-depth relay ceiling. This models an
    # admitted work value and neither measures CPU time nor authenticates a report.
    min_price = (5 * admitted + 5) / 6
    exclude('constructive_joint_bound', admitted >= 0, 5 * admitted <= 6 * ceiling, z3.Or(min_price > ceiling, 6 * min_price < 5 * admitted))
    exclude('above_joint_bound_no_price_fits', admitted >= 0, 5 * admitted > 6 * ceiling, price <= ceiling, 6 * price >= 5 * admitted)
    for change_bit, expected in ((False, 395453), (True, 395281)):
        require(LIMIT - max(overhead(d, change_bit) for d in range(129)) == expected, 'incorrect sharp ceiling')
    require([395453 + overhead(d, True) for d in (122, 123)] == [399980, 400012], 'change endpoints')
    return proofs


def check_release():
    name = 'Sitoshi-PQ-BTC-v1.3.pdf'
    digest = hashlib.sha256((RELEASES / name).read_bytes()).hexdigest()
    lines = (RELEASES / 'SHA256SUMS.txt').read_text().splitlines()
    require(digest == PUBLIC_HASH and any(name in line and digest in line for line in lines), 'public v1.3 digest or manifest mismatch')
    return digest


NOTE = '''
// release-ovip-payment-change-depth-v1
== OV-Ip first spends with a change output

The 395,453 WU ceiling proposed in RT-Q3D.17 allows a one-input payment with one Taproot output to reach exactly 400,000 WU at Taproot depth 128. Its accounting assigns 449 WU of overhead at depth zero. Each path node adds 32 WU, and the control-block length prefix adds another 2 WU starting at depth 7. Bitcoin Core reproduced those serialization differences at every depth from 0 through 128. A 32-byte version-2 destination, as used for the BIP-360 output in this comparison, had the same serialized weight as the Taproot destination.

A second Taproot output for change adds 43 stripped bytes, or 172 WU. At a first-spend charge of 395,453 WU, this payment weighs 399,980 WU at depth 122 and 400,012 WU at depth 123. For this two-output template the highest charge that fits at every depth is 395,281 WU. The one-output payment remains available at the higher ceiling. These figures describe the transaction-weight portion of relay policy. Other inputs, output scripts and wallet fee choices can change the result.

Z2 passed its stateful intake replay at Turn 2415 and retained the 399,000 WU ceiling. RT-Q3D.18 passed its separate Z1 replay at Turn 2419. The 395,453 WU ceiling remains a proposed correction. The two-output calculation supplies wallet sizing guidance. Adoption of a corrected intake rule, independent cross-CPU receipts for the seven enabled rows and Red-Team clearance remain open at this checkpoint.
'''


def update_draft():
    before = DRAFT.read_bytes()
    note = NOTE.replace('\n', '\r\n' if b'\r\n' in before else '\n').encode()
    if MARKER.encode() in before:
        require(before.count(MARKER.encode()) == 1 and note in before, 'existing archival section differs')
        return 'already present'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        candidate = Path(tmp) / DRAFT.name
        # Typst resolves includes relative to the source. Stage the source beside the draft.
        with tempfile.NamedTemporaryFile(suffix='.typ', dir=DRAFT.parent, delete=False) as staged:
            path = Path(staged.name)
        try:
            path.write_bytes(before + note)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(candidate.with_suffix('.pdf'))], cwd=ROOT, check=True)
            require(DRAFT.read_bytes() == before, 'draft changed during proof replay')
            shutil.copymode(DRAFT, path)
            os.replace(path, DRAFT)
        finally:
            path.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    core, weights = core_weights()
    verify_wire(weights)
    proofs = prove_bounds()
    digest = check_release()
    draft = update_draft() if args.update_draft else 'verification only'
    print(json.dumps({'status': 'PASS', 'bitcoin_core': core, 'z3': z3.get_version_string(), 'core_decodes': len(weights), 'depth0_overhead_from_rt_q3d17_wu': DEPTH0_OVERHEAD, 'one_output_ceiling_wu': 395453, 'two_output_ceiling_wu': 395281, 'with_change_at_depth_122_and_123_wu': [395453 + overhead(d, True) for d in (122, 123)], 'proofs': proofs, 'public_v13_sha256': digest, 'draft': draft, 'scope': 'Core decoded serialization fixtures. Absolute charged weights use the RT-Q3D.17 baseline. No mempool admission, signature validity or cross-CPU timing was tested.'}, indent=2))


if __name__ == '__main__':
    main()
