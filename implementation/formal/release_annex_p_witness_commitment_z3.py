import argparse
import base64
import hashlib
import json
import os
import shutil
import socket
import subprocess
import sys
import tempfile
import time
import urllib.request
from pathlib import Path

import z3


ROOT = Path(__file__).resolve().parents[2]
ARCHIVE_SHA = 'a13db4e347aedf30a487bc180ec117407df5733371c7feb2a6686d872e473ef8'
PRICING = 'specs/drafts/sit_bip_0002_r6_29_1_withdraw_reference_discount.py'
PRICING_SHA = '5f844f4872844b5495e11626ddfd1d54b449ae667d7709bb9d395486362d3ebf'
WIDTHS = (3, 5, 8, 9, 17)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha256d(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def batch_root(leaves, pair):
    row = list(leaves)
    require(row, 'empty witness tree')
    while len(row) > 1:
        if len(row) % 2:
            row.append(row[-1])
        row = [pair(row[i], row[i + 1]) for i in range(0, len(row), 2)]
    return row[0]


def streaming_root(leaves, pair):
    # One completed subtree per occupied height. Children stay in block order.
    frontier = {}
    peak = 0
    for right in leaves:
        height = 0
        while height in frontier:
            right = pair(frontier.pop(height), right)
            height += 1
        frontier[height] = right
        peak = max(peak, len(frontier))
    require(frontier, 'empty witness tree')
    height = min(frontier)
    right = frontier.pop(height)
    for left_height in sorted(frontier):
        while height < left_height:
            right = pair(right, right)
            height += 1
        require(height == left_height, 'subtrees meet at different heights')
        right = pair(frontier.pop(left_height), right)
        height += 1
    return right, peak


def formal_replay():
    digest = z3.BitVecSort(256)
    pair = z3.Function('ordered_parent', digest, digest, digest)
    leaves = [z3.BitVecVal(0, 256)] + [z3.BitVec(f'wtxid_{i}', 256) for i in range(1, 65)]
    for width in range(1, len(leaves) + 1):
        prefix = leaves[:width]
        streamed, peak = streaming_root(iter(prefix), pair)
        solver = z3.Solver()
        solver.add(streamed != batch_root(prefix, pair))
        require(solver.check() == z3.unsat, f'tree disagreement at width {width}')
        require(peak == max(i.bit_count() for i in range(1, width + 1)), 'frontier count')

    # A transaction with one input and one output requires at least 60 stripped bytes.
    # Ignoring common block overhead gives a conservative transaction-count ceiling.
    min_stripped = 4 + 1 + (32 + 4 + 1 + 4) + 1 + (8 + 1) + 4
    max_count = 4_000_000 // (4 * min_stripped)
    max_slots = max(n.bit_count() for n in range(1, max_count + 1))
    prefix_len = z3.BitVec('completed_prefix_length', max_count.bit_length())
    bits = [z3.Extract(i, i, prefix_len) == 1 for i in range(prefix_len.size())]
    solver = z3.Solver()
    solver.add(z3.ULE(prefix_len, max_count), z3.PbGe([(b, 1) for b in bits], max_slots + 1))
    require(solver.check() == z3.unsat, 'occupied-height bound failed')
    return {'uninterpreted_parent_widths_unsat': len(leaves), 'transaction_count_upper_bound': max_count, 'max_occupied_heights_after_append': max_slots, 'retained_digest_payload_B': 32 * max_slots, 'storage_scope': 'Completed subtree digests between appends. Excludes temporary hashes, allocation overhead and transaction storage.'}


def verify_block(rpc, block_hash, expected_txids):
    block = rpc('getblock', [block_hash, 2])
    txs = block['tx']
    require(len(txs) == 1 + len(expected_txids), 'unexpected block width')
    require({tx['txid'] for tx in txs[1:]} == expected_txids, 'mined payment set differs')
    leaves = [bytes(32)]
    for tx in txs[1:]:
        raw = bytes.fromhex(rpc('getrawtransaction', [tx['txid'], False, block_hash]))
        wtxid = sha256d(raw)
        require(wtxid[::-1].hex() == tx['hash'], 'full-wire digest differs from Core wtxid')
        require(tx['txid'] != tx['hash'], 'payment fixture lacked witness data')
        leaves.append(wtxid)
    coinbase = txs[0]
    witness = coinbase['vin'][0]['txinwitness']
    require(len(witness) == 1 and len(bytes.fromhex(witness[0])) == 32, 'coinbase reserved value')
    prefix = bytes.fromhex('6a24aa21a9ed')
    outputs = [bytes.fromhex(out['scriptPubKey']['hex']) for out in coinbase['vout']]
    commitments = [out[6:38] for out in outputs if len(out) >= 38 and out.startswith(prefix)]
    require(commitments, 'missing commitment in mined coinbase')
    calls = 0

    def counted_parent(left, right):
        nonlocal calls
        calls += 1
        return sha256d(left + right)

    streamed, peak = streaming_root(iter(leaves), counted_parent)
    require(streamed == batch_root(leaves, lambda a, b: sha256d(a + b)), 'batch root mismatch')
    calculated = sha256d(streamed + bytes.fromhex(witness[0]))
    require(calculated == commitments[-1], 'witness commitment differs from mined coinbase')
    return {'transactions': len(txs), 'payment_wtxids_checked': len(expected_txids), 'stream_parent_hashes': calls, 'peak_occupied_heights': peak, 'coinbase_commitment': calculated.hex()}


def regtest_replay():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    require(binary, 'bitcoind absent from PATH and BITCOIND unset')
    with tempfile.TemporaryDirectory(prefix='release-witness-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = [binary, '-regtest', f'-datadir={tmp}', f'-rpcport={port}', '-listen=0', '-networkactive=0', '-server=1', '-fallbackfee=0.0002', '-printtoconsole=0']
        node = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        cookie = Path(tmp) / 'regtest' / '.cookie'

        def rpc(method, params=(), wallet=False):
            path = '/wallet/release05' if wallet else '/'
            auth = base64.b64encode(cookie.read_bytes().strip()).decode('ascii')
            body = json.dumps({'jsonrpc': '1.0', 'id': 'release05', 'method': method, 'params': list(params)}).encode()
            request = urllib.request.Request(f'http://127.0.0.1:{port}{path}', data=body, headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            with urllib.request.urlopen(request, timeout=60) as response:
                reply = json.load(response)
            require(reply.get('error') is None, f'{method} returned {reply.get("error")}')
            return reply['result']

        try:
            deadline = time.monotonic() + 45
            while True:
                require(node.poll() is None, 'private bitcoind exited during startup')
                try:
                    info = rpc('getblockchaininfo')
                    break
                except OSError:
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.15)
            require(info['chain'] == 'regtest' and info['blocks'] == 0, 'expected a fresh private regtest')
            version = rpc('getnetworkinfo')['subversion']
            rpc('createwallet', ['release05'])
            miner = rpc('getnewaddress', ['', 'bech32'], True)
            rpc('generatetoaddress', [120, miner])
            rows = []
            for width in WIDTHS:
                txids = set()
                for _ in range(width - 1):
                    destination = rpc('getnewaddress', ['', 'bech32'], True)
                    txids.add(rpc('sendtoaddress', [destination, 0.01], True))
                require(len(txids) == width - 1, 'duplicate fixture payment')
                block_hash, = rpc('generatetoaddress', [1, miner])
                rows.append(verify_block(rpc, block_hash, txids))
            return {'bitcoin_core': version, 'blocks': rows}
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()


def replay_pricing():
    source = ROOT / PRICING
    require(hashlib.sha256(source.read_bytes()).hexdigest() == PRICING_SHA, 'R6.29.1 source pin changed')
    run = subprocess.run([sys.executable, '-B', str(source)], cwd=ROOT, text=True, capture_output=True, timeout=90)
    require(run.returncode == 0 and 'PASS: R6.29' in run.stdout, 'R6.29.1 replay failed: ' + (run.stderr + run.stdout)[-1200:])


def record_draft(formal, core):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    start = '// BEGIN RELEASE05 WITNESS COMMITMENT REPLAY'
    end = '// END RELEASE05 WITNESS COMMITMENT REPLAY'
    text = original.decode('utf-8')
    require(text.count(start) == text.count(end) and text.count(start) <= 1, 'ambiguous draft markers')
    rows = core['blocks']
    sizes = ', '.join(str(row['transactions']) for row in rows)
    section = '\n'.join([start, '== Checking the witness commitment after relay reconstruction', '', f'Bitcoin Core mined five private regtest blocks with {sizes} transactions including coinbase. The replay hashed the full serialized bytes of all {sum(r["payment_wtxids_checked"] for r in rows)} witness payments in block order, used the zero coinbase leaf, and matched the commitment in every mined coinbase. The fixtures exercise the final commitment check on ordinary SegWit payments. Annex P reference decoding, cycle rejection, cache privacy and receiver fallback remain under review.', '', f'For every tree width from 1 through {formal["uninterpreted_parent_widths_unsat"]}, Z3 found that batch and streaming evaluation give the same root for arbitrary transaction digests and an arbitrary ordered parent function. With the conservative ceiling of {formal["transaction_count_upper_bound"]:,} transactions, the streaming frontier retains at most {formal["max_occupied_heights_after_append"]} completed digests between appends. This counts digest payload only. Full-node memory and validation latency require separate measurements.', '', 'Turn 1592 cleared the T-005/508 work-ratio claim at the metric level. R6.29.1 retains the 3,256 WU ML-DSA-44 reference charge. Red-Team lifted the R6.29 veto. Annex P and T-018 remain under veto at this checkpoint.', end])
    if start in text:
        before, marked = text.split(start, 1)
        require(end in marked, 'draft markers out of order')
        candidate = before + section + marked.split(end, 1)[1]
    else:
        candidate = text.rstrip() + '\n\n' + section + '\n'
    with tempfile.NamedTemporaryFile(dir=draft.parent, prefix='.release-witness-', suffix='.typ', delete=False) as handle:
        stage = Path(handle.name)
    try:
        stage.write_bytes(candidate.encode('utf-8'))
        stage.chmod(draft.stat().st_mode)
        with tempfile.TemporaryDirectory(prefix='release-typeset-') as tmp:
            pdf = Path(tmp) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(pdf)], cwd=ROOT, check=True, timeout=180)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'private typeset produced no PDF')
        require(draft.read_bytes() == original, 'draft changed during private typeset')
        if candidate.encode('utf-8') != original:
            os.replace(stage, draft)
    finally:
        stage.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    archive = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.8.pdf'
    require(hashlib.sha256(archive.read_bytes()).hexdigest() == ARCHIVE_SHA, 'published v0.8 SHA-256 mismatch')
    replay_pricing()
    formal = formal_replay()
    core = regtest_replay()
    if args.record:
        record_draft(formal, core)
    print(json.dumps({'status': 'PASS', 'formal': formal, 'z3': z3.get_version_string(), 'core': core, 'r6291_replay': 'PASS', 'v08_sha256': ARCHIVE_SHA, 'draft_privately_typeset': args.record, 'public_release': False}))


if __name__ == '__main__':
    main()
