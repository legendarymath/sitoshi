"""Verify the evidence a gap-limited restore needs after ordinary spending.

Run with --archive to install the verified paragraph after a private Typst build.
Uses two fresh wallets on an isolated regtest node. No network peers are used.
"""
import argparse
import hashlib
import json
import os
import re
import socket
import stat
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path

import z3


ROOT = Path(__file__).resolve().parents[2]
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
VALUE = Decimal('0.01000000')
TAP_EPOCHS = (0, 3, 6, 9)
TREE_EPOCHS = (0, 1, 5, 31, 63)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def formal():
    results = {}

    def check(name, conditions, expected):
        solver = z3.Solver()
        solver.set(timeout=5000)
        solver.add(*conditions)
        result = solver.check()
        require(result == expected, f'{name}: {result}, expected {expected}')
        results[name] = str(result)

    # Induction step. A reached historical funding epoch is the predecessor.
    # The scan processes the next epoch before incrementing its miss counter.
    last, funded, issued = z3.Ints('last funded issued')
    caps = [last >= 0, last <= funded, funded < issued,
            issued - funded <= 3, issued - last <= 6]
    check('eligible_step_exists', caps, z3.sat)
    check('six_misses_before_eligible_successor', caps + [issued - last - 1 >= 6], z3.unsat)
    check('five_misses_before_eligible_successor', caps + [issued - last - 1 >= 5], z3.sat)

    # For a typical output scan the lookup key is the whole scriptPubKey.
    # Prove that tracking the v1 and v2 carriers together preserves identity.
    x, y = z3.BitVecs('x y', 256)
    def script(prefix, payload):
        return z3.Concat(z3.BitVecVal(prefix, 16), payload)
    check('v2_program_alias', [x != y, script(0x5220, x) == script(0x5220, y)], z3.unsat)
    check('v1_v2_script_alias', [script(0x5120, x) == script(0x5220, y)], z3.unsat)
    return results


def tagged_hash(tag, data):
    prefix = hashlib.sha256(tag).digest()
    return hashlib.sha256(prefix + prefix + data).digest()


def tree_script(epoch, key):
    # A single TapLeaf. Push and drop an index, then check a real x-only key.
    leaf = b'\x04' + epoch.to_bytes(4, 'little') + b'\x75\x20' + key + b'\xac'
    root = tagged_hash(b'TapLeaf', b'\xc0' + bytes([len(leaf)]) + leaf)
    return '5220' + root.hex()


def gap_scan(hits, width, limit):
    misses = 0
    found = []
    for epoch in range(width):
        if epoch in hits:
            found.append(epoch)
            misses = 0
        else:
            misses += 1
            if misses == limit:
                return found, epoch
    return found, width - 1


def exercise_node(rpc):
    rpc('createwallet', 'payer')
    rpc('createwallet', 'receiver')
    miner = rpc('getnewaddress', wallet='payer')
    rpc('generatetoaddress', 101, miner)
    start = rpc('getblockcount') + 1
    tap_addresses = [rpc('getnewaddress', '', 'bech32m', wallet='receiver') for _ in range(10)]
    tap = [rpc('getaddressinfo', a, wallet='receiver')['scriptPubKey'] for a in tap_addresses]
    require(all(len(s) == 68 and s.startswith('5120') for s in tap), 'Taproot fixture')
    key = bytes.fromhex(tap[0][4:])
    tree = [tree_script(i, key) for i in range(64)]
    scripts = {s: ('tap', i) for i, s in enumerate(tap)}
    scripts.update({s: ('tree', i) for i, s in enumerate(tree)})
    require(len(scripts) == 74, 'distinct watch scripts')
    destinations = {tap_addresses[i]: float(VALUE) for i in TAP_EPOCHS}
    for i in TREE_EPOCHS:
        address = rpc('decodescript', tree[i])['address']
        require(rpc('validateaddress', address)['scriptPubKey'] == tree[i], 'v2 address round trip')
        destinations[address] = float(VALUE)
    funding = rpc('sendmany', '', destinations, wallet='payer')
    funding_block = rpc('generatetoaddress', 1, miner)[0]
    descriptors = ['raw(' + s + ')' for s in scripts]

    def outputs(blockhash):
        records = {}
        for tx in rpc('getblock', blockhash, 2)['tx']:
            for out in tx['vout']:
                s = out['scriptPubKey']['hex']
                if s in scripts:
                    records[(tx['txid'], out['n'])] = (scripts[s], Decimal(str(out['value'])))
        return records

    def live():
        scan = rpc('scantxoutset', 'start', descriptors)
        require(scan['success'], 'incomplete UTXO scan')
        return {(u['txid'], u['vout']): (scripts[u['scriptPubKey']], Decimal(str(u['amount'])))
                for u in scan['unspents']}

    expected = outputs(funding_block)
    labels = {('tap', i) for i in TAP_EPOCHS} | {('tree', i) for i in TREE_EPOCHS}
    require(len(expected) == len(labels) and {v[0] for v in expected.values()} == labels,
            'exact initial funding labels')
    require(all(k[0] == funding and amount == VALUE for k, (_, amount) in expected.items()),
            'initial funding txid and amounts')
    require(live() == expected, 'initial UTXO scan differs from mined outputs')
    middle = {k for k, (label, _) in expected.items() if label in {('tap', 3), ('tap', 6)}}
    require(len(middle) == 2, 'exactly two bridge outputs')
    inputs = [{'txid': txid, 'vout': n} for txid, n in sorted(middle)]
    destination = rpc('getnewaddress', wallet='payer')
    raw = rpc('createrawtransaction', inputs, {destination: 0.01999})
    signed = rpc('signrawtransactionwithwallet', raw, wallet='receiver')
    require(signed['complete'], 'receiver signatures')
    spend = rpc('sendrawtransaction', signed['hex'])
    spend_block = rpc('generatetoaddress', 1, miner)[0]
    require(spend in rpc('getblock', spend_block, 1)['tx'], 'ordinary spend confirmed')
    end = rpc('getblockcount')
    current = live()
    require(current == {k: v for k, v in expected.items() if k not in middle}, 'post-spend UTXOs')

    deadline = time.monotonic() + 30
    while True:
        info = rpc('getindexinfo').get('basic block filter index', {})
        if info.get('synced') and info.get('best_block_height') == end:
            break
        require(time.monotonic() < deadline, 'block filter index failed to catch up')
        time.sleep(0.1)
    matches = rpc('scanblocks', 'start', descriptors, start, end, 'basic')
    require(matches['completed'] and matches['from_height'] == start and matches['to_height'] == end,
            'incomplete historical scan')
    blocks = set(matches['relevant_blocks'])
    require(blocks == {funding_block, spend_block}, 'funding and spend-only blocks must both match')
    history = {}
    for blockhash in blocks:
        history.update(outputs(blockhash))
    require(history == expected and not outputs(spend_block), 'historical outpoint reconstruction')
    def epochs(records, carrier):
        return sorted(i for (kind, i), _ in records.values() if kind == carrier)
    history_tap = epochs(history, 'tap')
    live_tap = epochs(current, 'tap')
    restored_history = gap_scan(history_tap, len(tap), 6)
    restored_live = gap_scan(live_tap, len(tap), 6)
    require(restored_history[0] == list(TAP_EPOCHS), 'historical gap scan')
    require(restored_live == ([0], 6) and 9 in live_tap, 'live gap scan and surviving epoch 9')
    tree_result = epochs(current, 'tree')
    require(tree_result == list(TREE_EPOCHS), 'Turn 1423 width-64 funded set')
    return {'core_version': rpc('getnetworkinfo')['version'], 'live_tap_epochs': live_tap,
            'historical_tap_epochs': history_tap, 'gap6_history_found': restored_history[0],
            'gap6_live_found': restored_live[0], 'gap6_live_stop': restored_live[1],
            'filter_blocks': len(blocks), 'funding_blocks': 1, 'v2_width': len(tree),
            'v2_funded_epochs': tree_result, 'sats_per_output': int(VALUE * 100000000)}


def regtest():
    with tempfile.TemporaryDirectory(prefix='release-history-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        flags = ['-regtest', '-datadir=' + datadir, '-rpcport=' + str(port)]
        with tempfile.TemporaryFile() as log:
            node = subprocess.Popen(['bitcoind', *flags, '-server=1', '-listen=0', '-connect=0',
                                     '-discover=0', '-dnsseed=0', '-blockfilterindex=basic',
                                     '-fallbackfee=0.0002'], stdout=log, stderr=log)
            def rpc(method, *args, wallet=None, startup=False):
                cmd = ['bitcoin-cli', *flags]
                if startup:
                    cmd.extend(['-rpcwait', '-rpcwaittimeout=30'])
                if wallet:
                    cmd.append('-rpcwallet=' + wallet)
                cmd.extend([method, *(v if isinstance(v, str) else json.dumps(v) for v in args)])
                proc = subprocess.run(cmd, capture_output=True, text=True, timeout=45)
                if proc.returncode:
                    raise RuntimeError(f'{method}: {proc.stderr.strip()}')
                raw = proc.stdout.strip()
                try:
                    return json.loads(raw, parse_float=Decimal)
                except ValueError:
                    return raw
            try:
                require(rpc('getblockchaininfo', startup=True)['chain'] == 'regtest', 'isolated chain')
                return exercise_node(rpc)
            finally:
                if node.poll() is None:
                    try:
                        rpc('stop')
                    finally:
                        try:
                            node.wait(timeout=15)
                        except subprocess.TimeoutExpired:
                            node.kill()
                            node.wait()


def releases():
    directory = ROOT / 'specs/releases'
    lines = (directory / 'SHA256SUMS.txt').read_text().splitlines()
    hashes = {}
    for n in range(1, 8):
        name = f'Sitoshi-PQ-BTC-v0.{n}.pdf'
        digest = hashlib.sha256((directory / name).read_bytes()).hexdigest()
        rows = [line for line in lines if name in line]
        require(len(rows) == 1 and digest in re.findall(r'\b[0-9a-fA-F]{64}\b', rows[0].lower()), name)
        hashes[name] = digest
    require(hashes['Sitoshi-PQ-BTC-v0.7.pdf'] == V07, 'published v0.7 identity')
    return hashes


def archive():
    path = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = path.read_bytes()
    start = '// BEGIN RELEASE-0413-SPENT-FUNDING-HISTORY'
    finish = '// END RELEASE-0413-SPENT-FUNDING-HISTORY'
    paragraph = '''== Which funding records must a restored wallet see?

Turn 1433's six-miss bound assumes the restore can reach the earlier funding epoch used to authorize each later opening. The induction step is conditional: an issued epoch at most six positions beyond a reached historical payment has at most five intervening misses. Bitcoin Core's current UTXO set drops outputs once they are spent.

In a fresh regtest wallet, epochs 0, 3, 6 and 9 each received 1,000,000 sat. The owner spent epochs 3 and 6 in one confirmed transaction. A current-UTXO scan found 0 and 9 across the supplied range. Applying the six-miss stopping rule to those same results stopped at epoch 6 and missed the unspent payment at 9. A scan of basic block filters matched both the funding block and the later spend block. Reading the matching blocks and checking their created outputs recovered all four historical payments and reached epoch 9.

The separate 64-script native-v2 control recovered the exact outpoints at epochs 0, 1, 5, 31 and 63, reproducing the funded indices in Turn 1423. This fixture tests discovery for one supplied watch list. Recovery from a seed also requires deriving that list and covering the relevant active-chain history. A historical scan cannot recover a funding transaction removed from that chain. R87-F3 remains open for council review.'''
    newline = '\r\n' if b'\r\n' in original else '\n'
    block = (start + '\n' + paragraph + '\n' + finish).replace('\n', newline).encode()
    first, last = start.encode(), finish.encode()
    require(original.count(first) == original.count(last) <= 1, 'archive markers')
    if first in original:
        a, b = original.index(first), original.index(last)
        require(a < b, 'archive marker order')
        candidate = original[:a] + block + original[b + len(last):]
    else:
        candidate = original + (newline * 2).encode() + block + newline.encode()
    with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as stream:
        staged = Path(stream.name)
        stream.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)],
                           check=True, cwd=ROOT, timeout=90)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'private PDF signature')
        require(path.read_bytes() == original, 'archive changed during private build')
        if candidate != original:
            os.chmod(staged, stat.S_IMODE(path.stat().st_mode))
            os.replace(staged, path)
    finally:
        staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    proofs = formal()
    measurements = regtest()
    hashes = releases()
    if args.archive:
        archive()
    print(json.dumps({'status': 'PASS', 'z3_version': z3.get_version_string(), 'proofs': proofs,
                      'regtest': measurements, 'release_sha256': hashes,
                      'archive_private_build': args.archive}, sort_keys=True))


if __name__ == '__main__':
    main()
