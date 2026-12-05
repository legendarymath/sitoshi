"""Measure cross-role funding bytes on mined, ordinary Taproot transactions.

The stripped-byte comparison models the two body maps in SIT-BIP-0103 R9.
Signed-byte totals measure the same inventory when an archive carries witnesses.
All totals exclude request framing, proofs and signer state. No PQ activation is required.
"""

import argparse
import base64
from contextlib import contextmanager
from decimal import Decimal
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_chained_funding_body_bytes.json'
VERIFY = 'python3 implementation/regtest/sweep_chained_funding_body_bytes.py'
WIDTHS = (1, 4, 32)
DEPOSITS = 32
COIN = 100_000_000
DEPOSIT = 1_000_000
FEE = 1_000


def require(condition, message):
    if not condition:
        raise ValueError(message)


def tx_hash(raw):
    return hashlib.sha256(hashlib.sha256(raw).digest()).digest()[::-1].hex()


def amount(sats):
    return format(Decimal(sats) / COIN, '.8f')


def bitcoind():
    configured = os.environ.get('BITCOIND', 'bitcoind')
    found = shutil.which(configured)
    if found:
        return found
    for directory in ('/opt', '/workspace', '/root/.local'):
        for candidate in Path(directory).glob('**/bin/bitcoind'):
            if candidate.is_file() and os.access(candidate, os.X_OK):
                return str(candidate)
    raise FileNotFoundError('Set BITCOIND to the installed Core daemon')


@contextmanager
def node():
    with tempfile.TemporaryDirectory(prefix='sitoshi-chain-bytes-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        cookie = Path(datadir) / 'regtest' / '.cookie'
        args = [bitcoind(), '-regtest', '-server=1', '-listen=0', '-connect=0',
                '-dnsseed=0', '-printtoconsole=0', f'-datadir={datadir}',
                f'-rpcport={port}', '-rpcbind=127.0.0.1']
        process = subprocess.Popen(args, stdout=subprocess.DEVNULL)

        def rpc(method, *params):
            auth = base64.b64encode(cookie.read_bytes().strip()).decode()
            payload = json.dumps({'id': 1, 'method': method, 'params': params}).encode()
            request = Request(f'http://127.0.0.1:{port}/', data=payload,
                              headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            try:
                with urlopen(request, timeout=60) as response:
                    reply = json.load(response, parse_float=Decimal)
            except HTTPError as error:
                raise RuntimeError(f'{method}: {error.read().decode()}') from error
            if reply.get('error'):
                raise RuntimeError(f'{method}: {reply["error"]}')
            return reply['result']

        try:
            deadline = time.monotonic() + 60
            while True:
                require(process.poll() is None, 'bitcoind exited during startup')
                try:
                    rpc('getblockcount')
                    break
                except (FileNotFoundError, URLError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.15)
            yield rpc
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


def signed_spend(rpc, bodies, parent, index, outputs):
    stripped = rpc('createrawtransaction', [{'txid': parent, 'vout': index}], outputs)
    signed = rpc('signrawtransactionwithwallet', stripped)
    require(signed['complete'], 'wallet failed to sign a fixture input')
    full = signed['hex']
    decoded = rpc('decoderawtransaction', full)
    txid = tx_hash(bytes.fromhex(stripped))
    require(decoded['txid'] == txid and decoded['hash'] == tx_hash(bytes.fromhex(full)), 'Core transaction ID mismatch')
    require(len(decoded['vin']) == 1 and decoded['vin'][0]['txinwitness'], 'expected a witnessed input')
    require(decoded['weight'] == (3 * len(stripped) + len(full)) // 2, 'Core weight mismatch')
    require(txid not in bodies and rpc('sendrawtransaction', full) == txid, 'broadcast mismatch')
    bodies[txid] = {'stripped_hex': stripped, 'signed_hex': full, 'core_weight_wu': decoded['weight']}
    return txid


def mine_batch(rpc, miner, txids, blocks):
    block = rpc('generatetoaddress', 1, miner)[0]
    mined = set(rpc('getblock', block, 1)['tx'])
    require(set(txids) <= mined, 'fixture transactions missing from the mined block')
    blocks[block] = list(txids)


def collect(rpc):
    rpc('createwallet', 'chainbytes')
    def address():
        return rpc('getnewaddress', '', 'bech32m')

    miner, deposit, change = address(), address(), address()
    deposit_script = rpc('getaddressinfo', deposit)['scriptPubKey']
    rpc('generatetoaddress', 101, miner)
    coin = next(c for c in rpc('listunspent', 101) if c['spendable'] and c['amount'] >= 38)
    bodies, blocks, layouts = {}, {}, []
    outputs = [{address(): amount(COIN)} for _ in range(sum(WIDTHS))]
    remainder = int(coin['amount'] * COIN) - len(outputs) * COIN - 10_000
    outputs.append({change: amount(remainder)})
    split = signed_spend(rpc, bodies, coin['txid'], coin['vout'], outputs)
    mine_batch(rpc, miner, [split], blocks)
    first_slot = 0
    for width in WIDTHS:
        tips = [(split, first_slot + i, COIN) for i in range(width)]
        first_slot += width
        roots, pending = [], []
        depth = DEPOSITS // width
        for level in range(depth):
            next_tips = []
            for parent, index, value in tips:
                remaining = value - DEPOSIT - FEE
                outputs = [{deposit: amount(DEPOSIT)}, {change: amount(remaining)}]
                txid = signed_spend(rpc, bodies, parent, index, outputs)
                next_tips.append((txid, 1, remaining))
                roots.append(txid)
                pending.append(txid)
            tips = next_tips
            if (level + 1) % 8 == 0 or level + 1 == depth:
                mine_batch(rpc, miner, pending, blocks)
                pending = []
        for txid in roots:
            utxo = rpc('gettxout', txid, 0, False)
            require(utxo and utxo['confirmations'] >= 1 and utxo['value'] * COIN == DEPOSIT
                    and utxo['scriptPubKey']['hex'] == deposit_script, 'deposit UTXO readback failed')
        layouts.append({'chains': width, 'funding_txids': roots})
    return {'schema': 'sitoshi/chained-funding-body-bytes/1', 'core': rpc('getnetworkinfo')['subversion'],
            'verify_cmd': VERIFY, 'split_txid': split, 'bodies': bodies, 'mined_fixture_txids': blocks,
            'deposit_script_hex': deposit_script, 'deposit_sat': DEPOSIT, 'layouts': layouts,
            'scope': 'Mined Taproot controls. R9 role accounting over stripped bodies. Signed archive totals are a separate comparison. No enrollment verdict, framing or proof bytes.'}


def measure(report):
    bodies = report['bodies']
    split = report['split_txid']
    mined = [txid for batch in report['mined_fixture_txids'].values() for txid in batch]
    require(len(mined) == len(set(mined)) and set(mined) == set(bodies), 'incomplete mining inventory')
    sizes, inputs = {}, {}
    for txid, record in bodies.items():
        raw = bytes.fromhex(record['stripped_hex'])
        full = bytes.fromhex(record['signed_hex'])
        require(tx_hash(raw) == txid and raw[4] == 1 and raw[41] == 0, 'unexpected fixture input')
        require(full[4:6] == b'\x00\x01' and 3 * len(raw) + len(full) == record['core_weight_wu'], 'stored weight mismatch')
        sizes[txid] = {'stripped': len(raw), 'signed': len(full)}
        inputs[txid] = (raw[5:37][::-1].hex(), int.from_bytes(raw[37:41], 'little'))
    require([layout['chains'] for layout in report['layouts']] == list(WIDTHS), 'missing layout')
    rows, seen, used_inputs = [], {split}, set()
    offset = 0
    for layout in report['layouts']:
        width, ordered = layout['chains'], layout['funding_txids']
        funding = set(ordered)
        require(len(ordered) == len(funding) == DEPOSITS and not (funding & seen), 'funding inventory mismatch')
        seen.update(funding)
        for i, txid in enumerate(ordered):
            expected = (split, offset + i) if i < width else (ordered[i - width], 1)
            require(inputs[txid] == expected and expected not in used_inputs, 'wrong or reused funding outpoint')
            used_inputs.add(expected)
        offset += width
        parents = {inputs[txid][0] for txid in funding}
        shared = funding & parents
        require(len(shared) == DEPOSITS - width, 'unexpected cross-role overlap')
        row = {'chains': width, 'depth': DEPOSITS // width, 'funding_bodies': len(funding),
               'parent_bodies': len(parents), 'cross_role_bodies': len(shared)}
        for encoding in ('stripped', 'signed'):
            def total(ids):
                return sum(sizes[txid][encoding] for txid in ids)
            by_role = total(funding) + total(parents)
            distinct = total(funding | parents)
            repeated = total(shared)
            require(by_role - distinct == repeated, 'body-byte reconciliation failed')
            row[encoding + '_bytes'] = {'by_role': by_role, 'distinct': distinct, 'repeated': repeated}
        rows.append(row)
    require(seen == set(bodies), 'unaccounted transaction bodies')
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', type=Path, help='recompute body accounting from a saved dataset')
    args = parser.parse_args()
    if args.replay:
        report = json.loads(args.replay.read_text())
        require(measure(report) == report['rows'], 'saved totals differ from body accounting')
    else:
        with node() as rpc:
            report = collect(rpc)
        report['rows'] = measure(report)
        with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, delete=False) as handle:
            tmp = Path(handle.name)
        try:
            tmp.write_text(json.dumps(report, indent=2) + '\n')
            saved = json.loads(tmp.read_text())
            require(saved['rows'] == measure(saved), 'dataset round trip failed')
            os.replace(tmp, DATASET)
        finally:
            tmp.unlink(missing_ok=True)
    print(json.dumps({'result': 'PASS', 'core': report['core'], 'rows': report['rows'],
                      'dataset': str(args.replay or DATASET.relative_to(ROOT))}))


if __name__ == '__main__':
    main()
