"""Exercise a coordinated two-wallet S22 preflight with Bitcoin Core Taproot PSBTs."""

import base64
import hashlib
import http.client
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time


WALLETS = ('alice', 'bob')
ORDERS = (WALLETS, tuple(reversed(WALLETS)))
DATASET = 'benchmarks/sweep_mixed_wallet_release_barrier.json'


class Core:
    def __init__(self, directory, port):
        self.cookie = directory / 'regtest' / '.cookie'
        self.port = port

    def call(self, method, *params, wallet=None):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        path = '/wallet/' + wallet if wallet else '/'
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=60)
        try:
            body = json.dumps({'jsonrpc': '1.0', 'id': 'bench', 'method': method, 'params': params})
            conn.request('POST', path, body, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            reply = json.loads(conn.getresponse().read())
        finally:
            conn.close()
        if reply['error'] is not None:
            raise RuntimeError(f"{method}: {reply['error']}")
        return reply['result']


def new_address(core, wallet):
    return core.call('getnewaddress', '', 'bech32m', wallet=wallet)


def recognition_window(core, wallet):
    entries = core.call('listdescriptors', False, wallet=wallet)['descriptors']
    taproot = [item for item in entries if item['active'] and item['desc'].startswith('tr(')]
    assert len(taproot) == 2 and {d['internal'] for d in taproot} == {False, True}
    owned = set()
    for item in taproot:
        owned.update(core.call('deriveaddresses', item['desc'], [0, 1023]))
    assert len(owned) == 2048
    return owned


def output_number(decoded, address):
    indexes = [o['n'] for o in decoded['vout'] if o['scriptPubKey'].get('address') == address]
    assert len(indexes) == 1
    return indexes[0]


def authenticated(core, archive, txid):
    tx = core.call('decoderawtransaction', archive[txid])
    if tx['txid'] != txid:
        raise ValueError('receipt transaction ID mismatch')
    return tx


def selected_output(tx, index):
    if not 0 <= index < len(tx['vout']) or tx['vout'][index]['n'] != index:
        raise ValueError('missing receipt output')
    return tx['vout'][index]['scriptPubKey'].get('address')


def review(core, psbt, archive, windows):
    spend = core.call('decodepsbt', psbt)['tx']
    receipts = {}

    def read(txid):
        if txid not in receipts:
            receipts[txid] = authenticated(core, archive, txid)
        return receipts[txid]

    decisions = {}
    for vin in spend['vin']:
        funding = read(vin['txid'])
        address = selected_output(funding, vin['vout'])
        owners = [w for w in WALLETS if address in windows[w]]
        if len(owners) != 1 or owners[0] in decisions:
            raise ValueError('fixture requires one distinct deposit per reviewer')
        wallet = owners[0]
        owned_inputs = []
        for i, origin in enumerate(funding['vin']):
            parent = read(origin['txid'])
            if selected_output(parent, origin['vout']) in windows[wallet]:
                owned_inputs.append(i)
        decisions[wallet] = {'eligible': not owned_inputs, 'owned_funding_vin': owned_inputs}
    if set(decisions) != set(WALLETS):
        raise ValueError('incomplete reviewer set')
    return decisions, sum(len(bytes.fromhex(archive[t])) for t in receipts)


def coordinated_sign(core, psbt, order, archive, windows):
    decisions, receipt_bytes = review(core, psbt, archive, windows)
    calls = dict.fromkeys(WALLETS, 0)
    result = {'decisions': decisions, 'receipt_bytes': receipt_bytes, 'signing_calls': calls}
    if not all(decisions[w]['eligible'] for w in order):
        return result, None
    partials = []
    for wallet in order:
        calls[wallet] += 1
        # Both wallets receive the identical prepared PSBT. Neither receives the other's signature.
        partial = core.call('walletprocesspsbt', psbt, True, 'DEFAULT', True, False, wallet=wallet)['psbt']
        assert not core.call('finalizepsbt', partial)['complete']
        partials.append(partial)
    merged = core.call('finalizepsbt', core.call('combinepsbt', partials))
    assert merged['complete']
    raw = merged['hex']
    decoded = core.call('decoderawtransaction', raw)
    signatures = [vin['txinwitness'] for vin in decoded['vin']]
    assert len(signatures) == 2 and all(len(w) == 1 and len(bytes.fromhex(w[0])) == 64 for w in signatures)
    verdict = core.call('testmempoolaccept', [raw])[0]
    assert verdict['allowed'], verdict
    result.update({'mempool_allowed': True, 'weight_wu': decoded['weight'], 'txid': decoded['txid']})
    return result, raw


def experiment(core):
    version = core.call('getnetworkinfo')['version']
    assert 280000 <= version < 290000
    assert core.call('getblockchaininfo')['chain'] == 'regtest'
    for wallet in ('miner', *WALLETS):
        core.call('createwallet', wallet)
    mine_to = new_address(core, 'miner')
    core.call('generatetoaddress', 101, mine_to)
    sources = {'external': 'miner', 'alice': 'alice', 'bob': 'bob'}
    origins = {name: new_address(core, wallet) for name, wallet in sources.items()}
    root_id = core.call('sendmany', '', {addr: 0.01 for addr in origins.values()}, wallet='miner')
    root_raw = core.call('getrawtransaction', root_id)
    root = core.call('decoderawtransaction', root_raw)
    core.call('generatetoaddress', 1, mine_to)
    windows = {wallet: recognition_window(core, wallet) for wallet in WALLETS}
    assert windows['alice'].isdisjoint(windows['bob'])
    trials = {}
    control_hex = []
    for source, funder in sources.items():
        deposits = {w: new_address(core, w) for w in WALLETS}
        root_index = output_number(root, origins[source])
        origin_input = [{'txid': root_id, 'vout': root_index}]
        unsigned = core.call('createrawtransaction', origin_input, {a: 0.00499 for a in deposits.values()})
        funding = core.call('signrawtransactionwithwallet', unsigned, wallet=funder)
        assert funding['complete']
        funding_id = core.call('sendrawtransaction', funding['hex'])
        core.call('generatetoaddress', 1, mine_to)
        archive = {root_id: root_raw, funding_id: funding['hex']}
        tx = authenticated(core, archive, funding_id)
        sweep_inputs = [{'txid': funding_id, 'vout': output_number(tx, deposits[w])} for w in WALLETS]
        psbt = core.call('createpsbt', sweep_inputs, {mine_to: 0.00996})
        psbt = core.call('utxoupdatepsbt', psbt)
        assert all('witness_utxo' in i for i in core.call('decodepsbt', psbt)['inputs'])
        by_order = {}
        for order in ORDERS:
            row, raw = coordinated_sign(core, psbt, order, archive, windows)
            eligible = {w: row['decisions'][w]['eligible'] for w in WALLETS}
            assert eligible == {w: w != source for w in WALLETS}, (source, eligible)
            assert row['signing_calls'] == dict.fromkeys(WALLETS, int(source == 'external'))
            assert (raw is not None) == (source == 'external')
            if raw is not None:
                control_hex.append(raw)
            by_order['-'.join(order)] = row
        trials[source] = {'funding_txid': funding_id, 'spent_parent_vout': root_index, 'orders': by_order}
    assert len(control_hex) == 2
    control_ids = {core.call('decoderawtransaction', h)['txid'] for h in control_hex}
    assert len(control_ids) == 1
    settled = core.call('sendrawtransaction', control_hex[0])
    block = core.call('generatetoaddress', 1, mine_to)[0]
    mined = [t for t in core.call('getblock', block, 2)['tx'] if t['txid'] == settled]
    assert settled in control_ids and len(mined) == 1
    assert mined[0]['weight'] == trials['external']['orders']['alice-bob']['weight_wu']
    return {'schema': 'sitoshi/mixed-wallet-release-barrier/1', 'core_version': version,
            'common_parent_txid': root_id, 'trials': trials, 'mined_control_weight_wu': mined[0]['weight'],
            'scope': 'Central coordinator, public BIP86 descriptors and Core Schnorr signing. Split devices, durable ML-DSA release and full SIT-BIP-0102 validation remain outside this test.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-mixed-wallet-') as directory:
        with socket.socket() as listener:
            listener.bind(('127.0.0.1', 0))
            port = listener.getsockname()[1]
        core = Core(Path(directory), port)
        binary = shutil.which('bitcoind') or 'bitcoind'
        node = subprocess.Popen([binary, '-regtest', f'-datadir={directory}', f'-rpcport={port}',
                                 '-listen=0', '-connect=0', '-server=1', '-printtoconsole=0', '-fallbackfee=0.00002'])
        try:
            deadline = time.monotonic() + 60
            while True:
                try:
                    core.call('getblockcount')
                    break
                except (OSError, RuntimeError, ValueError):
                    if node.poll() is not None or time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            result = experiment(core)
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()
    result['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    target = Path(__file__).resolve().parents[2] / DATASET
    data = (json.dumps(result, sort_keys=True, indent=2) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=target.parent, delete=False) as handle:
        handle.write(data)
        staging = Path(handle.name)
    try:
        os.replace(staging, target)
    finally:
        staging.unlink(missing_ok=True)
    print(json.dumps({'dataset': DATASET, 'sha256': hashlib.sha256(data).hexdigest(),
                      'trials': result['trials'], 'mined_control_weight_wu': result['mined_control_weight_wu']}, sort_keys=True))


if __name__ == '__main__':
    main()
