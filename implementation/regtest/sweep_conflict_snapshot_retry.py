"""Check whether a wallet can detect membership changes during a sweep review on Core 28."""
import json
import os
import shutil
import socket
import subprocess
import tempfile
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_conflict_snapshot_retry.json'
VERIFY = 'python3 implementation/regtest/sweep_conflict_snapshot_retry.py'


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def executable(name, env_name):
    configured = os.environ.get(env_name) or shutil.which(name)
    if configured:
        return configured
    for base in (Path('/workspace/sitoshi'), Path('/opt'), Path('/usr/local')):
        for pattern in (f'bin/{name}', f'bitcoin*/bin/{name}'):
            for path in sorted(base.glob(pattern)):
                if os.access(path, os.X_OK):
                    return str(path)
    raise FileNotFoundError(name)


def outpoint(coin):
    return {'txid': coin['txid'], 'vout': coin['vout']}


def signed_payment(rpc, coins):
    address = rpc('getnewaddress', '', 'bech32m', wallet=True)
    value = sum(Decimal(str(c['amount'])) for c in coins) - Decimal('0.00001000')
    unsigned = rpc('createrawtransaction', [outpoint(c) for c in coins], {address: format(value, '.8f')})
    signed = rpc('signrawtransactionwithwallet', unsigned, wallet=True)
    require(signed['complete'], 'wallet failed to sign fixture payment')
    raw = signed['hex']
    return raw, rpc('decoderawtransaction', raw)['txid']


def mempool_stamp(rpc):
    reply = rpc('getrawmempool', False, True)
    return {'sequence': reply['mempool_sequence'], 'txids': sorted(reply['txids'])}


def read_window(rpc, stage, inputs, original, between):
    # The tip reads enclose the sequence reads, which enclose both wallet lookups.
    tip_before = rpc('getbestblockhash')
    before = mempool_stamp(rpc)
    spenders = rpc('gettxspendingprevout', inputs)
    require([outpoint(item) for item in spenders] == inputs, f'{stage}: outpoints mismatched')
    between()
    entry = rpc('getmempoolentry', original)
    after = mempool_stamp(rpc)
    tip_after = rpc('getbestblockhash')
    require(entry['descendantcount'] == 1 and not entry['spentby'], f'{stage}: unexpected descendant')
    owners = [item.get('spendingtxid') for item in spenders]
    require(owners[:2] == [original, original], f'{stage}: original missing')
    others = sorted({txid for txid in owners if txid and txid != original})
    input_decision = 'withhold_additional_spender' if others else 'single_direct_conflict'
    changed = before['sequence'] != after['sequence'] or tip_before != tip_after
    return {'stage': stage, 'tip_before': tip_before, 'tip_after': tip_after,
            'mempool_before': before, 'mempool_after': after, 'input_spenders_at_lookup': owners,
            'original_descendant_count_at_lookup': entry['descendantcount'],
            'additional_spenders_at_lookup': others, 'unbracketed_decision': input_decision,
            'decision': 'retry' if changed else input_decision}


def experiment(rpc):
    network = rpc('getnetworkinfo')
    require(network['version'] // 10000 == 28, 'requires Bitcoin Core 28')
    require(rpc('getblockchaininfo')['chain'] == 'regtest', 'requires isolated regtest')
    rpc('createwallet', 'review')
    miner = rpc('getnewaddress', '', 'bech32m', wallet=True)
    rpc('generatetoaddress', 110, miner)
    coins = sorted(rpc('listunspent', 101, wallet=True), key=lambda c: (c['txid'], c['vout']))
    require(len(coins) >= 7, 'need seven mature, independently spendable outputs')
    inputs = [outpoint(c) for c in coins[:6]]
    original_raw, original = signed_payment(rpc, coins[:2])
    added_raw, added = signed_payment(rpc, coins[2:3])
    unrelated_raw, unrelated = signed_payment(rpc, coins[6:7])
    require(len({original, added, unrelated}) == 3, 'fixture txids collide')

    def broadcast(raw, expected):
        require(rpc('sendrawtransaction', raw) == expected, 'unexpected broadcast txid')

    def empty_block():
        mined = rpc('generateblock', miner, [])['hash']
        require(len(rpc('getblock', mined, 1)['tx']) == 1, 'block included a wallet payment')

    broadcast(original_raw, original)
    rows = []

    def sample(stage, expected, between=lambda: None):
        row = read_window(rpc, stage, inputs, original, between)
        require(row['decision'] == expected, f'{stage}: {row}')
        rows.append(row)
        return row

    def check_arrival(row, txid):
        before, after = row['mempool_before'], row['mempool_after']
        require(txid not in before['txids'], 'interleaved payment was already present')
        require(sorted(before['txids'] + [txid]) == after['txids'], 'unexpected membership change')
        require(after['sequence'] > before['sequence'], 'membership change missed by sequence')
        require(row['tip_before'] == row['tip_after'], 'unexpected block during payment arrival')

    sample('original_only', 'single_direct_conflict')
    control = sample('unrelated_payment_arrives', 'retry', lambda: broadcast(unrelated_raw, unrelated))
    check_arrival(control, unrelated)
    sample('retry_after_unrelated_payment', 'single_direct_conflict')
    stale = sample('added_input_payment_arrives', 'retry', lambda: broadcast(added_raw, added))
    check_arrival(stale, added)
    require(stale['input_spenders_at_lookup'] == [original, original, None, None, None, None],
            'interleaving did not produce the intended stale input read')
    fresh = sample('retry_after_added_input_payment', 'withhold_additional_spender')
    require(fresh['input_spenders_at_lookup'] == [original, original, added, None, None, None],
            'retry failed to locate the payment on the third input')
    block = sample('empty_block_arrives', 'retry', empty_block)
    require(block['tip_before'] != block['tip_after'], 'active tip did not advance')
    require(block['mempool_before']['txids'] == block['mempool_after']['txids'], 'empty block changed membership')
    last = sample('retry_after_empty_block', 'withhold_additional_spender')
    require(last['input_spenders_at_lookup'] == fresh['input_spenders_at_lookup'], 'empty block changed the answer')
    return {'result': 'PASS', 'core': network['subversion'], 'verify_cmd': VERIFY,
            'dataset': DATASET.relative_to(ROOT).as_posix(), 'original_txid': original,
            'added_input_payment_txid': added, 'unrelated_txid': unrelated,
            'reviewed_outpoints': inputs, 'windows': rows,
            'scope': 'One uninterrupted Core process. The sequence check covers mempool membership changes during the reads. Fee deltas, changes after the last read, and replacement admission are outside this test.'}


def run_node(directory):
    daemon = executable('bitcoind', 'BITCOIND')
    cli = executable('bitcoin-cli', 'BITCOIN_CLI')
    with socket.socket() as reservation:
        reservation.bind(('127.0.0.1', 0))
        port = reservation.getsockname()[1]
    common = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
    node = subprocess.Popen([daemon, *common, '-server=1', '-listen=0', '-connect=0', '-dnsseed=0',
                             '-rpcbind=127.0.0.1', '-fallbackfee=0.0002', '-printtoconsole=0'])

    def rpc(method, *args, wallet=False):
        options = ['-rpcwallet=review'] if wallet else []
        values = [a if isinstance(a, str) else json.dumps(a, separators=(',', ':')) for a in args]
        call = subprocess.run([cli, *common, '-rpcconnect=127.0.0.1', '-rpcwait', '-rpcwaittimeout=30',
                               *options, method, *values], capture_output=True, text=True, timeout=90)
        if call.returncode:
            raise RuntimeError(f'{method}: {call.stderr.strip()}')
        output = call.stdout.strip()
        if output.startswith(('{', '[')):
            return json.loads(output)
        return output

    try:
        return experiment(rpc)
    finally:
        if node.poll() is None:
            node.terminate()
        try:
            node.wait(timeout=30)
        except subprocess.TimeoutExpired:
            node.kill()
            node.wait()


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-sweep-review-') as directory:
        result = run_node(directory)
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as output:
        staged = Path(output.name)
    try:
        staged.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
        require(json.loads(staged.read_text(encoding='utf-8')) == result, 'dataset readback failed')
        os.replace(staged, DATASET)
    finally:
        staged.unlink(missing_ok=True)
    print(json.dumps({'result': result['result'], 'core': result['core'], 'dataset': result['dataset'],
                      'decisions': {r['stage']: r['decision'] for r in result['windows']}}))


if __name__ == '__main__':
    main()
