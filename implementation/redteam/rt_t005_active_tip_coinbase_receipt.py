"""Check which honest sibling Core connected at each RPC boundary on regtest."""

import json
import os
import shutil
import socket
import subprocess
import tempfile
from contextlib import contextmanager
from pathlib import Path


BITCOIND = os.environ.get('BITCOIND') or shutil.which('bitcoind')
BITCOIN_CLI = os.environ.get('BITCOIN_CLI') or shutil.which('bitcoin-cli')
GENERATOR_X = '79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798'


def require(condition, message):
    if not condition:
        raise AssertionError(message)


@contextmanager
def node(directory):
    directory.mkdir()
    with socket.socket() as probe:
        probe.bind(('127.0.0.1', 0))
        port = probe.getsockname()[1]
    common = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
    args = [BITCOIND, *common, '-server=1', '-listen=0', '-connect=0',
            '-dnsseed=0', '-fixedseeds=0', '-assumevalid=0', '-par=1',
            '-printtoconsole=0']
    process = subprocess.Popen(args)

    def rpc(method, *params, startup=False):
        wait = ['-rpcwait', '-rpcwaittimeout=30'] if startup else []
        command = [BITCOIN_CLI, *common, *wait, method, *map(str, params)]
        result = subprocess.run(command, capture_output=True, text=True, timeout=45)
        if result.returncode:
            raise RuntimeError(f'{method} failed: {result.stderr.strip()}')
        return result.stdout.strip()

    try:
        info = json.loads(rpc('getblockchaininfo', startup=True))
        require(info['chain'] == 'regtest' and info['blocks'] == 0, 'expected fresh regtest')
        yield rpc
    finally:
        if process.poll() is None:
            try:
                rpc('stop')
                process.wait(timeout=30)
            finally:
                if process.poll() is None:
                    process.kill()
                    process.wait()


def make_siblings(rpc):
    parent = rpc('getbestblockhash')
    blocks = []
    for prefix in ('02', '03'):
        descriptor = f'wpkh({prefix}{GENERATOR_X})'
        canonical = json.loads(rpc('getdescriptorinfo', descriptor))['descriptor']
        address, = json.loads(rpc('deriveaddresses', canonical))
        require(rpc('getbestblockhash') == parent, 'builder at unexpected parent')
        block_hash, = json.loads(rpc('generatetoaddress', 1, address))
        block = json.loads(rpc('getblock', block_hash, 2))
        require(block['height'] == 1 and block['previousblockhash'] == parent, 'wrong ancestry')
        coinbase, = block['tx']
        require('coinbase' in coinbase['vin'][0], 'expected coinbase transaction')
        payout, = [v for v in coinbase['vout'] if v['scriptPubKey'].get('address') == address]
        blocks.append({'hash': block_hash, 'work': block['chainwork'],
                       'txid': coinbase['txid'], 'vout': payout['n'],
                       'script': payout['scriptPubKey']['hex'], 'raw': rpc('getblock', block_hash, 0)})
        if len(blocks) == 1:
            rpc('invalidateblock', block_hash)
    a, b = blocks
    require(a['work'] == b['work'] and a['txid'] != b['txid'], 'need distinct equal-work siblings')
    return parent, blocks


def observe(rpc, blocks, active, stage):
    tip = rpc('getbestblockhash')
    require(tip == blocks[active]['hash'], f'{stage}: unexpected active tip')
    live = []
    for index, block in enumerate(blocks):
        raw = rpc('gettxout', block['txid'], block['vout'], 'false')
        output = json.loads(raw) if raw else None
        live.append(output is not None)
        require(live[-1] == (index == active), f'{stage}: wrong UTXO membership')
        if output is not None:
            require(output['bestblock'] == tip and output['coinbase']
                    and output['confirmations'] == 1
                    and output['scriptPubKey']['hex'] == block['script'],
                    f'{stage}: inconsistent UTXO receipt')
    return {'stage': stage, 'active_tip': tip, 'coinbase_unspent_in_fixture_order': live}


def exercise(rpc, parent, blocks, first):
    second = 1 - first
    require(rpc('getbestblockhash') == parent, 'validator did not start at common parent')
    initial = rpc('submitblock', blocks[first]['raw'])
    require(initial in ('', 'null'), f'first submitblock returned {initial!r}')
    observations = [observe(rpc, blocks, first, 'first_submission')]
    side_result = rpc('submitblock', blocks[second]['raw'])
    stored = rpc('getblock', blocks[second]['hash'], 0)
    require(stored == blocks[second]['raw'], 'stored sibling bytes differ')
    header = json.loads(rpc('getblockheader', blocks[second]['hash']))
    require(header['confirmations'] == -1, 'expected stored sibling off the active chain')
    observations.append(observe(rpc, blocks, first, 'sibling_received'))
    rpc('preciousblock', blocks[second]['hash'])
    observations.append(observe(rpc, blocks, second, 'sibling_connected_after_reorg'))
    old_header = json.loads(rpc('getblockheader', blocks[first]['hash']))
    require(old_header['confirmations'] == -1, 'displaced block still active')
    return {'first_fixture_index': first, 'parent': parent,
            'side_submitblock_cli_stdout': side_result, 'observations': observations}


def main():
    if not BITCOIND or not BITCOIN_CLI:
        raise RuntimeError('bitcoind and bitcoin-cli are required on the RunPod')
    with tempfile.TemporaryDirectory(prefix='rt-t005-active-tip-') as tmp:
        root = Path(tmp)
        with node(root / 'builder') as builder:
            version = json.loads(builder('getnetworkinfo'))['subversion']
            parent, blocks = make_siblings(builder)
        orders = []
        for first in (0, 1):
            with node(root / f'validator-{first}') as validator:
                orders.append(exercise(validator, parent, blocks, first))
    print(json.dumps({'status': 'passed', 'core': version,
                      'fixture_block_hashes': [block['hash'] for block in blocks],
                      'orders': orders, 'candidate_cpu_pairs_measured': 0,
                      'scope': 'Honest regtest chainstate receipts. CPU timing and R6.5 validation are outside this test.'}))


if __name__ == '__main__':
    main()
