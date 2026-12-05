"""Recover an outgoing payment from a funding receipt and a spend-only rescan."""
import json
import os
import re
import shutil
import socket
import subprocess
import tempfile
import time
from pathlib import Path

import oqs


VERIFY = 'python3 implementation/regtest/hybrid_funding_proof_late_rescan.py'
DATASET = Path('benchmarks/hybrid_funding_proof_late_rescan.json')


def require(condition, message):
    if not condition:
        raise AssertionError(message)


class RpcFailure(Exception):
    def __init__(self, code, message):
        super().__init__(message)
        self.code = code


def binary(name):
    on_path = shutil.which(name)
    if on_path:
        return on_path
    for root in (Path('/workspace/sitoshi'), Path('/opt'), Path('/workspace')):
        for path in sorted(root.glob('bitcoin*/bin/' + name)):
            if os.access(path, os.X_OK):
                return str(path)
    raise FileNotFoundError(name)


def make_rpc(cli, datadir, port):
    prefix = [cli, '-regtest', f'-datadir={datadir}', f'-rpcport={port}', '-rpcclienttimeout=45']

    def rpc(method, *args, wallet=None):
        command = prefix.copy()
        if wallet is not None:
            command.append('-rpcwallet=' + wallet)
        command.append(method)
        command.extend(a if isinstance(a, str) else json.dumps(a) for a in args)
        result = subprocess.run(command, capture_output=True, text=True, timeout=50)
        if result.returncode:
            match = re.search(r'error code:\s*(-?\d+)', result.stderr)
            if match:
                raise RpcFailure(int(match.group(1)), result.stderr.strip())
            raise RuntimeError(result.stderr.strip())
        raw = result.stdout.strip()
        if not raw:
            return None
        try:
            return json.loads(raw)
        except json.JSONDecodeError:
            return raw

    return rpc


def wallet_tx(rpc, wallet, txid):
    try:
        return rpc('gettransaction', txid, True, wallet=wallet)
    except RpcFailure as exc:
        if exc.code != -5:
            raise
        return None


def approval_message(wtxid):
    return b'Sitoshi/regtest/late-rescan/v1\x00' + bytes.fromhex(wtxid)


def exercise(rpc, signer, public_key):
    network = rpc('getnetworkinfo')
    chain = rpc('getblockchaininfo')
    require(280000 <= network['version'] < 290000, 'fixture requires Bitcoin Core 28.x')
    require(chain['chain'] == 'regtest' and not chain['pruned'], 'unpruned regtest required')
    require('txindex' not in rpc('getindexinfo'), 'txindex must be disabled')
    rpc('createwallet', 'miner')

    def miner(method, *args):
        return rpc(method, *args, wallet='miner')

    mining_address, deposit, recipient = [miner('getnewaddress', '', 'bech32m') for _ in range(3)]
    start = int(time.time())
    rpc('setmocktime', start)
    rpc('generatetoaddress', 101, mining_address)
    template = rpc('createrawtransaction', [], [{deposit: 1}])
    funding_body = miner('fundrawtransaction', template)['hex']
    signed = miner('signrawtransactionwithwallet', funding_body)
    require(signed['complete'], 'funding signature incomplete')
    funding_full = signed['hex']
    fund = rpc('decoderawtransaction', funding_full)
    body = rpc('decoderawtransaction', funding_body, False)
    require(fund['txid'] == body['hash'] == body['txid'], 'funding body identity mismatch')
    require(fund['hash'] != fund['txid'] and len(funding_full) > len(funding_body), 'missing funding witness')
    require(rpc('sendrawtransaction', funding_full) == fund['txid'], 'funding submission mismatch')
    funding_block = rpc('generatetoaddress', 1, mining_address)[0]
    funding_height = rpc('getblockheader', funding_block)['height']
    proof = rpc('gettxoutproof', [fund['txid']], funding_block)
    require(rpc('verifytxoutproof', proof) == [fund['txid']], 'funding proof mismatch')

    outputs = [v['n'] for v in fund['vout'] if v['scriptPubKey'].get('address') == deposit]
    require(len(outputs) == 1, 'ambiguous deposit')
    spend = rpc('createrawtransaction', [{'txid': fund['txid'], 'vout': outputs[0]}], [{recipient: 0.9999}])
    variants = {}
    for mode in ('DEFAULT', 'ALL'):
        tx = miner('signrawtransactionwithwallet', spend, [], mode)
        require(tx['complete'], 'spend signature incomplete')
        decoded = rpc('decoderawtransaction', tx['hex'])
        require(rpc('testmempoolaccept', [tx['hex']])[0]['allowed'], 'spend failed admission')
        variants[mode] = (tx['hex'], decoded['txid'], decoded['hash'])
    archived, mined = variants['DEFAULT'], variants['ALL']
    require(archived[1] == mined[1] and archived[2] != mined[2], 'witness variant control failed')
    approvals = {mode: signer.sign(approval_message(tx[2])) for mode, tx in variants.items()}
    for mode, tx in variants.items():
        for signed_mode, sig in approvals.items():
            ok = signer.verify(approval_message(tx[2]), sig, public_key)
            require(ok == (mode == signed_mode), 'detached approval control failed')
    rpc('sendrawtransaction', mined[0])
    spend_block = rpc('generatetoaddress', 1, mining_address)[0]
    spend_height = rpc('getblockheader', spend_block)['height']
    require(spend_height == funding_height + 1, 'unexpected block gap')
    require(rpc('getrawtransaction', mined[1], False, spend_block) == mined[0], 'mined bytes mismatch')
    other_proof = rpc('gettxoutproof', [mined[1]], spend_block)
    require(rpc('verifytxoutproof', other_proof) == [mined[1]], 'spending proof control failed')

    # Move median time past the descriptor import lookback before creating any restore wallet.
    rpc('setmocktime', start + 4 * 3600)
    rpc('generatetoaddress', 12, mining_address)
    desc = rpc('getdescriptorinfo', 'addr(' + deposit + ')')['descriptor']
    rows = {}
    for name, receipt in [('late_only', None), ('from_funding', None), ('full_receipt', funding_full), ('body_receipt', funding_body)]:
        rpc('createwallet', name, True, True)
        imported = rpc('importdescriptors', [{'desc': desc, 'timestamp': 'now'}], wallet=name)
        require(imported[0]['success'], f'{name}: descriptor import failed')
        require(all(wallet_tx(rpc, name, txid) is None for txid in (fund['txid'], mined[1])), f'{name}: dirty starting state')
        row = {'receipt_tx_bytes': 0, 'receipt_proof_bytes': 0}
        if receipt is not None:
            try:
                rpc('importprunedfunds', receipt, other_proof, wallet=name)
            except RpcFailure as exc:
                row['wrong_transaction_proof_rpc_code'] = exc.code
            else:
                raise AssertionError(f'{name}: unrelated inclusion proof accepted')
            require(wallet_tx(rpc, name, fund['txid']) is None, 'failed import installed funding')
            rpc('importprunedfunds', receipt, proof, wallet=name)
            known = wallet_tx(rpc, name, fund['txid'])
            require(known is not None and known['blockhash'] == funding_block, 'funding receipt missing')
            require(wallet_tx(rpc, name, mined[1]) is None, 'receipt unexpectedly imported spend')
            row.update(receipt_tx_bytes=len(bytes.fromhex(receipt)), receipt_proof_bytes=len(bytes.fromhex(proof)))
        first = funding_height if name == 'from_funding' else spend_height
        scan = rpc('rescanblockchain', first, spend_height, wallet=name)
        require((scan['start_height'], scan['stop_height']) == (first, spend_height), 'incomplete rescan')
        recovered = wallet_tx(rpc, name, mined[1])
        row.update(scanned_blocks=spend_height - first + 1, spend_found=recovered is not None,
                   receipt_payload_bytes=row['receipt_tx_bytes'] + row['receipt_proof_bytes'])
        require(row['spend_found'] == (name != 'late_only'), f'{name}: unexpected discovery result')
        if recovered is not None:
            require(recovered['hex'] == mined[0] and recovered['blockhash'] == spend_block, 'wrong mined transaction')
            wtxid = rpc('decoderawtransaction', recovered['hex'])['hash']
            checks = {mode: signer.verify(approval_message(wtxid), sig, public_key) for mode, sig in approvals.items()}
            require(checks == {'DEFAULT': False, 'ALL': True}, 'wrong approval recovered')
            row.update(recovered_wtxid=wtxid, approvals_verified=checks)
        rows[name] = row
    saved = rows['full_receipt']['receipt_payload_bytes'] - rows['body_receipt']['receipt_payload_bytes']
    require(saved == fund['size'] - body['size'] and saved > 0, 'receipt byte accounting failed')
    return {'result': 'PASS', 'core': network['subversion'], 'txindex': False, 'funding_height': funding_height,
            'spend_height': spend_height, 'funding_txid': fund['txid'], 'spend_txid': mined[1],
            'archived_wtxid': archived[2], 'mined_wtxid': mined[2], 'restores': rows,
            'stripped_receipt_bytes_saved': saved, 'verify_cmd': VERIFY,
            'scope': 'Native Taproot on unpruned regtest. Wallets watch only the deposit. The receipt counts decoded transaction and proof bytes. The funding proof establishes txid inclusion. ML-DSA approvals are detached and checked against spending witnesses.'}


def run():
    daemon, cli = binary('bitcoind'), binary('bitcoin-cli')
    with tempfile.TemporaryDirectory(prefix='sitoshi-late-scan-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        rpc = make_rpc(cli, tmp, port)
        args = [daemon, '-regtest', f'-datadir={tmp}', f'-rpcport={port}', '-rpcbind=127.0.0.1',
                '-rpcallowip=127.0.0.1', '-listen=0', '-listenonion=0', '-connect=0', '-dnsseed=0',
                '-txindex=0', '-prune=0', '-fallbackfee=0.0002', '-printtoconsole=0']
        with subprocess.Popen(args, stdout=subprocess.DEVNULL) as node:
            try:
                deadline = time.monotonic() + 45
                while True:
                    if node.poll() is not None:
                        raise RuntimeError(f'bitcoind exited during startup: {node.returncode}')
                    try:
                        rpc('getblockcount')
                        break
                    except (RuntimeError, RpcFailure):
                        if time.monotonic() >= deadline:
                            raise
                        time.sleep(0.2)
                with oqs.Signature('ML-DSA-44') as signer:
                    return exercise(rpc, signer, signer.generate_keypair())
            finally:
                if node.poll() is None:
                    node.terminate()
                    try:
                        node.wait(timeout=20)
                    except subprocess.TimeoutExpired:
                        node.kill()
                        node.wait()


if __name__ == '__main__':
    report = run()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, delete=False, encoding='utf-8') as out:
        json.dump(report, out, indent=2, sort_keys=True)
        out.write('\n')
    os.replace(out.name, DATASET)
    print(json.dumps({'dataset': str(DATASET), **report}, sort_keys=True))
