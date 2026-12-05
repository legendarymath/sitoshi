"""Measure the scope and lifetime of a confirmed conflict receipt for RB7-J."""

import argparse
import base64
import hashlib
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


VERIFY = ('python3 implementation/regtest/sweep_child_conflict_receipt_scope.py '
          '--output benchmarks/sweep_child_conflict_receipt_scope.json')


def require(condition, message):
    if not condition:
        raise ValueError(message)


class RPCError(Exception):
    def __init__(self, error):
        super().__init__(error['message'])
        self.code = error['code']


class RPC:
    def __init__(self, port, cookie):
        self.base = f'http://127.0.0.1:{port}'
        self.cookie = cookie

    def call(self, method, *params, wallet=False):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        body = json.dumps(dict(jsonrpc='1.0', id='bench', method=method, params=params)).encode()
        request = Request(self.base + ('/wallet/bench' if wallet else ''), data=body,
                          headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            response = urlopen(request, timeout=30)
        except HTTPError as error:
            response = error
        with response:
            answer = json.load(response)
        if answer['error'] is not None:
            raise RPCError(answer['error'])
        return answer['result']

    def wallet(self, method, *params):
        return self.call(method, *params, wallet=True)


@contextmanager
def node():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        candidates = sorted(Path('/workspace/sitoshi').glob('bitcoin*/bin/bitcoind'))
        require(candidates, 'Set BITCOIND to the Core 28 executable')
        binary = str(candidates[0])
    with tempfile.TemporaryDirectory(prefix='sitoshi-conflict-receipt-') as temp:
        directory = Path(temp)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        rpc = RPC(port, directory / 'regtest' / '.cookie')
        args = [binary, '-regtest', '-server', '-listen=0', '-listenonion=0', '-dnsseed=0',
                '-networkactive=0', '-txindex=0', '-prune=0', '-fallbackfee=0.0002',
                f'-rpcport={port}', f'-datadir={directory}']
        with (directory / 'startup.log').open('wb') as log:
            proc = subprocess.Popen(args, stdout=log, stderr=log)
            try:
                deadline = time.monotonic() + 60
                while time.monotonic() < deadline:
                    if proc.poll() is not None:
                        raise RuntimeError((directory / 'startup.log').read_text(errors='replace')[-3000:])
                    try:
                        if rpc.call('getblockchaininfo')['chain'] == 'regtest':
                            break
                    except (FileNotFoundError, URLError, RPCError, ConnectionError):
                        pass
                    time.sleep(0.1)
                else:
                    raise TimeoutError('Isolated regtest RPC failed to start')
                yield rpc
            finally:
                if proc.poll() is None:
                    try:
                        rpc.call('stop')
                        proc.wait(timeout=15)
                    except (OSError, RPCError, subprocess.TimeoutExpired):
                        proc.terminate()
                        try:
                            proc.wait(timeout=5)
                        except subprocess.TimeoutExpired:
                            proc.kill()
                            proc.wait()


def txid(body):
    return hashlib.sha256(hashlib.sha256(bytes.fromhex(body)).digest()).digest()[::-1].hex()


def inputs(decoded):
    return {(item['txid'], item['vout']) for item in decoded['vin']}


def prepare(rpc):
    rpc.call('createwallet', 'bench')
    def address():
        return rpc.wallet('getnewaddress', '', 'bech32m')
    miner = address()
    rpc.call('generatetoaddress', 101, miner)
    destinations = [address() for _ in range(3)]
    funding = rpc.wallet('sendmany', '', {a: '0.02000000' for a in destinations})
    anchor = rpc.call('generatetoaddress', 1, miner)[0]
    funded = rpc.call('getrawtransaction', funding, True, anchor)
    by_address = {v['scriptPubKey'].get('address'): v['n'] for v in funded['vout']}
    indices = [by_address[a] for a in destinations]
    require(len(set(indices)) == 3, 'Funding fixture needs three distinct outpoints')
    payout = address()

    def make_body(slots):
        utxos = [dict(txid=funding, vout=indices[i]) for i in slots]
        amount = Decimal('0.02000000') * len(slots) - Decimal('0.00010000')
        return rpc.call('createrawtransaction', utxos, [{payout: format(amount, '.8f')}])

    def sign(body, mode):
        result = rpc.wallet('signrawtransactionwithwallet', body, [], mode)
        require(result['complete'], f'Incomplete signature for {mode}')
        decoded = rpc.call('decoderawtransaction', result['hex'])
        require(txid(body) == decoded['txid'], 'Unsigned native Taproot body differs from signed txid')
        return dict(body=body, raw=result['hex'], decoded=decoded)

    first = make_body([0])
    journal = {'first_default': sign(first, 'DEFAULT'), 'first_all': sign(first, 'ALL'),
               'second': sign(make_body([1]), 'DEFAULT'), 'sibling': sign(make_body([2]), 'DEFAULT')}
    conflict = sign(make_body([0, 1]), 'DEFAULT')
    require(journal['first_default']['decoded']['hash'] != journal['first_all']['decoded']['hash'],
            'Expected distinct witnesses for the first child')
    require(len({j['decoded']['txid'] for j in journal.values()}) == 3, 'Unexpected journal identities')
    for item in [*journal.values(), conflict]:
        admission = rpc.call('testmempoolaccept', [item['raw']])[0]
        require(admission['allowed'], f'Fixture transaction failed standalone admission: {admission}')
    return miner, funding, anchor, indices, journal, conflict


def observe(rpc, body, proof, journal):
    receipt_txid = txid(body)
    try:
        included = rpc.call('verifytxoutproof', proof)
    except RPCError as error:
        if error.code != -5:
            raise
        return dict(state='proof_unavailable_on_active_chain', rpc_code=error.code, detail=str(error))
    if receipt_txid not in included:
        return dict(state='body_not_in_proof', body_txid=receipt_txid, proved_txids=included)
    decoded = rpc.call('decoderawtransaction', body, False)
    require(decoded['txid'] == receipt_txid, 'Core and independent stripped-body txid disagree')
    spent = inputs(decoded)
    rows = {}
    for name, item in journal.items():
        shared = sorted(spent & inputs(item['decoded']))
        if item['decoded']['txid'] == receipt_txid:
            status = 'same_txid'
        elif shared:
            status = 'confirmed_conflict'
        else:
            status = 'unrelated'
        rows[name] = dict(status=status, shared_outpoints=[dict(txid=t, vout=v) for t, v in shared])
    return dict(state='verified', body_txid=receipt_txid, journal=rows)


def proof_for(rpc, item, block):
    return rpc.call('gettxoutproof', [item['decoded']['txid']], block)


def receipt_bytes(item, proof):
    body = bytes.fromhex(item['body'])
    full = bytes.fromhex(item['raw'])
    inclusion = bytes.fromhex(proof)
    return dict(stripped_body_bytes=len(body), signed_tx_bytes=len(full), proof_bytes=len(inclusion),
                stripped_receipt_bytes=len(body) + len(inclusion), full_receipt_bytes=len(full) + len(inclusion),
                witness_bytes_saved=len(full) - len(body))


def check_statuses(observation, expected):
    require(observation['state'] == 'verified', str(observation))
    actual = {k: v['status'] for k, v in observation['journal'].items()}
    require(actual == expected, f'Expected {expected}, observed {actual}')


def run(rpc):
    info = rpc.call('getnetworkinfo')
    require(info['version'] // 10000 == 28, 'This benchmark targets Bitcoin Core 28.x')
    miner, funding, anchor, indices, journal, conflict = prepare(rpc)
    def unspent():
        return [rpc.call('gettxout', funding, n, False) is not None for n in indices]
    def mine(item):
        return rpc.call('generateblock', miner, [item['raw']])['hash']

    block_a = mine(conflict)
    proof_a = proof_for(rpc, conflict, block_a)
    on_a = observe(rpc, conflict['body'], proof_a, journal)
    check_statuses(on_a, dict(first_default='confirmed_conflict', first_all='confirmed_conflict',
                              second='confirmed_conflict', sibling='unrelated'))
    coins_a = unspent()
    require(coins_a == [False, False, True], 'Branch A UTXO mismatch')
    mismatch = observe(rpc, journal['first_all']['body'], proof_a, journal)
    require(mismatch['state'] == 'body_not_in_proof', 'Accepted a different stripped body')

    rpc.call('invalidateblock', block_a)
    require(rpc.call('getbestblockhash') == anchor, 'Expected the common funding tip')
    disconnected = observe(rpc, conflict['body'], proof_a, journal)
    coins_anchor = unspent()
    require(disconnected['state'] == 'proof_unavailable_on_active_chain', str(disconnected))
    require(coins_anchor == [True, True, True], 'Confirmed UTXO set failed to roll back')

    mined = journal['first_all']
    block_b = mine(mined)
    header_a = rpc.call('getblockheader', block_a)
    header_b = rpc.call('getblockheader', block_b)
    require(block_b != block_a and header_a['height'] == header_b['height'] and
            header_a['previousblockhash'] == header_b['previousblockhash'] == anchor, 'Expected sibling blocks')
    stale = observe(rpc, conflict['body'], proof_a, journal)
    require(stale['state'] == 'proof_unavailable_on_active_chain', str(stale))
    proof_b = proof_for(rpc, mined, block_b)
    on_b = observe(rpc, mined['body'], proof_b, journal)
    check_statuses(on_b, dict(first_default='same_txid', first_all='same_txid', second='unrelated', sibling='unrelated'))
    observed_raw = rpc.call('getrawtransaction', mined['decoded']['txid'], False, block_b)
    exact = [label for label, item in journal.items() if item['raw'] == observed_raw]
    coins_b = unspent()
    require(exact == ['first_all'] and coins_b == [False, True, True], 'Branch B witness or UTXO mismatch')
    return dict(schema='sitoshi/sweep-child-conflict-receipt-scope/1', result='PASS', verify_cmd=VERIFY,
                core=info['subversion'], common_tip=anchor, branch_height=header_b['height'], funding_txid=funding,
                funding_vouts_in_slot_order=indices,
                journal={k: dict(txid=v['decoded']['txid'], wtxid=v['decoded']['hash']) for k, v in journal.items()},
                branch_a=dict(block=block_a, receipt=on_a, payload=receipt_bytes(conflict, proof_a),
                              body_hex=conflict['body'], proof_hex=proof_a, chain_utxos_present=coins_a),
                mismatched_body_control=mismatch,
                at_disconnect=dict(old_receipt=disconnected, chain_utxos_present=coins_anchor),
                branch_b=dict(block=block_b, old_receipt=stale, new_receipt=on_b, payload=receipt_bytes(mined, proof_b),
                              body_hex=mined['body'], proof_hex=proof_b, exact_signed_bytes_match=exact,
                              chain_utxos_present=coins_b),
                scope='Trusted unpruned regtest node, native Taproot spends, txindex disabled. Payload counts decoded transaction and proof bytes. UTXO controls exclude the mempool. A receipt classifies journal entries only against its proved transaction. Exact witness matching uses a separate block-qualified lookup. The journal is retained through both branches. No pruning horizon is tested.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    with node() as rpc:
        result = run(rpc)
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=args.output.parent, delete=False) as out:
            staged = Path(out.name)
            try:
                json.dump(result, out, indent=2, sort_keys=True)
                out.write('\n')
            except BaseException:
                staged.unlink(missing_ok=True)
                raise
        try:
            os.replace(staged, args.output)
        finally:
            staged.unlink(missing_ok=True)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
