"""Check a selected receiver's child membership against a wallet signing record.

Scope: one original and at most one direct child on two isolated Core 28 nodes.
A match is evidence for the child readback only. It does not authorize a fee.
"""
import base64
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
from contextlib import ExitStack, contextmanager
from decimal import Decimal
from pathlib import Path
from urllib.request import ProxyHandler, Request, build_opener


SAT = Decimal(100_000_000)
HTTP = build_opener(ProxyHandler({}))
VERIFY = 'python3 implementation/crypto/sweep_signed_child_receiver_identity.py'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sats(amount):
    value = Decimal(amount) * SAT
    require(value == value.to_integral_value(), 'fractional satoshi in RPC amount')
    return int(value)


def btc(value):
    return format(Decimal(value) / SAT, '.8f')


@contextmanager
def node(binary, directory):
    directory.mkdir()
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    command = [binary, '-regtest', '-server', '-listen=0', '-connect=0', '-dnsseed=0',
               '-discover=0', '-persistmempool=0', '-printtoconsole=0',
               '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={port}',
               f'-datadir={directory}']
    process = subprocess.Popen(command, stdout=subprocess.DEVNULL)
    cookie = directory / 'regtest' / '.cookie'

    def rpc(method, *params, wallet=False):
        target = f'http://127.0.0.1:{port}/' + ('wallet/signer' if wallet else '')
        body = json.dumps({'jsonrpc': '2.0', 'id': 1, 'method': method, 'params': params}).encode()
        auth = base64.b64encode(cookie.read_bytes().strip()).decode()
        request = Request(target, data=body, headers={'Authorization': 'Basic ' + auth,
                                                      'Content-Type': 'application/json'})
        with HTTP.open(request, timeout=20) as reply:
            answer = json.load(reply, parse_float=Decimal)
        if answer.get('error'):
            raise RuntimeError(f'{method}: {answer["error"]}')
        return answer['result']

    try:
        deadline = time.monotonic() + 40
        while True:
            require(process.poll() is None, f'bitcoind exited during startup in {directory.name}')
            try:
                info = rpc('getnetworkinfo')
                break
            except (OSError, RuntimeError) as error:
                if time.monotonic() >= deadline:
                    raise RuntimeError('regtest startup timed out') from error
                time.sleep(0.1)
        require(info['version'] // 10000 == 28, f'expected Core 28, found {info["subversion"]}')
        yield rpc
    finally:
        if process.poll() is None:
            process.terminate()
            try:
                process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait()


def signed_payment(rpc, prevout, input_sat, fee_sat, destination):
    raw = rpc('createrawtransaction', [prevout], [{destination: btc(input_sat - fee_sat)}])
    signed = rpc('signrawtransactionwithwallet', raw, wallet=True)
    require(signed['complete'], 'wallet did not finish signing')
    tx = rpc('decoderawtransaction', signed['hex'])
    require(len(tx['vin']) == len(tx['vout']) == 1, 'expected one input and one output')
    vin, output = tx['vin'][0], tx['vout'][0]
    require((vin['txid'], vin['vout']) == (prevout['txid'], prevout['vout']), 'input changed')
    amount_sat = sats(output['value'])
    require(output['scriptPubKey']['address'] == destination and input_sat - amount_sat == fee_sat,
            'signed payment differs from reviewed output')
    record = {'txid': tx['txid'], 'wtxid': tx['hash'], 'vsize': tx['vsize'],
              'base_fee_sat': input_sat - amount_sat}
    return signed['hex'], record, amount_sat


def view_stamp(rpc):
    return rpc('getbestblockhash'), rpc('getrawmempool', False, True)['mempool_sequence']


def read_children(rpc, original):
    before = view_stamp(rpc)
    entry = rpc('getmempoolentry', original['txid'])
    children = rpc('getmempooldescendants', original['txid'], True)
    require(before == view_stamp(rpc), 'receiver view changed during the fixture')
    require(entry['wtxid'] == original['wtxid'], 'receiver has a different original witness')
    records = []
    for txid, item in sorted(children.items()):
        require(item['depends'] == [original['txid']], 'fixture expects a direct child')
        require(item['fees']['modified'] == item['fees']['base'], 'fixture has a fee adjustment')
        records.append({'txid': txid, 'wtxid': item['wtxid'], 'vsize': item['vsize'],
                        'base_fee_sat': sats(item['fees']['base'])})
    totals = {'count': entry['descendantcount'], 'vsize': entry['descendantsize'],
              'fee_sat': sats(entry['fees']['descendant'])}
    require(totals == {'count': 1 + len(records),
                       'vsize': original['vsize'] + sum(row['vsize'] for row in records),
                       'fee_sat': original['base_fee_sat'] + sum(row['base_fee_sat'] for row in records)},
            'receiver aggregate differs from signed original plus listed descendants')
    return {'children': records, 'package': totals}


def check_record(view, signed_child):
    children = view['children']
    if not children:
        return 'CHILD_ABSENT'
    if [row['txid'] for row in children] != [signed_child['txid']]:
        return 'CHILD_ID_MISMATCH'
    if children != [signed_child]:
        return 'CHILD_RECORD_MISMATCH'
    return 'CHILD_MATCH'


def exercise(coordinator, receiver):
    coordinator('createwallet', 'signer')

    def address():
        return coordinator('getnewaddress', '', 'bech32m', wallet=True)

    blocks = coordinator('generatetoaddress', 101, address())
    for block in blocks:
        require(receiver('submitblock', coordinator('getblock', block, 0)) is None, 'block copy failed')
    require(coordinator('getbestblockhash') == receiver('getbestblockhash'), 'chain tips differ')
    require(coordinator('getconnectioncount') == receiver('getconnectioncount') == 0, 'unexpected peer')
    coin = coordinator('listunspent', 101, wallet=True)[0]
    prevout = {'txid': coin['txid'], 'vout': coin['vout']}
    parent_raw, parent, parent_amount = signed_payment(coordinator, prevout, sats(coin['amount']), 2000, address())
    for rpc in (coordinator, receiver):
        require(rpc('sendrawtransaction', parent_raw) == parent['txid'], 'original submission failed')
    child_input = {'txid': parent['txid'], 'vout': 0}
    raw_a, child_a, _ = signed_payment(coordinator, child_input, parent_amount, 1500, address())
    raw_b, child_b, _ = signed_payment(coordinator, child_input, parent_amount, 1500, address())
    require(child_a['txid'] != child_b['txid'] and child_a['wtxid'] != child_b['wtxid'], 'identical children')
    require((child_a['base_fee_sat'], child_a['vsize']) == (child_b['base_fee_sat'], child_b['vsize']),
            'children differ in fee or size')
    require(coordinator('sendrawtransaction', raw_a) == child_a['txid'], 'child A submission failed')
    at_coordinator = read_children(coordinator, parent)
    before_b = read_children(receiver, parent)
    require(receiver('sendrawtransaction', raw_b) == child_b['txid'], 'child B submission failed')
    at_receiver = read_children(receiver, parent)
    require(at_coordinator['package'] == at_receiver['package'], 'aggregate control failed')
    decisions = {'coordinator_with_record_a': check_record(at_coordinator, child_a),
                 'receiver_before_b_with_record_a': check_record(before_b, child_a),
                 'receiver_after_b_with_record_a': check_record(at_receiver, child_a),
                 'receiver_after_b_with_record_b': check_record(at_receiver, child_b),
                 'receiver_with_wrong_witness_record': check_record(at_receiver, dict(child_b, wtxid='00' * 32))}
    require(decisions == {'coordinator_with_record_a': 'CHILD_MATCH',
                          'receiver_before_b_with_record_a': 'CHILD_ABSENT',
                          'receiver_after_b_with_record_a': 'CHILD_ID_MISMATCH',
                          'receiver_after_b_with_record_b': 'CHILD_MATCH',
                          'receiver_with_wrong_witness_record': 'CHILD_RECORD_MISMATCH'}, 'identity control failed')
    return {'result': 'PASS', 'core': receiver('getnetworkinfo')['subversion'], 'decisions': decisions,
            'coordinator': at_coordinator, 'receiver_before_b': before_b, 'receiver_after_b': at_receiver,
            'scope': 'Direct reads of two isolated nodes at a common tip. The wallet fixture signed both alternatives. Each check selects one signing record. Fee authorization, remote endpoint authentication and later mempool changes require separate evidence.',
            'verify_cmd': VERIFY}


def main():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    require(binary, 'set BITCOIND to the Bitcoin Core 28 daemon or put it on PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-child-id-') as directory, ExitStack() as stack:
        coordinator = stack.enter_context(node(binary, Path(directory) / 'coordinator'))
        receiver = stack.enter_context(node(binary, Path(directory) / 'receiver'))
        print(json.dumps(exercise(coordinator, receiver), sort_keys=True))


if __name__ == '__main__':
    main()
