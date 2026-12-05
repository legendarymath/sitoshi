"""Check the receiver-side assumptions of a descendant-free sweep fee display.

Run against a private Core 28 regtest node. Four ordinary wallet observations
use one prospective input list, one chain tip and one set of peer fee rates.
The signer can withhold a quote without estimating or raising the approved fee.
This is a trusted-local-node diagnostic. It does not authorize signing, prove
future admission, or authenticate an untrusted coordinator to an offline device.
The sequence fence reads the full mempool twice and is a reference implementation.
"""

import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
from decimal import Decimal


COIN = Decimal(100000000)
RATES = ('incrementalrelayfee', 'minrelaytxfee', 'mempoolminfee')


def sats(value):
    amount = Decimal(str(value)) * COIN
    if not amount.is_finite() or amount != amount.to_integral_value() or amount < 0:
        raise ValueError('expected a nonnegative whole-satoshi amount')
    return int(amount)


def rates(rpc):
    info = rpc('getmempoolinfo')
    return {name: sats(info[name]) for name in RATES}


def sequence(rpc):
    return rpc('getrawmempool', False, True)['mempool_sequence']


def review(rpc, original, inputs):
    """Return eligibility for the receiver-presence check only. Never return a fee."""
    withheld = {'eligible_for_descendant_free_review': False}
    if not inputs:
        return dict(withheld, reason='EMPTY_INPUT_LIST')
    try:
        requested = [(row['txid'], row['vout']) for row in inputs]
        if len(set(requested)) != len(requested):
            return dict(withheld, reason='DUPLICATE_INPUT')
        tip = rpc('getbestblockhash')
        before = sequence(rpc)
        start_rates = rates(rpc)
        rows = rpc('gettxspendingprevout', inputs)
        if [(row['txid'], row['vout']) for row in rows] != requested:
            return dict(withheld, reason='INCOMPLETE_PREVOUT_RESPONSE')
        spenders = {row['spendingtxid'] for row in rows if 'spendingtxid' in row}
        descendants = None
        if original in spenders:
            entry = rpc('getmempoolentry', original)
            descendants = entry['descendantcount'] - 1
            if descendants < 0 or (descendants == 0) != (entry['spentby'] == []):
                return dict(withheld, reason='INCONSISTENT_DESCENDANT_RESPONSE')
        end_rates = rates(rpc)
        after = sequence(rpc)
        if before != after or start_rates != end_rates or tip != rpc('getbestblockhash'):
            return dict(withheld, reason='VIEW_CHANGED')
    except (subprocess.SubprocessError, OSError, ValueError, KeyError, TypeError):
        return dict(withheld, reason='PEER_EVIDENCE_UNAVAILABLE')

    if not spenders:
        reason = 'NO_OBSERVED_MEMPOOL_SPENDER'
    elif spenders != {original}:
        reason = 'OTHER_DIRECT_CONFLICT'
    elif descendants:
        reason = 'ORIGINAL_HAS_DESCENDANTS'
    else:
        reason = 'SOLE_OBSERVED_CONFLICT_WITHOUT_DESCENDANTS'
    return {'reason': reason, 'eligible_for_descendant_free_review': reason == 'SOLE_OBSERVED_CONFLICT_WITHOUT_DESCENDANTS',
            'tip': tip, 'mempool_sequence': before, 'rates_sat_per_kvb': start_rates,
            'direct_spenders': sorted(spenders), 'original_descendants': descendants}


def binary(name, sibling=None):
    paths = [os.environ.get(name.upper()), shutil.which(name)]
    if sibling:
        paths.append(str(Path(sibling).with_name(name)))
    for root in ('/opt/bitcoin', '/workspace/sitoshi', '/workspace/bitcoin', '/usr/local'):
        paths.extend(str(path) for pattern in ('bin/' + name, 'bitcoin*/bin/' + name)
                     for path in Path(root).glob(pattern))
    for path in paths:
        if path and Path(path).is_file() and os.access(path, os.X_OK):
            return path
    raise RuntimeError('missing executable ' + name)


def cli_rpc(cli, datadir, port):
    prefix = [cli, '-regtest', '-datadir=' + datadir, '-rpcport=' + str(port), '-rpcclienttimeout=20']
    plain = {'getnewaddress', 'getbestblockhash', 'createrawtransaction', 'sendrawtransaction'}

    def call(method, *args):
        values = [arg if isinstance(arg, str) else json.dumps(arg) for arg in args]
        reply = subprocess.run(prefix + [method] + values, capture_output=True, text=True, timeout=30, check=True).stdout.strip()
        if method in plain:
            return reply
        return json.loads(reply, parse_float=Decimal) if reply else None

    return call, prefix


def signed_payment(rpc, prevout, input_sat, address):
    output_sat = input_sat - 10000
    outputs = [{address: format(Decimal(output_sat) / COIN, '.8f')}]
    unsigned = rpc('createrawtransaction', [prevout], outputs, 0, True)
    signed = rpc('signrawtransactionwithwallet', unsigned)
    if not signed['complete']:
        raise RuntimeError('fixture wallet could not sign its own payment')
    return signed['hex'], rpc('decoderawtransaction', signed['hex'])['txid'], output_sat


def require(condition, label):
    if not condition:
        raise RuntimeError(label)


def run_fixture(rpc):
    version = rpc('getnetworkinfo')['version']
    require(version // 10000 == 28, 'Core 28 required for this receipt')
    rpc('createwallet', 'scope')
    address = rpc('getnewaddress', '', 'bech32m')
    rpc('generatetoaddress', 105, address)
    coins = rpc('listunspent', 101)
    require(len(coins) >= 2, 'fixture requires two mature wallet outputs')
    inputs = [{'txid': coin['txid'], 'vout': coin['vout']} for coin in coins[:2]]
    parent, original, parent_sat = signed_payment(rpc, inputs[0], sats(coins[0]['amount']), address)
    other, other_id, _ = signed_payment(rpc, inputs[1], sats(coins[1]['amount']), address)

    observations = []

    def observe(expected, spenders, descendants):
        row = review(rpc, original, inputs)
        require(row['reason'] == expected, str(row))
        require(row['direct_spenders'] == sorted(spenders), 'wrong direct conflict set')
        require(row['original_descendants'] == descendants, 'wrong descendant count')
        require(row['eligible_for_descendant_free_review'] == (expected == 'SOLE_OBSERVED_CONFLICT_WITHOUT_DESCENDANTS'), 'wrong display disposition')
        observations.append(row)

    observe('NO_OBSERVED_MEMPOOL_SPENDER', [], None)
    require(rpc('sendrawtransaction', parent) == original, 'wrong original transaction')
    observe('SOLE_OBSERVED_CONFLICT_WITHOUT_DESCENDANTS', [original], 0)
    child, child_id, _ = signed_payment(rpc, {'txid': original, 'vout': 0}, parent_sat, address)

    def rpc_during_child_arrival(method, *args):
        result = rpc(method, *args)
        if method == 'gettxspendingprevout':
            require(rpc('sendrawtransaction', child) == child_id, 'wrong child transaction')
        return result

    raced = review(rpc_during_child_arrival, original, inputs)
    require(raced == {'eligible_for_descendant_free_review': False, 'reason': 'VIEW_CHANGED'}, str(raced))
    observe('ORIGINAL_HAS_DESCENDANTS', [original], 1)
    require(rpc('sendrawtransaction', other) == other_id, 'wrong second transaction')
    observe('OTHER_DIRECT_CONFLICT', [original, other_id], 1)
    require(all(row['tip'] == observations[0]['tip'] and row['rates_sat_per_kvb'] == observations[0]['rates_sat_per_kvb'] for row in observations), 'chain tip or policy rates changed between controls')
    require(len({row['mempool_sequence'] for row in observations}) == len(observations), 'missing mempool transition')
    return {'result': 'PASS', 'core_version': version, 'original_txid': original, 'prospective_inputs': inputs,
            'observations': observations, 'mid_read_child_arrival': raced,
            'scope': 'Presence and descendants at one live receiver. Fee arithmetic, modified fees, other admission rules and user authorization are separate checks.'}


def main():
    daemon = binary('bitcoind')
    cli = binary('bitcoin-cli', daemon)
    with tempfile.TemporaryDirectory(prefix='sitoshi-receiver-scope-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        rpc, prefix = cli_rpc(cli, datadir, port)
        node = subprocess.Popen([daemon, '-regtest', '-datadir=' + datadir, '-rpcport=' + str(port), '-listen=0', '-connect=0', '-server=1', '-fallbackfee=0.0002', '-printtoconsole=0'])
        try:
            subprocess.run(prefix + ['-rpcwait', '-rpcwaittimeout=30', 'getblockchaininfo'], capture_output=True, timeout=35, check=True)
            receipt = run_fixture(rpc)
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()
        print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
