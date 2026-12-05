"""Measure a wallet's fee quote for replacing two independent self-payments on Core 28."""

import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path


SAT = 100_000_000
WALLET = 'surveyor'


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def binary(name):
    override = os.environ.get(name.upper().replace('-', '_'))
    found = shutil.which(override or name)
    if found:
        return found
    for root in (Path('/opt'), Path('/usr/local'), Path('/root')):
        for path in sorted(root.glob('bitcoin*/bin/' + name)):
            if os.access(path, os.X_OK):
                return str(path)
    raise FileNotFoundError(name)


def satoshis(amount):
    value = Decimal(str(amount)) * SAT
    check(value == value.to_integral_value(), 'fractional satoshi in Core receipt')
    return int(value)


def rpc_arg(value):
    return value if isinstance(value, str) else json.dumps(value, separators=(',', ':'))


def run_trial(rpc, rates, expected_binding):
    def wallet(method, *args):
        return rpc(method, *args, wallet=True)

    # Each prior spends its own confirmed coinbase. Both return all change to this wallet.
    funds = sorted(wallet('listunspent', 101), key=lambda row: (row['txid'], row['vout']))
    funds = [row for row in funds if row['spendable'] and row['safe']][:2]
    check(len(funds) == 2, 'need two mature wallet outputs')
    address = wallet('getnewaddress', '', 'bech32m')

    def signed(inputs, fee):
        prevouts = [{'txid': row['txid'], 'vout': row['vout'], 'sequence': 4294967293} for row in inputs]
        returned = sum(satoshis(row['amount']) for row in inputs) - fee
        check(returned > 0, 'fee exceeds input value')
        amount = format(Decimal(returned) / SAT, '.8f')
        raw = rpc('createrawtransaction', prevouts, [{address: amount}])
        result = wallet('signrawtransactionwithwallet', raw, [], 'DEFAULT')
        check(result['complete'], 'incomplete wallet signature')
        decoded = rpc('decoderawtransaction', result['hex'])
        check(all(len(row['txinwitness']) == 1 and len(row['txinwitness'][0]) == 128 for row in decoded['vin']), 'expected 64-byte Taproot key-path signatures')
        return result['hex'], decoded

    def mempool_fee(txid, fee, size):
        entry = rpc('getmempoolentry', txid)
        check(satoshis(entry['fees']['base']) == fee and entry['vsize'] == size, 'mempool fee or signed size differs')
        return entry

    check(rpc('getrawmempool') == [], 'trial requires an empty mempool')
    priors = []
    for fund, rate in zip(funds, rates):
        _, template = signed([fund], 1000)
        size = template['vsize']
        fee = size * rate
        raw, decoded = signed([fund], fee)
        check(decoded['vsize'] == size, 'prior signed size changed')
        txid = rpc('sendrawtransaction', raw)
        check(txid == decoded['txid'], 'unexpected prior txid')
        mempool_fee(txid, fee, size)
        priors.append({'txid': txid, 'vsize': size, 'fee_sat': fee, 'sat_per_vb': rate})

    prior_ids = {row['txid'] for row in priors}
    check(set(rpc('getrawmempool')) == prior_ids, 'unexpected transaction in trial mempool')
    for prior in priors:
        entry = mempool_fee(prior['txid'], prior['fee_sat'], prior['vsize'])
        check(entry['ancestorcount'] == entry['descendantcount'] == 1, 'priors must be independent and childless')

    mempool = rpc('getmempoolinfo')
    increment = satoshis(mempool['incrementalrelayfee'])
    check(increment == 1000 and satoshis(mempool['mempoolminfee']) == 1000, 'expected a fixed 1 sat/vB peer policy')
    orders = []
    winner = None
    for name, inputs in [('forward', funds), ('reverse', list(reversed(funds)))]:
        _, template = signed(inputs, 2000)
        size = template['vsize']
        # This fixture uses integral prior sat/vB rates, integral relay sat/vB,
        # and a replacement below 1,000 vB. A single extra satoshi therefore
        # raises the rounded sat/kvB rate strictly above an equal-rate prior.
        check(size < 1000, 'fixture exceeded the scope of the strict-rate formula')
        eviction = sum(row['fee_sat'] for row in priors) + size * increment // 1000
        direct_rate = max(row['sat_per_vb'] for row in priors) * size + 1
        check(eviction != direct_rate, 'fixture failed to isolate a binding rule')
        binding = 'combined_fees' if eviction > direct_rate else 'direct_feerate'
        check(binding == expected_binding, 'fixture exercised the wrong fee boundary')
        quote = max(eviction, direct_rate)
        observations = []
        for fee in sorted({eviction, direct_rate, quote - 1, quote}):
            raw, decoded = signed(inputs, fee)
            check(decoded['vsize'] == size, 'candidate changed signed size')
            row, = rpc('testmempoolaccept', [raw])
            reason = row.get('reject-reason', '')
            observations.append({'fee_sat': fee, 'allowed': row['allowed'], 'reason': reason})
            check(row['allowed'] == (fee == quote), f'{name} fee {fee}, quote {quote}, Core returned {row}')
            if row['allowed']:
                check(row['vsize'] == size and satoshis(row['fees']['base']) == fee, 'admission receipt differs from quote')
                winner = (raw, decoded['txid'], fee, size)
            else:
                check('insufficient fee' in reason.lower(), f'unrelated refusal at {fee}: {reason}')
        orders.append({'order': name, 'signed_vb': size, 'combined_fee_threshold_sat': eviction, 'direct_rate_threshold_sat': direct_rate, 'quote_sat': quote, 'binding': binding, 'observations': observations})

    check(orders[0]['quote_sat'] == orders[1]['quote_sat'], 'input order changed the quote')
    check(set(rpc('getrawmempool')) == prior_ids, 'admission probes altered the held transactions')
    raw, txid, mined_fee, size = winner
    check(rpc('sendrawtransaction', raw) == txid, 'broadcast txid differs')
    check(rpc('getrawmempool') == [txid], 'broadcast failed to replace both priors')
    mempool_fee(txid, mined_fee, size)
    block_hash, = rpc('generatetoaddress', 1, address)
    block = rpc('getblock', block_hash, 1)
    check(block['tx'][1:] == [txid], 'mined transaction differs from the accepted sweep')
    # bitcoin-cli parses getblockstats' hash_or_height as JSON, so a hash needs JSON quotes.
    stats = rpc('getblockstats', json.dumps(block_hash), ['totalfee'])
    check(stats['totalfee'] == mined_fee, 'mined fee differs from the wallet quote')
    return {'priors': priors, 'input_orders': orders, 'mined_txid': txid, 'block_hash': block_hash, 'mined_fee_sat': mined_fee}


def main():
    daemon, cli = binary('bitcoind'), binary('bitcoin-cli')
    with tempfile.TemporaryDirectory(prefix='surveyor-two-payments-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        common = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(port)]
        args = [daemon, *common, '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-networkactive=0', '-fallbackfee=0.00002000', '-minrelaytxfee=0.00001000', '-incrementalrelayfee=0.00001000', '-printtoconsole=0']
        node = subprocess.Popen(args, stdout=subprocess.DEVNULL)

        def rpc(method, *args, wallet=False):
            command = [cli, *common] + (['-rpcwallet=' + WALLET] if wallet else [])
            run = subprocess.run(command + [method] + [rpc_arg(arg) for arg in args], capture_output=True, text=True, timeout=90)
            if run.returncode:
                raise RuntimeError(f'{method}: {run.stderr.strip()}')
            output = run.stdout.strip()
            if output.startswith(('[', '{')):
                return json.loads(output, parse_float=Decimal)
            return output

        try:
            deadline = time.monotonic() + 45
            while True:
                check(node.poll() is None, 'private regtest node exited during startup')
                try:
                    network = rpc('getnetworkinfo')
                    break
                except RuntimeError:
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.2)
            check(280000 <= network['version'] < 290000, 'this receipt requires Bitcoin Core 28.x')
            check(rpc('getblockchaininfo')['chain'] == 'regtest', 'expected private regtest')
            rpc('createwallet', WALLET)
            mining_address = rpc('getnewaddress', '', 'bech32m', wallet=True)
            rpc('generatetoaddress', 110, mining_address)
            trials = [run_trial(rpc, (8, 8), 'combined_fees'), run_trial(rpc, (6, 90), 'direct_feerate')]
            print(json.dumps({'result': 'PASS', 'core_version': network['version'], 'scope': 'two childless confirmed-input self-payments, Taproot DEFAULT, fixed relay policy, integral prior rates', 'trials': trials}, sort_keys=True))
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()


if __name__ == '__main__':
    main()
