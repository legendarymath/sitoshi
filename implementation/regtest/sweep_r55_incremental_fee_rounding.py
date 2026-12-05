"""Measure the R5.5 display's one-bump boundary against Bitcoin Core 28 admission."""
import base64
import hashlib
import http.client
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_r55_incremental_fee_rounding.json'
VERIFY = 'python3 implementation/regtest/sweep_r55_incremental_fee_rounding.py'
RATE = 1500
START_FEE = 2400
DEPOSIT = 100000
COIN = Decimal(100000000)


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def btc(sats):
    return format(Decimal(sats) / COIN, '.8f')


def sats(amount):
    scaled = Decimal(amount) * COIN
    check(scaled == scaled.to_integral_value(), 'fractional satoshi in RPC response')
    return int(scaled)


class RpcError(Exception):
    def __init__(self, error):
        super().__init__(error['message'])
        self.code = error['code']


class Core:
    def __init__(self, directory, port):
        self.cookie = directory / 'regtest' / '.cookie'
        self.port = port

    def call(self, method, *params, wallet=False):
        token = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=30)
        try:
            conn.request('POST', '/wallet/rounding' if wallet else '/',
                         json.dumps({'id': 1, 'method': method, 'params': params}),
                         {'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'})
            reply = json.loads(conn.getresponse().read(), parse_float=Decimal)
        finally:
            conn.close()
        if reply.get('error'):
            raise RpcError(reply['error'])
        return reply['result']

    def address(self):
        return self.call('getnewaddress', '', 'bech32m', wallet=True)


def signed(core, inputs, destinations, fee, padding):
    check(1 <= padding <= 75, 'padding outside single-byte push range')
    recipient, change = destinations
    outputs = [{recipient: btc(1000000)},
               {change: btc(len(inputs) * DEPOSIT - 1000000 - fee)},
               {'data': '00' * padding}]
    unsigned = core.call('createrawtransaction', inputs, outputs)
    result = core.call('signrawtransactionwithwallet', unsigned, wallet=True)
    check(result['complete'], 'wallet did not sign every input')
    tx = core.call('decoderawtransaction', result['hex'])
    check([(v['txid'], v['vout'], v['sequence']) for v in tx['vin']] ==
          [(v['txid'], v['vout'], v['sequence']) for v in inputs], 'input mismatch')
    check(all(len(v['txinwitness']) == 1 and len(bytes.fromhex(v['txinwitness'][0])) == 64
              for v in tx['vin']), 'unexpected Taproot witness')
    measured = len(inputs) * DEPOSIT - sum(sats(v['value']) for v in tx['vout'])
    check(measured == fee, 'signed fee mismatch')
    return {'raw': result['hex'], 'txid': tx['txid'], 'wtxid': tx['hash'],
            'weight': tx['weight'], 'vsize': tx['vsize'], 'fee_sat': measured}


def fund(core, miner):
    addresses = [core.address() for _ in range(50)]
    check(len(set(addresses)) == len(addresses), 'duplicate deposit address')
    txid = core.call('sendmany', '', {a: btc(DEPOSIT) for a in addresses}, wallet=True)
    block = core.call('generatetoaddress', 1, miner)[0]
    tx = core.call('getrawtransaction', txid, 1, block)
    by_address = {v['scriptPubKey'].get('address'): v for v in tx['vout']}
    inputs = []
    for address in addresses:
        v = by_address[address]
        coin = core.call('gettxout', txid, v['n'])
        check(coin and sats(coin['value']) == DEPOSIT and
              coin['scriptPubKey']['address'] == address, 'funding output mismatch')
        inputs.append({'txid': txid, 'vout': v['n'], 'sequence': 4294967293})
    return inputs


def trial(core, miner, inputs, target):
    check(core.call('getrawmempool') == [], 'expected an empty mempool')
    destinations = (core.address(), core.address())
    probe = signed(core, inputs, destinations, START_FEE, 8)
    pad = 8 + target - probe['vsize']
    parent = signed(core, inputs, destinations, START_FEE, pad)
    floor, remainder = divmod(RATE * target, 1000)
    display_delta = floor + int(remainder != 0)
    candidates = [signed(core, inputs, destinations, START_FEE + delta, pad)
                  for delta in range(floor - 1, display_delta + 2)]
    check(all(tx['vsize'] == target and tx['weight'] == parent['weight']
              for tx in [parent, *candidates]), 'signed sizes differ')
    check(core.call('sendrawtransaction', parent['raw']) == parent['txid'], 'parent admission failed')
    attempts = []
    winner = None
    for tx in candidates:
        row = {'txid': tx['txid'], 'fee_sat': tx['fee_sat'], 'delta_sat': tx['fee_sat'] - START_FEE}
        try:
            admitted = core.call('sendrawtransaction', tx['raw'])
        except RpcError as err:
            check(err.code == -26 and 'fee' in str(err).lower(), f'unexpected rejection: {err}')
            check(core.call('getrawmempool') == [parent['txid']], 'rejection displaced parent')
            attempts.append(dict(row, admitted=False, rpc_code=err.code, reason=str(err)))
            continue
        check(admitted == tx['txid'] and core.call('getrawmempool') == [admitted],
              'replacement admission did not displace parent')
        attempts.append(dict(row, admitted=True))
        winner = tx
        break
    check(winner is not None and len(attempts) >= 2 and
          attempts[-2]['delta_sat'] + 1 == attempts[-1]['delta_sat'],
          f'failed to bracket admission to one satoshi: {attempts}')
    entry = core.call('getmempoolentry', winner['txid'])
    check(sats(entry['fees']['base']) == winner['fee_sat'] and entry['vsize'] == target,
          'mempool fee or size mismatch')
    block = core.call('generatetoaddress', 1, miner)[0]
    mined = core.call('getrawtransaction', winner['txid'], 1, block)
    check(mined['hex'] == winner['raw'] and core.call('getblock', block, 1)['tx'][1:] == [winner['txid']],
          'mined bytes or block contents mismatch')
    paid = len(inputs) * DEPOSIT - sum(sats(v['value']) for v in mined['vout'])
    check(paid == winner['fee_sat'], 'mined fee mismatch')
    return {'signed_vsize': target, 'signed_weight': winner['weight'], 'parent_txid': parent['txid'],
            'starting_fee_sat': START_FEE, 'r55_formula_delta_sat': display_delta,
            'first_admitted_delta_sat': paid - START_FEE, 'mined_fee_sat': paid,
            'formula_minus_observed_sat': START_FEE + display_delta - paid,
            'mined_wtxid': mined['hash'], 'block_hash': block, 'attempts': attempts}


def run(core):
    network = core.call('getnetworkinfo')
    check(network['version'] // 10000 == 28, 'requires Bitcoin Core 28')
    check(core.call('getblockchaininfo')['chain'] == 'regtest', 'requires regtest')
    policy = core.call('getmempoolinfo')
    fees = {k: sats(policy[k]) for k in ('minrelaytxfee', 'incrementalrelayfee', 'mempoolminfee')}
    check(all(v == RATE for v in fees.values()), f'unexpected fee policy: {fees}')
    core.call('createwallet', 'rounding')
    miner = core.address()
    core.call('generatetoaddress', 101, miner)
    inputs = fund(core, miner)
    rows = [trial(core, miner, inputs[:25], 1596), trial(core, miner, inputs[25:], 1597)]
    check(rows[0]['formula_minus_observed_sat'] == 0, 'integer control disagrees with Core')
    return {'schema': 'sitoshi/r55-incremental-fee-rounding/1', 'core': network['subversion'],
            'core_version': network['version'], 'policy_sat_per_kvb': fees, 'trials': rows,
            'scope': 'Single direct conflicts with confirmed inputs and no descendants. Standard Taproot key-path transactions matched by vsize to test the published display formula.',
            'verify_cmd': VERIFY}


def main():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    check(binary, 'bitcoind must be on PATH or supplied via BITCOIND')
    with tempfile.TemporaryDirectory(prefix='sitoshi-r55-rounding-') as tmp:
        directory = Path(tmp)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        core = Core(directory, port)
        proc = subprocess.Popen([binary, '-regtest', '-server=1', '-listen=0', '-connect=0',
                                 '-printtoconsole=0', f'-datadir={tmp}', f'-rpcport={port}',
                                 '-fallbackfee=0.00020000', '-minrelaytxfee=' + btc(RATE),
                                 '-incrementalrelayfee=' + btc(RATE)])
        try:
            deadline = time.monotonic() + 45
            while True:
                check(proc.poll() is None, 'isolated bitcoind exited during startup')
                try:
                    core.call('getblockchaininfo')
                    break
                except (OSError, RpcError, http.client.HTTPException):
                    check(time.monotonic() < deadline, 'bitcoind RPC startup timed out')
                    time.sleep(0.1)
            result = run(core)
        finally:
            if proc.poll() is None:
                proc.terminate()
            try:
                proc.wait(timeout=20)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()
    payload = (json.dumps(result, indent=2, sort_keys=True) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as out:
        out.write(payload)
        tmp_path = Path(out.name)
    try:
        os.replace(tmp_path, DATASET)
    finally:
        tmp_path.unlink(missing_ok=True)
    print(json.dumps({'result': 'PASS', 'core': result['core'], 'dataset': str(DATASET.relative_to(ROOT)),
                      'sha256': hashlib.sha256(DATASET.read_bytes()).hexdigest(),
                      'trials': [{k: row[k] for k in ('signed_vsize', 'r55_formula_delta_sat',
                                 'first_admitted_delta_sat', 'mined_fee_sat')} for row in result['trials']]}))


if __name__ == '__main__':
    main()
