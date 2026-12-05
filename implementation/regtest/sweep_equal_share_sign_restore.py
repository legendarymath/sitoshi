"""Exercise the restricted equal-share wallet profile on ordinary Taproot spends.

Run from the repository root. The archive wallet independently supplies confirmed
history for all cases, including layouts the guarded wallet refuses to sign.
"""
import base64
import hashlib
import json
import os
import secrets
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

CAP = 10280
COIN = Decimal(100000000)
# name, fee, amount moved from left output to right output, expected verdict
CASES = (
    ('ordinary', 2000, 0, 'accept'),
    ('exhausted', CAP, 0, 'accept'),
    ('odd_residual', 2001, 0, 'odd residual'),
    ('unequal_change', 2000, 1, 'unequal change'),
    ('above_cap', CAP + 2, 0, 'fee outside allowance'),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sats(value):
    scaled = Decimal(str(value)) * COIN
    require(scaled == scaled.to_integral_value(), 'fractional satoshi')
    return int(scaled)


def btc(amount):
    return format(Decimal(amount) / COIN, '.8f')


class Core:
    def __init__(self, config):
        self.config = config

    def call(self, method, *params, wallet=None):
        url = 'http://127.0.0.1:' + str(self.config['port'])
        if wallet is not None:
            url += '/wallet/' + wallet
        auth = base64.b64encode(('bench:' + self.config['password']).encode()).decode()
        body = json.dumps({'id': 1, 'method': method, 'params': params}).encode()
        req = Request(url, body, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=30) as response:
                reply = json.load(response, parse_float=Decimal)
        except HTTPError as err:
            detail = err.read().decode(errors='replace')[:1500]
            raise RuntimeError(method + ' ' + detail) from err
        if reply.get('error'):
            raise RuntimeError(f'{method} {reply["error"]}')
        return reply['result']

    def address(self, wallet):
        return self.call('getnewaddress', '', 'bech32m', wallet=wallet)


def split_decision(pin, tx, prev):
    inputs = tx['vin']
    require(len(inputs) == 1, 'expected one enrolled input')
    require((inputs[0]['txid'], inputs[0]['vout']) == (pin['txid'], pin['vout']), 'wrong enrolled outpoint')
    require(prev['scriptPubKey']['hex'] == pin['script'] and sats(prev['value']) == pin['amount_sat'], 'funding pin mismatch')
    outputs = tx['vout']
    require([o['scriptPubKey']['hex'] for o in outputs] == pin['change_scripts'], 'change layout differs from enrollment')
    left, right = [sats(o['value']) for o in outputs]
    fee = sats(prev['value']) - left - right
    residual = pin['cap_sat'] - fee
    result = {'fee_sat': fee, 'output_sat': [left, right], 'shares_sat': None}
    if fee < 0 or residual < 0:
        result['verdict'] = 'fee outside allowance'
    elif left != right:
        result['verdict'] = 'unequal change'
    elif residual % 2:
        result['verdict'] = 'odd residual'
    else:
        result.update(verdict='accept', shares_sat=[residual // 2, residual // 2])
    return result


def sign_and_send(core, psbt, wallet):
    unsigned = core.call('decodepsbt', psbt)['tx']['txid']
    signed = core.call('walletprocesspsbt', psbt, wallet=wallet)
    require(signed['complete'], 'wallet did not complete fixture')
    final = core.call('finalizepsbt', signed['psbt'])
    require(final['complete'], 'finalization failed')
    txid = core.call('sendrawtransaction', final['hex'])
    require(txid == unsigned, 'Taproot signing changed stripped transaction identity')
    return txid


def restore(request):
    core = Core(request['config'])
    block = core.call('getblock', request['block'], 3)
    require(core.call('getblockhash', block['height']) == block['hash'], 'inactive settlement block')
    pins = {(p['txid'], p['vout']): p for p in request['pins']}
    history = {}
    for tx in block['tx']:
        for vin in tx['vin']:
            pin = pins.get((vin.get('txid'), vin.get('vout')))
            if pin is None:
                continue
            label = pin['label']
            require(label not in history, 'duplicate settlement for one pin')
            result = split_decision(pin, tx, vin['prevout'])
            require(result['fee_sat'] == sats(tx['fee']), 'Core and restored fee disagree')
            history[label] = dict(result, txid=tx['txid'], weight_wu=tx['weight'])
    return history


def exercise(core):
    for wallet in ('miner', 'guarded', 'archive'):
        core.call('createwallet', wallet)
    mine_to = core.address('miner')
    core.call('generatetoaddress', 101, mine_to)
    funding_outputs = {}
    fixtures = []
    for wallet in ('guarded', 'archive'):
        for name, fee, delta, expected in CASES:
            addr = core.address(wallet)
            # An odd fee requires an odd root value to isolate odd residual from unequal outputs.
            amount = 600000 + fee % 2
            funding_outputs[addr] = btc(amount)
            changes = [core.address(wallet), core.address(wallet)]
            fixtures.append((wallet, name, fee, delta, expected, addr, changes, amount))
    funding = core.call('sendmany', '', funding_outputs, wallet='miner')
    funding_block = core.call('generatetoaddress', 1, mine_to)[0]
    funding_tx = core.call('getrawtransaction', funding, True, funding_block)
    by_script = {out['scriptPubKey']['hex']: out for out in funding_tx['vout']}
    pins, reviewed, submitted = [], {}, {}
    guarded_sign_calls = {case[0]: 0 for case in CASES}
    for wallet, name, fee, delta, expected, addr, changes, amount in fixtures:
        script = core.call('getaddressinfo', addr, wallet=wallet)['scriptPubKey']
        out = by_script[script]
        scripts = [core.call('getaddressinfo', a, wallet=wallet)['scriptPubKey'] for a in changes]
        require(sats(out['value']) == amount and len(set(scripts)) == 2, 'invalid enrollment fixture')
        label = wallet + '/' + name
        pin = dict(label=label, txid=funding, vout=out['n'], amount_sat=amount, script=script, change_scripts=scripts, cap_sat=CAP)
        pins.append(pin)
        half = (amount - fee) // 2
        outputs = [{changes[0]: btc(half - delta)}, {changes[1]: btc(half + delta)}]
        psbt = core.call('createpsbt', [{'txid': funding, 'vout': out['n']}], outputs)
        if wallet == 'guarded':
            tx = core.call('decodepsbt', psbt)['tx']
            prev = core.call('gettxout', funding, out['n'], True)
            result = split_decision(pin, tx, prev)
            require(result['verdict'] == expected and result['fee_sat'] == fee, 'unexpected pre-sign decision for ' + name)
            reviewed[name] = result
            if result['verdict'] != 'accept':
                continue
            guarded_sign_calls[name] += 1
        submitted[label] = sign_and_send(core, psbt, wallet)
    settlement = core.call('generatetoaddress', 1, mine_to)[0]
    # The child gets only enrollment pins, RPC access and the block locator.
    request = {'pins': pins, 'config': core.config, 'block': settlement}
    child = subprocess.run([sys.executable, str(Path(__file__).resolve()), '--restore'], input=json.dumps(request), text=True, capture_output=True, timeout=90)
    require(child.returncode == 0, 'restore worker failed: ' + child.stderr[-2000:])
    history = json.loads(child.stdout)
    require(set(history) == set(submitted), 'restored transaction inventory differs')
    for label, txid in submitted.items():
        require(history[label]['txid'] == txid, 'different transaction restored for ' + label)
    for name, fee, _, expected in CASES:
        oracle = [(CAP - fee) // 2] * 2 if expected == 'accept' else None
        require(reviewed[name]['shares_sat'] == oracle, 'incorrect approved shares')
        require(guarded_sign_calls[name] == int(expected == 'accept'), 'unexpected signature release')
        for wallet in ('guarded', 'archive'):
            label = wallet + '/' + name
            if label in history:
                require(all(history[label][k] == v for k, v in reviewed[name].items()), 'sign/restore disagreement for ' + label)
    for pin in pins:
        if pin['label'] not in submitted:
            require(core.call('gettxout', pin['txid'], pin['vout'], True) is not None, 'refused root was spent')

    ordinary = history['guarded/ordinary']
    spends = []
    for index, share in enumerate(ordinary['shares_sat']):
        utxo = core.call('gettxout', ordinary['txid'], index, True)
        amount = sats(utxo['value'])
        dest = core.address('miner')
        psbt = core.call('createpsbt', [{'txid': ordinary['txid'], 'vout': index}], [{dest: btc(amount - share)}])
        spends.append(sign_and_send(core, psbt, 'guarded'))
    tip = core.call('generatetoaddress', 1, mine_to)[0]
    confirmed = {tx['txid']: tx for tx in core.call('getblock', tip, 3)['tx']}
    children = []
    for index, txid in enumerate(spends):
        tx = confirmed[txid]
        vin, = tx['vin']
        require((vin['txid'], vin['vout']) == (ordinary['txid'], index), 'unexpected child prevout')
        fee = sats(vin['prevout']['value']) - sum(sats(o['value']) for o in tx['vout'])
        require(fee == sats(tx['fee']) == ordinary['shares_sat'][index], 'settled fee differs from restored allowance')
        children.append(dict(txid=txid, fee_sat=fee, weight_wu=tx['weight']))
    total = ordinary['fee_sat'] + sum(c['fee_sat'] for c in children)
    require(total == CAP, 'settled branch fees do not exhaust exactly one cap')
    return dict(schema='sitoshi/regtest/equal-share-sign-restore/1', core_version=core.call('getnetworkinfo')['version'], source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), funding_block=funding_block, settlement_block=settlement, child_block=tip, enrollment_cap_sat=CAP, pre_sign=reviewed, guarded_walletprocesspsbt_calls=guarded_sign_calls, restored=history, settled_children=children, settled_family_fee_sat=total, scope='One-input, two pinned change scripts in fixed order, equal output values and an evenly divisible residual. Host wallet policy on native Taproot; Core validates the Bitcoin spends. ML-DSA, general S10 splits, device-authorized rollover and hardware persistence are outside this fixture.')


def main():
    daemon = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not daemon:
        candidates = sorted(Path('/workspace/sitoshi').glob('bitcoin*/bin/bitcoind'))
        require(bool(candidates), 'bitcoind must be on PATH or supplied through BITCOIND')
        daemon = str(candidates[0])
    with tempfile.TemporaryDirectory(prefix='sitoshi-equal-share-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        config = {'port': port, 'password': secrets.token_hex(24)}
        core = Core(config)
        args = [daemon, '-regtest', '-server=1', '-listen=0', '-connect=0', '-discover=0', '-txindex=1', '-fallbackfee=0.00002000', '-printtoconsole=0', '-datadir=' + datadir, '-rpcport=' + str(port), '-rpcuser=bench', '-rpcpassword=' + config['password']]
        proc = subprocess.Popen(args, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
        try:
            for _ in range(300):
                if proc.poll() is not None:
                    raise RuntimeError('regtest startup failed: ' + proc.stderr.read()[-1000:])
                try:
                    chain = core.call('getblockchaininfo')
                    break
                except (URLError, RuntimeError, OSError):
                    time.sleep(0.1)
            else:
                raise RuntimeError('regtest RPC startup timeout')
            require(chain['chain'] == 'regtest' and chain['blocks'] == 0, 'expected a fresh regtest node')
            result = exercise(core)
        finally:
            if proc.poll() is None:
                try:
                    core.call('stop')
                except (URLError, RuntimeError, OSError):
                    proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
            proc.stderr.close()
    target = Path(__file__).resolve().parents[2] / 'benchmarks' / 'sweep_equal_share_sign_restore.json'
    target.parent.mkdir(parents=True, exist_ok=True)
    data = (json.dumps(result, indent=2, sort_keys=True) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=target.parent, delete=False) as out:
        out.write(data)
        temp = Path(out.name)
    try:
        os.replace(temp, target)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'dataset': 'benchmarks/' + target.name, 'sha256': hashlib.sha256(data).hexdigest(), 'core_version': result['core_version'], 'guarded_signing_calls': result['guarded_walletprocesspsbt_calls'], 'archive_verdicts': {k: v['verdict'] for k, v in result['restored'].items() if k.startswith('archive/')}, 'settled_children': result['settled_children'], 'settled_family_fee_sat': result['settled_family_fee_sat']}, sort_keys=True))


if __name__ == '__main__':
    if sys.argv[1:] == ['--restore']:
        print(json.dumps(restore(json.load(sys.stdin))))
    else:
        main()
