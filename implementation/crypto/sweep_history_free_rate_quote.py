"""Measure a restored wallet's prior-rate quote using Core-signed key-path spends.

The narrow interval requires authenticated native Taproot key-only deposits and
an annex-free key-path replacement template with exactly one signature per input.
An observed witness or a host's PSBT label cannot establish that contract.
For an unqualified prior layout the stripped transaction size alone is a safe
vsize floor. An unqualified unsigned replacement needs its own upper bound.
The quote covers the integer sat/kvB comparison only.
"""
import base64
import json
import os
import secrets
import shutil
import socket
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


SAT = 100_000_000
DEPOSIT = 200_000
PRIOR_FEE = 100_000


def require(condition, message):
    if not condition:
        raise ValueError(message)


def btc(sats):
    return format(Decimal(sats) / SAT, '.8f')


def vsize(weight):
    return (weight + 3) // 4


def keypath_interval(stripped_bytes, inputs):
    require(stripped_bytes > 0 and inputs > 0, 'empty template')
    # The stripped serialization already includes the input count. SegWit
    # adds marker and flag, then a one-item stack per input. Both signature
    # lengths fit in a one-byte CompactSize. Round once per transaction.
    min_weight = 4 * stripped_bytes + 2 + inputs * (1 + 1 + 64)
    return vsize(min_weight), vsize(min_weight + inputs)


def rate_quote(prior_fee, prior_floor, replacement_ceiling):
    require(prior_fee >= 0 and min(prior_floor, replacement_ceiling) > 0,
            'invalid fee or size')
    next_rate = (1000 * prior_fee) // prior_floor + 1
    return (next_rate * replacement_ceiling + 999) // 1000


class Core:
    def __init__(self, directory):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        self.url = f'http://127.0.0.1:{port}'
        password = secrets.token_hex(24)
        self.auth = 'Basic ' + base64.b64encode(('survey:' + password).encode()).decode()
        binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
        require(binary, 'bitcoind is required')
        self.process = subprocess.Popen([binary, '-regtest', '-server', '-listen=0',
            '-connect=0', '-discover=0', '-dnsseed=0', '-rpcbind=127.0.0.1',
            '-rpcallowip=127.0.0.1', f'-rpcport={port}', '-rpcuser=survey',
            f'-rpcpassword={password}', f'-datadir={directory}', '-fallbackfee=0.0002'],
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    def rpc(self, name, *args, wallet=False):
        request = Request(self.url + ('/wallet/survey' if wallet else '/'),
            data=json.dumps({'jsonrpc': '1.0', 'id': 'survey', 'method': name,
                             'params': args}).encode(),
            headers={'Authorization': self.auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(request, timeout=45) as response:
                reply = json.load(response, parse_float=Decimal)
        except HTTPError as error:
            raise RuntimeError(f'{name}: {error.read().decode()}') from error
        require(reply.get('error') is None, str(reply.get('error')))
        return reply['result']

    def ready(self):
        deadline = time.monotonic() + 35
        while time.monotonic() < deadline:
            require(self.process.poll() is None, 'regtest node exited during startup')
            try:
                return self.rpc('getnetworkinfo')['subversion']
            except (URLError, RuntimeError, ConnectionError, TimeoutError):
                time.sleep(0.1)
        raise RuntimeError('regtest RPC startup timed out')

    def close(self):
        if self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=15)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def measure_template(core, inputs, outputs, expected_fee):
    unsigned = core.rpc('createrawtransaction', inputs, outputs)
    raw = bytes.fromhex(unsigned)
    n = len(inputs)
    expected_prefix = {252: bytes.fromhex('fc'), 253: bytes.fromhex('fdfd00')}[n]
    require(raw[4:].startswith(expected_prefix), 'unexpected input-count encoding')
    base = core.rpc('decoderawtransaction', unsigned, False)
    require(all(v['scriptSig']['hex'] == '' for v in base['vin']), 'nonempty scriptSig')
    floor, ceiling = keypath_interval(len(raw), n)
    sizes = {}
    for mode, width in [('DEFAULT', 64), ('ALL', 65)]:
        signed = core.rpc('signrawtransactionwithwallet', unsigned, [], mode, wallet=True)
        require(signed['complete'], 'incomplete wallet signature')
        tx = core.rpc('decoderawtransaction', signed['hex'], True)
        require(tx['txid'] == base['txid'] and len(tx['vin']) == n, 'template changed')
        for vin in tx['vin']:
            stack = vin['txinwitness']
            require(len(stack) == 1 and len(bytes.fromhex(stack[0])) == width,
                    'signature outside tested profile')
            if mode == 'ALL':
                require(stack[0].endswith('01'), 'unexpected sighash byte')
        admission, = core.rpc('testmempoolaccept', [signed['hex']])
        require(admission.get('allowed') is True, str(admission))
        require(admission['fees']['base'] * SAT == expected_fee, 'wrong fixture fee')
        require(admission['vsize'] == tx['vsize'], 'admission/decode size mismatch')
        sizes[mode] = tx['vsize']
    require((sizes['DEFAULT'], sizes['ALL']) == (floor, ceiling), 'endpoint mismatch')
    return {'stripped_bytes': len(raw), 'input_count_hex': expected_prefix.hex(),
            'signed_vsize': sizes, 'txid': base['txid']}


def experiment(core):
    core.rpc('createwallet', 'survey')
    def address():
        return core.rpc('getnewaddress', '', 'bech32m', wallet=True)
    miner = address()
    core.rpc('generatetoaddress', 101, miner)
    addresses = [address() for _ in range(253)]
    destinations = set(addresses)
    require(len(destinations) == len(addresses), 'repeated deposit address')
    descriptors = core.rpc('listdescriptors', wallet=True)['descriptors']
    receive = [d['desc'].split('#')[0] for d in descriptors if d['active']
               and not d.get('internal', False) and d['desc'].startswith('tr(')]
    require(len(receive) == 1 and ',' not in receive[0], 'fixture needs key-only tr(KEY)')
    funding = core.rpc('sendmany', '', {a: btc(DEPOSIT) for a in addresses}, wallet=True)
    core.rpc('generatetoaddress', 1, miner)
    detail = core.rpc('gettransaction', funding, wallet=True)
    require(detail['confirmations'] >= 1, 'funding unconfirmed')
    tx = core.rpc('decoderawtransaction', detail['hex'])
    inputs = []
    for out in tx['vout']:
        script = out['scriptPubKey']
        if script.get('address') in destinations:
            require(script['type'] == 'witness_v1_taproot' and out['value'] * SAT == DEPOSIT,
                    'deposit differs from fixture')
            inputs.append({'txid': funding, 'vout': out['n']})
    require(len(inputs) == 253, 'missing deposits')
    rows = []
    for n in (252, 253):
        amount = n * DEPOSIT - PRIOR_FEE
        recipient, change = address(), address()
        prior = measure_template(core, inputs[:n], [{recipient: btc(amount)}], PRIOR_FEE)
        replacement_fee = PRIOR_FEE + 50_000
        remainder = n * DEPOSIT - replacement_fee
        replacement = measure_template(core, inputs[:n],
            [{recipient: btc(remainder - DEPOSIT)}, {change: btc(DEPOSIT)}], replacement_fee)
        p, r = prior['signed_vsize'], replacement['signed_vsize']
        quote = rate_quote(PRIOR_FEE, p['DEFAULT'], r['ALL'])
        stripped_quote = rate_quote(PRIOR_FEE, prior['stripped_bytes'], r['ALL'])
        require(stripped_quote >= quote, 'fallback reduced quote')
        for held in p.values():
            for proposed in r.values():
                require(1000 * quote // proposed > 1000 * PRIOR_FEE // held,
                        'quote fails signed size pair')
        require(1000 * (quote - 1) // r['ALL'] <= 1000 * PRIOR_FEE // p['DEFAULT'],
                'one satoshi lower still clears worst signed pair')
        rows.append({'inputs': n, 'prior': prior, 'replacement': replacement,
                     'prior_fee_sat': PRIOR_FEE, 'key_only_rate_quote_sat': quote,
                     'stripped_only_prior_rate_quote_sat': stripped_quote})
    return rows


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-rate-') as directory:
        core = Core(Path(directory))
        try:
            version = core.ready()
            rows = experiment(core)
        finally:
            core.close()
    print(json.dumps({'result': 'PASS', 'core': version, 'rows': rows,
        'scope': 'Individually admissible signed templates. Quotes cover strict integer sat/kvB comparison only.'}))


if __name__ == '__main__':
    main()
