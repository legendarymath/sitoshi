"""Measure exact pre-sign key-path sweep quotes against Bitcoin Core regtest."""
import base64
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
DATASET = ROOT / 'benchmarks' / 'sweep_psbt_compactsize_weight.json'
VERIFY = 'python3 implementation/regtest/sweep_psbt_compactsize_weight.py'
SHAPES = [(1, 1), (2, 1), (3, 1), (4, 1), (13, 1), (252, 1), (253, 1),
          (1, 252), (1, 253), (252, 252), (253, 253)]
DEPOSIT_SAT = 1_000_000
FEE_SAT = 50_000


def check(condition, detail):
    if not condition:
        raise ValueError(str(detail))


def btc(sats):
    return format(Decimal(sats).scaleb(-8), '.8f')


class Core:
    def __init__(self, directory, port):
        self.cookie = directory / 'regtest' / '.cookie'
        self.port = port

    def call(self, method, *params, wallet=False):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        connection = http.client.HTTPConnection('127.0.0.1', self.port, timeout=90)
        try:
            body = json.dumps({'id': 1, 'method': method, 'params': params})
            headers = {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'}
            connection.request('POST', '/wallet/weights' if wallet else '/', body, headers)
            response = connection.getresponse()
            payload = json.loads(response.read())
            if payload.get('error') is not None:
                raise RuntimeError(f'{method} failed: {payload["error"]}')
            check(response.status == 200, (method, response.status))
            return payload['result']
        finally:
            connection.close()


def funding(core):
    core.call('createwallet', 'weights')
    mine_to = core.call('getnewaddress', '', 'bech32m', wallet=True)
    core.call('generatetoaddress', 101, mine_to)
    addresses = [core.call('getnewaddress', '', 'bech32m', wallet=True) for _ in range(253)]
    amounts = {address: btc(DEPOSIT_SAT) for address in addresses}
    txid = core.call('sendmany', '', amounts, wallet=True)
    core.call('generatetoaddress', 1, mine_to)
    raw = core.call('gettransaction', txid, wallet=True)['hex']
    decoded = core.call('decoderawtransaction', raw)
    indexes = {}
    for output in decoded['vout']:
        script = output['scriptPubKey']
        address = script.get('address')
        if address in amounts:
            check(script['type'] == 'witness_v1_taproot', address)
            check(Decimal(str(output['value'])) == Decimal(btc(DEPOSIT_SAT)), address)
            check(address not in indexes, address)
            indexes[address] = output['n']
    check(len(indexes) == len(addresses), 'funding outputs missing')
    return addresses, [{'txid': txid, 'vout': indexes[address]} for address in addresses]


def measure(core, addresses, prevouts, n_in, n_out):
    share, remainder = divmod(n_in * DEPOSIT_SAT - FEE_SAT, n_out)
    outputs = [{address: btc(share + int(i < remainder))}
               for i, address in enumerate(addresses[:n_out])]
    unsigned = core.call('createpsbt', prevouts[:n_in], outputs)
    psbt = core.call('walletprocesspsbt', unsigned, False, wallet=True)['psbt']
    tx = core.call('decodepsbt', psbt)['tx']
    base = tx['size']
    check(tx['weight'] == 4 * base, 'PSBT transaction already carries witness data')
    check((len(tx['vin']), len(tx['vout'])) == (n_in, n_out), 'PSBT shape changed')
    estimate = core.call('analyzepsbt', psbt).get('estimated_vsize')
    row = {'inputs': n_in, 'outputs': n_out, 'unsigned_bytes': base,
           'core_estimated_vb': estimate, 'modes': {}}
    for mode, sig_bytes in [('DEFAULT', 64), ('ALL', 65)]:
        # Marker and flag add two bytes. Each input has one item and a one-byte length.
        quote_wu = base * 4 + 2 + n_in * (2 + sig_bytes)
        quote_vb = (quote_wu + 3) // 4
        signed = core.call('walletprocesspsbt', psbt, True, mode, wallet=True)
        check(signed['complete'], (n_in, n_out, mode, 'wallet signature missing'))
        final = core.call('finalizepsbt', signed['psbt'])
        check(final['complete'], 'PSBT finalization incomplete')
        actual = core.call('decoderawtransaction', final['hex'])
        check(actual['txid'] == tx['txid'], 'signing changed the base transaction')
        for vin in actual['vin']:
            witness = vin['txinwitness']
            check(len(witness) == 1, 'unexpected key-path witness shape')
            signature = bytes.fromhex(witness[0])
            check(len(signature) == sig_bytes, (mode, len(signature)))
            if mode == 'ALL':
                check(signature[-1] == 1, 'unexpected explicit sighash byte')
        check((actual['weight'], actual['vsize']) == (quote_wu, quote_vb),
              (n_in, n_out, mode, quote_wu, actual['weight'], actual['vsize']))
        admission = core.call('testmempoolaccept', [final['hex']])[0]
        check(admission.get('allowed') is True, admission)
        check(admission['vsize'] == quote_vb, admission)
        check(Decimal(str(admission['fees']['base'])) == Decimal(btc(FEE_SAT)), admission)
        row['modes'][mode] = {'quoted_wu': quote_wu, 'signed_wu': actual['weight'],
                              'quoted_vb': quote_vb, 'admission_vb': admission['vsize'],
                              'allowed': True, 'wtxid': actual['hash']}
    if estimate is not None:
        row['rounded_estimate_plus_ceil_inputs_over_four_vb'] = estimate + (n_in + 3) // 4
        row['rounded_quote_minus_signed_all_vb'] = (
            row['rounded_estimate_plus_ceil_inputs_over_four_vb'] - row['modes']['ALL']['admission_vb'])
    return row


def experiment(core):
    version = core.call('getnetworkinfo')['subversion']
    check(core.call('getblockchaininfo')['chain'] == 'regtest', 'expected regtest')
    addresses, prevouts = funding(core)
    rows = [measure(core, addresses, prevouts, n, m) for n, m in SHAPES]
    shapes = {(r['inputs'], r['outputs']): r for r in rows}
    control = shapes[13, 1]['modes']
    check([control[m]['admission_vb'] for m in ('DEFAULT', 'ALL')] == [801, 805], 'Turn 577 control')
    input_delta = shapes[253, 1]['unsigned_bytes'] - shapes[252, 1]['unsigned_bytes']
    output_delta = shapes[1, 253]['unsigned_bytes'] - shapes[1, 252]['unsigned_bytes']
    check(input_delta == 41 + 2, ('input CompactSize transition', input_delta))
    check(output_delta == 43 + 2, ('output CompactSize transition', output_delta))
    check(shapes[253, 253]['unsigned_bytes'] - shapes[252, 252]['unsigned_bytes'] == input_delta + output_delta,
          'combined input and output transition')
    return {'result': 'PASS', 'core': version, 'scope': 'standard P2TR key path, no annex, uniformly DEFAULT or ALL',
            'verify_cmd': VERIFY, 'fee_sat_per_fixture': FEE_SAT, 'rows': rows,
            'admitted_checks': sum(v['allowed'] for r in rows for v in r['modes'].values()),
            'unsigned_delta_bytes_252_to_253': {'inputs': input_delta, 'outputs': output_delta}}


def run():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        raise RuntimeError('Set BITCOIND to the RunPod bitcoind executable')
    with tempfile.TemporaryDirectory(prefix='sitoshi-psbt-weight-') as tmp:
        directory = Path(tmp)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        core = Core(directory, port)
        args = [binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-discover=0',
                '-dnsseed=0', '-printtoconsole=0', '-fallbackfee=0.0002', f'-datadir={tmp}', f'-rpcport={port}']
        process = subprocess.Popen(args)
        try:
            deadline = time.monotonic() + 60
            while True:
                if process.poll() is not None:
                    raise RuntimeError(f'bitcoind exited at startup with {process.returncode}')
                try:
                    core.call('getblockchaininfo')
                    break
                except (OSError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            return experiment(core)
        finally:
            if process.poll() is None:
                try:
                    core.call('stop')
                except (OSError, RuntimeError):
                    process.terminate()
            try:
                process.wait(timeout=30)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait()


def main():
    receipt = run()
    check(receipt['admitted_checks'] == 2 * len(SHAPES), 'incomplete trial set')
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, delete=False) as output:
        pending = Path(output.name)
        try:
            json.dump(receipt, output, indent=2, sort_keys=True)
            output.write('\n')
        except BaseException:
            pending.unlink(missing_ok=True)
            raise
    try:
        pending.replace(DATASET)
    finally:
        if pending.exists():
            pending.unlink()
    print(json.dumps({'result': receipt['result'], 'core': receipt['core'], 'shapes': len(receipt['rows']),
                      'admitted_checks': receipt['admitted_checks'], 'dataset': str(DATASET.relative_to(ROOT)),
                      'unsigned_delta_bytes_252_to_253': receipt['unsigned_delta_bytes_252_to_253']}))


if __name__ == '__main__':
    main()
