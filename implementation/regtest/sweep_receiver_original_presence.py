"""Measure first admission and replacement of identical sweep bytes on Core 28."""

import base64
import json
import os
import socket
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from http.client import HTTPConnection, HTTPException
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_receiver_original_presence.json'
VERIFY = 'python3 implementation/regtest/sweep_receiver_original_presence.py'
SAT = Decimal(100_000_000)
WALLET = 'presence'
PROBE_FEES = (398, 399, 1836, 1837, 1994, 1995, 2236)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def btc(sat):
    return format(Decimal(sat) / SAT, '.8f')


def sats(amount):
    value = Decimal(str(amount)) * SAT
    require(value == value.to_integral_value(), 'fractional satoshi in RPC amount')
    return int(value)


@contextmanager
def node(datadir, floor):
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    args = [os.environ.get('BITCOIND', 'bitcoind'), '-regtest', f'-datadir={datadir}',
            f'-rpcport={port}', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0',
            '-persistmempool=0', '-acceptnonstdtxn=0', '-incrementalrelayfee=0.00001000',
            f'-minrelaytxfee={btc(floor)}', '-fallbackfee=0.00020000']
    process = subprocess.Popen(args, stdout=subprocess.DEVNULL)

    def rpc(method, params=(), wallet=False):
        cookie = (datadir / 'regtest' / '.cookie').read_bytes().strip()
        token = base64.b64encode(cookie).decode('ascii')
        body = json.dumps({'jsonrpc': '1.0', 'id': 'presence', 'method': method, 'params': params})
        conn = HTTPConnection('127.0.0.1', port, timeout=45)
        try:
            conn.request('POST', '/wallet/' + WALLET if wallet else '/', body,
                         {'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'})
            reply = json.loads(conn.getresponse().read(), parse_float=Decimal)
        finally:
            conn.close()
        if reply['error'] is not None:
            raise RuntimeError(f"{method}: {reply['error']}")
        return reply['result']

    try:
        deadline = time.monotonic() + 60
        while True:
            require(process.poll() is None, 'bitcoind exited during startup')
            try:
                chain = rpc('getblockchaininfo')
                break
            except (OSError, HTTPException, ValueError, RuntimeError):
                if time.monotonic() >= deadline:
                    raise
                time.sleep(0.1)
        require(chain['chain'] == 'regtest', 'wrong chain')
        version = rpc('getnetworkinfo')['version']
        require(280000 <= version < 290000, f'expected Core 28, got {version}')
        yield rpc
    finally:
        if process.poll() is None:
            try:
                rpc('stop')
                process.wait(timeout=30)
            except (OSError, HTTPException, ValueError, RuntimeError, subprocess.TimeoutExpired):
                if process.poll() is None:
                    process.kill()
                process.wait()


def fixtures(rpc):
    rpc('createwallet', [WALLET])
    address = rpc('getnewaddress', ['', 'bech32m'], wallet=True)
    rpc('generatetoaddress', [106, address])
    coins = sorted(rpc('listunspent', [101], wallet=True), key=lambda c: (c['txid'], c['vout']))
    require(len(coins) == 6, 'expected six mature coinbase outputs')

    def sign(count, fee):
        selected = coins[:count]
        inputs = [{'txid': c['txid'], 'vout': c['vout'], 'sequence': 4294967293} for c in selected]
        total = sum(sats(c['amount']) for c in selected)
        raw = rpc('createrawtransaction', [inputs, [{address: btc(total - fee)}]])
        signed = rpc('signrawtransactionwithwallet', [raw], wallet=True)
        require(signed['complete'], 'wallet did not complete the sweep')
        tx = rpc('decoderawtransaction', [signed['hex']])
        require(total - sum(sats(out['value']) for out in tx['vout']) == fee, 'decoded fee changed')
        require(all(len(vin['txinwitness']) == 1 and len(bytes.fromhex(vin['txinwitness'][0])) == 64
                    for vin in tx['vin']), 'expected default-sighash Taproot key spends')
        return {'fee_sat': fee, 'raw': signed['hex'], 'txid': tx['txid'], 'wtxid': tx['hash'],
                'weight': tx['weight'], 'vsize': tx['vsize']}

    prior = sign(2, 778)
    candidates = [sign(6, fee) for fee in PROBE_FEES]
    require(prior['vsize'] == 169 and all(c['vsize'] == 399 for c in candidates), 'fixture size drift')
    return prior, candidates


def admission(rpc, tx):
    result, = rpc('testmempoolaccept', [[tx['raw']]])
    require(result['wtxid'] == tx['wtxid'], 'Core inspected different witness bytes')
    if result['allowed']:
        require(result['vsize'] == tx['vsize'], 'policy size differs from decoded size')
        require(sats(result['fees']['base']) == tx['fee_sat'], 'Core fee mismatch')
    else:
        require(bool(result.get('reject-reason')), 'missing Core rejection reason')
    return {'fee_sat': tx['fee_sat'], 'wtxid': tx['wtxid'], 'allowed': result['allowed'],
            'reason': result.get('reject-reason')}


def measure(rpc, label, floor, resident, prior, candidates, threshold):
    tip = rpc('getbestblockhash')
    pool = sorted(rpc('getrawmempool'))
    require(pool == ([prior['txid']] if resident else []), 'unexpected mempool contents')
    info = rpc('getmempoolinfo')
    observed = {key: sats(info[key]) for key in ('mempoolminfee', 'minrelaytxfee', 'incrementalrelayfee')}
    require(observed == {'mempoolminfee': floor, 'minrelaytxfee': floor, 'incrementalrelayfee': 1000},
            f'{label}: unexpected node fees {observed}')
    rows = [admission(rpc, candidate) for candidate in candidates]
    require({threshold - 1, threshold} <= {r['fee_sat'] for r in rows}, 'missing boundary pair')
    require(all(r['allowed'] == (r['fee_sat'] >= threshold) for r in rows), f'{label}: {rows}')
    require(sorted(rpc('getrawmempool')) == pool and rpc('getbestblockhash') == tip,
            'admission probes changed the measured state')
    return {'state': label, 'tip': tip, 'original_resident': resident, 'rpc_rates_sat_per_kvb': observed,
            'lowest_accepted_sat': min(r['fee_sat'] for r in rows if r['allowed']), 'probes': rows}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-presence-') as temp:
        datadir = Path(temp)
        with node(datadir, 1000) as rpc:
            core = rpc('getnetworkinfo')['subversion']
            prior, candidates = fixtures(rpc)
            states = [measure(rpc, 'default_before_original', 1000, False, prior, candidates, 399)]
            require(admission(rpc, prior)['allowed'], 'original did not qualify at default floor')
            require(rpc('sendrawtransaction', [prior['raw']]) == prior['txid'], 'original submission failed')
            states.append(measure(rpc, 'default_after_original', 1000, True, prior, candidates, 1837))
        with node(datadir, 5000) as rpc:
            higher_floor_original = admission(rpc, prior)
            require(not higher_floor_original['allowed'], 'original unexpectedly qualified at higher floor')
            states.append(measure(rpc, 'higher_floor_without_original', 5000, False, prior, candidates, 1995))
    require(len({s['tip'] for s in states}) == 1, 'receiver states used different funding chains')
    report = {'result': 'PASS', 'core': core, 'verify_cmd': VERIFY, 'original': prior,
              'candidates': candidates, 'higher_floor_original_probe': higher_floor_original, 'states': states,
              'scope': 'Local Core 28 admission of confirmed-input Taproot sweeps. The higher floor is configured. Turn 716 separately measured a rolling floor with a resident original.'}
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, delete=False, encoding='utf-8') as out:
        json.dump(report, out, indent=2, sort_keys=True)
        out.write('\n')
    os.replace(out.name, DATASET)
    print(json.dumps({'result': 'PASS', 'core': core, 'dataset': DATASET.relative_to(ROOT).as_posix(),
                      'thresholds_sat': {s['state']: s['lowest_accepted_sat'] for s in states}}))


if __name__ == '__main__':
    main()
