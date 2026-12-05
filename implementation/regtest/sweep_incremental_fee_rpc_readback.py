"""Measure Core 28 replacement admission with a fixed relay floor and identical signed bytes."""
import json
import os
import shutil
import socket
import subprocess
import tempfile
from contextlib import contextmanager
from decimal import Decimal
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_incremental_fee_rpc_readback.json'
VERIFY = 'python3 implementation/regtest/sweep_incremental_fee_rpc_readback.py'
RATES = (100, 1000, 1001, 1500, 3000)
RELAY_FLOOR = 3000
PRIOR_FEE = 2000
SAT = Decimal(100000000)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def btc(sats):
    return format(Decimal(sats) / SAT, '.8f')


def sats(value):
    scaled = Decimal(str(value)) * SAT
    require(scaled == scaled.to_integral_value(), f'Fractional satoshi in {value}')
    return int(scaled)


def binary(name, variable):
    override = os.environ.get(variable)
    choices = [override] if override else [shutil.which(name), ROOT / 'bin' / name, Path('/opt/bitcoin/bin') / name, Path('/workspace/sitoshi/bin') / name]
    for choice in choices:
        if choice and Path(choice).is_file():
            return str(Path(choice).resolve())
    raise RuntimeError(f'Set {variable} to the Core 28 {name} executable')


@contextmanager
def node(datadir, daemon, cli, incremental, wallet=False):
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    common = ['-regtest', f'-datadir={datadir}', f'-rpcport={port}']
    flags = ['-listen=0', '-connect=0', '-dnsseed=0', '-persistmempool=0',
             f'-minrelaytxfee={btc(RELAY_FLOOR)}', f'-incrementalrelayfee={btc(incremental)}',
             '-walletbroadcast=0' if wallet else '-disablewallet=1']
    log_path = datadir / 'benchmark-node.log'
    with log_path.open('ab') as log:
        proc = subprocess.Popen([daemon, *common, *flags], stdout=log, stderr=log)
        def rpc(method, *args, use_wallet=False, wait=False):
            options = ['-rpcwallet=bench'] if use_wallet else []
            if wait:
                options.extend(['-rpcwait', '-rpcwaittimeout=20'])
            result = subprocess.run([cli, *common, *options, method, *args], capture_output=True, text=True, timeout=40)
            require(result.returncode == 0, f'{method}: {result.stderr.strip()}')
            return result.stdout.strip()
        try:
            rpc('getblockchaininfo', wait=True)
            yield rpc
        except Exception as exc:
            if proc.poll() is not None:
                raise RuntimeError(log_path.read_text(errors='replace')[-2000:]) from exc
            raise
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def read(rpc, method, *args, **kwargs):
    return json.loads(rpc(method, *args, **kwargs), parse_float=Decimal)


def build_fixture(rpc):
    rpc('createwallet', 'bench')
    address = rpc('getnewaddress', '', 'bech32m', use_wallet=True)
    rpc('generatetoaddress', '101', address)
    coin = next(u for u in read(rpc, 'listunspent', '101', use_wallet=True) if u['spendable'])
    destination = rpc('getnewaddress', '', 'bech32m', use_wallet=True)
    inputs = json.dumps([{'txid': coin['txid'], 'vout': coin['vout'], 'sequence': 4294967293}])
    def sign(delta):
        outputs = json.dumps([{destination: btc(sats(coin['amount']) - PRIOR_FEE - delta)}])
        unsigned = rpc('createrawtransaction', inputs, outputs)
        signed = read(rpc, 'signrawtransactionwithwallet', unsigned, use_wallet=True)
        require(signed['complete'], 'Wallet did not complete the key-path spend')
        raw = signed['hex']
        decoded = read(rpc, 'decoderawtransaction', raw)
        return {'raw': raw, 'txid': decoded['txid'], 'wtxid': decoded['hash'], 'vsize': decoded['vsize']}
    prior = sign(0)
    vsize = prior['vsize']
    deltas = {vsize}
    for rate in RATES:
        whole = rate * vsize // 1000
        deltas.update(max(1, whole + step) for step in (-1, 0, 1, 2))
    replacements = {delta: sign(delta) for delta in sorted(deltas)}
    require(all(tx['vsize'] == vsize for tx in replacements.values()), 'Replacement changed signed size')
    require(len({tx['txid'] for tx in replacements.values()}) == len(deltas), 'Duplicate candidate')
    return prior, replacements


def measure(rpc, configured, prior, replacements):
    network = read(rpc, 'getnetworkinfo')
    pool = read(rpc, 'getmempoolinfo')
    require(network['version'] // 10000 == 28, f'Expected Core 28, got {network["subversion"]}')
    require(pool['size'] == 0, 'A trial must start with an empty mempool')
    increment = sats(pool['incrementalrelayfee'])
    require(increment == sats(network['incrementalfee']) == configured, 'Incremental fee RPC mismatch')
    floor = sats(pool['minrelaytxfee'])
    current_min = sats(pool['mempoolminfee'])
    require(floor == sats(network['relayfee']) == current_min == RELAY_FLOOR, 'Relay floor changed')
    require(rpc('sendrawtransaction', prior['raw']) == prior['txid'], 'Original transaction submission failed')
    entry = read(rpc, 'getmempoolentry', prior['txid'])
    size = entry['vsize']
    require(sats(entry['fees']['base']) == PRIOR_FEE and size == prior['vsize'], 'Original fee or policy size mismatch')
    observations = []
    for delta, tx in replacements.items():
        answer, = read(rpc, 'testmempoolaccept', json.dumps([tx['raw']]))
        require(answer['txid'] == tx['txid'] and answer['wtxid'] == tx['wtxid'], 'Core tested a different candidate')
        if answer['allowed']:
            require(answer['vsize'] == size and sats(answer['fees']['base']) == PRIOR_FEE + delta, 'Accepted candidate size or fee mismatch')
        else:
            require('insufficient fee' in answer.get('reject-reason', ''), f'Unexpected refusal: {answer}')
        observations.append({'delta_sat': delta, 'allowed': answer['allowed'], 'reason': answer.get('reject-reason')})
    decisions = {r['delta_sat']: r['allowed'] for r in observations}
    threshold = min(d for d, allowed in decisions.items() if allowed)
    require(decisions.get(threshold - 1) is False, 'Missing one-satoshi refusal immediately below first acceptance')
    require(all(ok == (d >= threshold) for d, ok in decisions.items()), 'Nonmonotonic admission observations')
    require(read(rpc, 'getrawmempool') == [prior['txid']], 'Admission probes altered the conflict')
    return {'core': network['subversion'], 'core_version': network['version'], 'configured_increment_sat_per_kvb': configured,
            'rpc_increment_sat_per_kvb': increment, 'rpc_minrelay_sat_per_kvb': floor, 'rpc_mempoolmin_sat_per_kvb': current_min,
            'minimum_delta_sat': threshold, 'minimum_fee_sat': PRIOR_FEE + threshold,
            'increment_floor_sat': increment * size // 1000, 'increment_ceiling_sat': (increment * size + 999) // 1000,
            'default_increment_quote_sat': PRIOR_FEE + size, 'default_increment_quote_admitted': decisions[size],
            'within_1000_increment_bound': increment <= 1000, 'observations': observations}


def main():
    daemon = binary('bitcoind', 'BITCOIND')
    sibling = Path(daemon).with_name('bitcoin-cli')
    cli = str(sibling) if sibling.is_file() and not os.environ.get('BITCOIN_CLI') else binary('bitcoin-cli', 'BITCOIN_CLI')
    with tempfile.TemporaryDirectory(prefix='sitoshi-increment-readback-') as temp:
        datadir = Path(temp)
        with node(datadir, daemon, cli, 1000, wallet=True) as rpc:
            prior, replacements = build_fixture(rpc)
        rows = []
        for rate in RATES:
            with node(datadir, daemon, cli, rate) as rpc:
                rows.append(measure(rpc, rate, prior, replacements))
    indexed = {r['configured_increment_sat_per_kvb']: r for r in rows}
    require(indexed[1000]['minimum_delta_sat'] == prior['vsize'], 'Default-rate control failed')
    require(indexed[3000]['minimum_delta_sat'] == 3 * prior['vsize'], 'High-rate control failed')
    require(all(r['default_increment_quote_admitted'] for r in rows if r['within_1000_increment_bound']), 'In-range quote refused')
    require(not indexed[3000]['default_increment_quote_admitted'], 'High-rate control accepted default quote')
    report = {'result': 'PASS', 'verify_cmd': VERIFY, 'source_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
              'scope': 'Core 28 local RPC; one direct conflict, fixed signed size, empty starting mempool. Remote peer settings are unobserved.',
              'prior_fee_sat': PRIOR_FEE, 'prior': prior, 'replacement_by_delta_sat': replacements, 'rows': rows}
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as out:
        staging = Path(out.name)
        try:
            json.dump(report, out, indent=2, allow_nan=False)
            out.write('\n')
        except BaseException:
            out.close()
            staging.unlink(missing_ok=True)
            raise
    try:
        recovered = json.loads(staging.read_text())
        require(recovered['rows'] == rows and len(recovered['replacement_by_delta_sat']) == len(replacements), 'Dataset readback failed')
        staging.replace(DATASET)
    finally:
        staging.unlink(missing_ok=True)
    print(json.dumps({'result': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'signed_vsize': prior['vsize'],
                      'boundaries': [{k: r[k] for k in ('rpc_increment_sat_per_kvb', 'minimum_fee_sat', 'default_increment_quote_admitted')} for r in rows]}))


if __name__ == '__main__':
    main()
