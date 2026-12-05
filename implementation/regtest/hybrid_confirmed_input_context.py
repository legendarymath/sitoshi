"""Measure recovery of a confirmed joint payment's signer-owned input records."""

import base64
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import ProxyHandler, Request, build_opener


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/hybrid_confirmed_input_context.json'
VERIFY = 'python3 implementation/regtest/hybrid_confirmed_input_context.py'
SAT = 100_000_000


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def btc(sat):
    return format(Decimal(sat) / SAT, '.8f')


def sats(value):
    amount = Decimal(value) * SAT
    check(amount == amount.to_integral_value(), 'fractional satoshi in Core response')
    return int(amount)


class RPCError(Exception):
    def __init__(self, method, error):
        super().__init__(f'{method}: {error}')
        self.code = error['code']


class Core:
    def __init__(self, datadir, port):
        self.cookie = datadir / 'regtest' / '.cookie'
        self.url = f'http://127.0.0.1:{port}'
        self.http = build_opener(ProxyHandler({}))

    def measured(self, method, *args, wallet=None):
        body = json.dumps({'id': 1, 'method': method, 'params': args}).encode()
        token = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        headers = {'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'}
        url = self.url + ('/wallet/' + wallet if wallet else '/')
        req = Request(url, data=body, headers=headers)
        try:
            with self.http.open(req, timeout=45) as response:
                raw = response.read()
        except HTTPError as exc:
            raw = exc.read()
            if not raw.lstrip().startswith(b'{'):
                raise
        result = json.loads(raw, parse_float=Decimal)
        if result.get('error'):
            raise RPCError(method, result['error'])
        return result['result'], len(raw)

    def call(self, method, *args, wallet=None):
        return self.measured(method, *args, wallet=wallet)[0]


def make_payment(core):
    rpc = core.call
    for wallet in ('miner', 'alice', 'bob'):
        rpc('createwallet', wallet)
    mine_to = rpc('getnewaddress', '', 'bech32', wallet='miner')
    rpc('generatetoaddress', 105, mine_to)
    deposits = []
    for owner, amount in [('alice', 2000001), ('bob', 2000019), ('alice', 2000107)]:
        addr = rpc('getnewaddress', '', 'bech32m', wallet=owner)
        script = rpc('getaddressinfo', addr, wallet=owner)['scriptPubKey']
        deposits.append((owner, addr, script, amount))
    alice_scripts = {script for owner, _, script, _ in deposits if owner == 'alice'}
    funding = rpc('sendmany', '', {addr: btc(amount) for _, addr, _, amount in deposits}, wallet='miner')
    funding_block = rpc('generatetoaddress', 1, mine_to)[0]
    raw = rpc('gettransaction', funding, wallet='miner')['hex']
    parent = rpc('decoderawtransaction', raw)
    inputs, expected = [], []
    for index, (_, _, script, amount) in enumerate(deposits):
        matches = [v for v in parent['vout'] if v['scriptPubKey']['hex'] == script]
        check(len(matches) == 1 and sats(matches[0]['value']) == amount, 'funding record mismatch')
        outpoint = {'txid': funding, 'vout': matches[0]['n']}
        inputs.append(outpoint)
        expected.append(dict(outpoint, index=index, amount_sat=amount, script=script))

    destination = rpc('getnewaddress', '', 'bech32m', wallet='bob')
    output_amount = sum(row['amount_sat'] for row in expected) - 3000
    psbt = rpc('createpsbt', inputs, [{destination: btc(output_amount)}])
    for wallet in ('alice', 'bob'):
        psbt = rpc('walletprocesspsbt', psbt, False, wallet=wallet)['psbt']
    for wallet in ('alice', 'bob'):
        psbt = rpc('walletprocesspsbt', psbt, True, wallet=wallet)['psbt']
    final = rpc('finalizepsbt', psbt)
    check(final['complete'], 'joint PSBT did not finalize')
    signed = rpc('decoderawtransaction', final['hex'])
    check(len(signed['vin']) == len(inputs), 'unexpected input count')
    for record, vin in zip(expected, signed['vin']):
        check((vin['txid'], vin['vout']) == (record['txid'], record['vout']), 'input order changed')
        witness = vin['txinwitness']
        check(len(witness) == 1 and len(bytes.fromhex(witness[0])) in (64, 65), 'expected key-path spend')
        record['witness'] = witness

    # Include unrelated transaction data in the block-wide response. Report its actual size.
    padding = {rpc('getnewaddress', '', 'bech32', wallet='miner'): btc(100000) for _ in range(24)}
    decoy = rpc('sendmany', '', padding, wallet='miner')
    txid = rpc('sendrawtransaction', final['hex'])
    check(txid == signed['txid'], 'signed payment txid changed')
    block = rpc('generatetoaddress', 1, mine_to)[0]
    for wallet in ('miner', 'alice', 'bob'):
        rpc('unloadwallet', wallet)
    check(rpc('listwallets') == [], 'wallet still loaded during recovery')
    return txid, signed['hash'], block, funding_block, decoy, expected, alice_scripts


def recover(tx, scripts):
    records = []
    for index, vin in enumerate(tx['vin']):
        previous = vin['prevout']
        script = previous['scriptPubKey']['hex']
        if script in scripts:
            records.append({'index': index, 'txid': vin['txid'], 'vout': vin['vout'],
                            'amount_sat': sats(previous['value']), 'script': script,
                            'witness': vin['txinwitness']})
    return records


def run(core):
    rpc = core.call
    node = rpc('getnetworkinfo')['subversion']
    chain = rpc('getblockchaininfo')
    check(chain['chain'] == 'regtest' and not chain['pruned'], 'requires unpruned regtest')
    check('txindex' not in rpc('getindexinfo'), 'unexpected transaction index')
    txid, wtxid, block, funding_block, decoy, reference, alice = make_payment(core)
    wanted = [r for r in reference if r['script'] in alice]
    check([r['index'] for r in wanted] == [0, 2], 'fixture did not interleave owners')

    one, one_bytes = core.measured('getrawtransaction', txid, 2, block)
    whole, whole_bytes = core.measured('getblock', block, 3)
    check(whole['hash'] == block and one['blockhash'] == block, 'confirming block mismatch')
    by_id = {tx['txid']: tx for tx in whole['tx']}
    check(len(whole['tx']) == 3 and decoy in by_id and 'coinbase' in whole['tx'][0]['vin'][0],
          'block must contain the coinbase, joint payment and unrelated payment')
    for tx in (one, by_id[txid]):
        check(tx['txid'] == txid and tx['hash'] == wtxid, 'wrong confirmed witness')
        check(recover(tx, alice) == wanted, 'owned input differs from pre-broadcast records')
        all_scripts = {r['script'] for r in reference}
        check(recover(tx, all_scripts) == reference, 'joint input context mismatch')

    ordinary, ordinary_bytes = core.measured('getrawtransaction', txid, 1, block)
    check(len(ordinary['vin']) == 3 and all('prevout' not in v for v in ordinary['vin']),
          'unexpected previous outputs in verbosity 1')
    controls = {}
    for label, args in [('without_block_hash', (txid, 2)), ('with_funding_block_hash', (txid, 2, funding_block))]:
        try:
            rpc('getrawtransaction', *args)
        except RPCError as exc:
            check(exc.code == -5, f'unexpected RPC error for {label}: {exc}')
            controls[label] = exc.code
        else:
            raise AssertionError(f'unexpected payment lookup success for {label}')
    return {'schema': 'sitoshi/confirmed-input-context/1', 'result': 'PASS', 'core': node,
            'verify_cmd': VERIFY, 'scope': 'Trusted unpruned node with retained undo data. Recovery starts with the payment txid, confirming block hash and independently saved owner scripts. This measures retrieval of approval inputs. It does not verify a PQ signature or supply a standalone inclusion proof.',
            'byte_scope': 'One successful JSON-RPC response body per method, including its envelope. Requests, HTTP headers, fixture setup and controls are excluded from the difference.',
            'txindex': False, 'wallets_loaded_at_lookup': 0, 'confirming_block': block,
            'payment_txid': txid, 'payment_wtxid': wtxid, 'block_transactions': len(whole['tx']),
            'unrelated_payment_bytes': by_id[decoy]['size'], 'all_inputs_matched': len(reference),
            'owned_input_indices': [r['index'] for r in wanted], 'confirmed_owned_inputs': wanted,
            'response_bytes': {'getrawtransaction_2': one_bytes, 'getblock_3': whole_bytes,
                               'getrawtransaction_1_control': ordinary_bytes},
            'block_minus_targeted_response_bytes': whole_bytes - one_bytes, 'lookup_error_codes': controls}


def main():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        candidates = sorted(Path('/workspace').glob('bitcoin*/bin/bitcoind'))
        if not candidates:
            raise RuntimeError('Set BITCOIND to the RunPod bitcoind binary')
        binary = str(candidates[0])
    with tempfile.TemporaryDirectory(prefix='sitoshi-input-context-') as tmp:
        datadir = Path(tmp)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        core = Core(datadir, port)
        cmd = [binary, '-regtest', f'-datadir={tmp}', f'-rpcport={port}', '-listen=0',
               '-listenonion=0', '-connect=0', '-dnsseed=0', '-prune=0', '-txindex=0',
               '-fallbackfee=0.0002', '-printtoconsole=0', '-server=1']
        proc = subprocess.Popen(cmd)
        ready = False
        try:
            deadline = time.monotonic() + 45
            while time.monotonic() < deadline:
                if proc.poll() is not None:
                    raise RuntimeError(f'bitcoind exited during startup: {proc.returncode}')
                try:
                    core.call('getblockcount')
                    ready = True
                    break
                except (OSError, URLError, RPCError):
                    time.sleep(0.1)
            check(ready, 'bitcoind startup timed out')
            result = run(core)
        finally:
            if proc.poll() is None:
                try:
                    if ready:
                        core.call('stop')
                    else:
                        proc.terminate()
                    proc.wait(timeout=20)
                finally:
                    if proc.poll() is None:
                        proc.kill()
                        proc.wait()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, mode='w', encoding='utf-8', delete=False) as out:
        tmp_path = Path(out.name)
        try:
            json.dump(result, out, sort_keys=True, indent=2)
            out.write('\n')
        except BaseException:
            out.close()
            tmp_path.unlink(missing_ok=True)
            raise
    try:
        os.replace(tmp_path, DATASET)
    finally:
        tmp_path.unlink(missing_ok=True)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
