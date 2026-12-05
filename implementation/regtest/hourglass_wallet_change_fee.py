"""Measure ordinary wallet change and fee handling against the SIT-BIP-0401 H2 cap."""

import json
import os
import socket
import subprocess
import tempfile
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path

SAT = 100_000_000
CAP = SAT
DEPOSIT = 2 * SAT
FEE_RATE = 2
ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'hourglass_wallet_change_fee.json'


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def sats(value):
    scaled = Decimal(str(value)) * SAT
    check(scaled == scaled.to_integral_value(), 'fractional satoshi in RPC amount')
    return int(scaled)


@contextmanager
def regtest():
    with tempfile.TemporaryDirectory(prefix='sitoshi-h2-wallet-') as datadir:
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        flags = ['-regtest', f'-datadir={datadir}', f'-rpcport={port}']
        proc = subprocess.Popen(['bitcoind', *flags, '-listen=0', '-discover=0',
                                 '-server=1', '-fallbackfee=0.00002000', '-printtoconsole=0'])

        def rpc(method, *args, wallet=None, wait=False):
            cli = ['bitcoin-cli', *flags]
            if wait:
                cli.extend(['-rpcwait', '-rpcwaittimeout=60'])
            if wallet:
                cli.append(f'-rpcwallet={wallet}')
            cli.append(method)
            cli.extend(a if isinstance(a, str) else json.dumps(a) for a in args)
            result = subprocess.run(cli, capture_output=True, text=True, timeout=100)
            if result.returncode:
                raise RuntimeError(f'{method} failed: {result.stderr.strip()}')
            raw = result.stdout.strip()
            try:
                return json.loads(raw, parse_float=Decimal)
            except json.JSONDecodeError:
                return raw

        try:
            check(rpc('getblockchaininfo', wait=True)['chain'] == 'regtest', 'wrong network')
            yield rpc
        finally:
            if proc.poll() is None:
                try:
                    rpc('stop')
                    proc.wait(timeout=20)
                except (RuntimeError, subprocess.TimeoutExpired):
                    proc.terminate()
                    try:
                        proc.wait(timeout=10)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()


def fund(rpc):
    rpc('createwallet', 'miner')
    rpc('createwallet', 'payer')
    mining = rpc('getnewaddress', '', 'bech32', wallet='miner')
    rpc('generatetoaddress', 101, mining)
    deposit = rpc('getnewaddress', '', 'bech32m', wallet='payer')
    recipient = rpc('getnewaddress', '', 'bech32m', wallet='miner')
    source_script = rpc('getaddressinfo', deposit, wallet='payer')['scriptPubKey']
    pay_script = rpc('getaddressinfo', recipient, wallet='miner')['scriptPubKey']
    check(source_script != pay_script, 'recipient equals source')
    txid = rpc('sendtoaddress', deposit, 2, wallet='miner')
    rpc('generatetoaddress', 1, mining)
    parent = rpc('decoderawtransaction', rpc('gettransaction', txid, wallet='miner')['hex'])
    matches = [o for o in parent['vout'] if o['scriptPubKey']['hex'] == source_script]
    check(len(matches) == 1, 'expected one deposit output')
    outpoint = {'txid': txid, 'vout': matches[0]['n']}
    coin = rpc('gettxout', txid, outpoint['vout'])
    check(coin is not None and sats(coin['value']) == DEPOSIT, 'deposit value mismatch')
    check(coin['scriptPubKey']['type'] == 'witness_v1_taproot', 'deposit type mismatch')
    return mining, outpoint, deposit, recipient, source_script, pay_script


def measure(rpc, outpoint, deposit, recipient, source_script, pay_script, reuse, subtract):
    options = {'add_inputs': False, 'fee_rate': FEE_RATE,
               'subtractFeeFromOutputs': [0] if subtract else []}
    if reuse:
        options['changeAddress'] = deposit
    else:
        options['change_type'] = 'bech32m'
    funded = rpc('walletcreatefundedpsbt', [outpoint], [{recipient: 1}], 0, options, wallet='payer')
    signed = rpc('walletprocesspsbt', funded['psbt'], wallet='payer')
    final = rpc('finalizepsbt', signed['psbt'])
    check(final['complete'], 'wallet failed to finalize the PSBT')
    raw = final['hex']
    tx = rpc('decoderawtransaction', raw)
    check(len(tx['vin']) == 1 and len(tx['vout']) == 2, 'wallet changed transaction shape')
    vin = tx['vin'][0]
    check(all(vin[k] == v for k, v in outpoint.items()), 'signed a different outpoint')
    witness = vin['txinwitness']
    check(len(witness) == 1 and len(bytes.fromhex(witness[0])) in (64, 65), 'expected key-path signature')
    pay = [o for o in tx['vout'] if o['scriptPubKey']['hex'] == pay_script]
    check(len(pay) == 1 and funded['changepos'] in (0, 1), 'missing recipient or change')
    change = tx['vout'][funded['changepos']]
    change_spk = change['scriptPubKey']
    check(change['n'] != pay[0]['n'] and change_spk['type'] == 'witness_v1_taproot', 'wrong change output')
    check(rpc('getaddressinfo', change_spk['address'], wallet='payer')['ismine'], 'change ownership mismatch')
    check((change_spk['hex'] == source_script) == reuse, 'wallet used unexpected change script')
    fee = DEPOSIT - sum(sats(o['value']) for o in tx['vout'])
    check(fee > 0 and fee == sats(funded['fee']), 'fee disagrees with wallet')
    received = sats(pay[0]['value'])
    check(received == (CAP - fee if subtract else CAP), 'payment amount disagrees with fee selection')
    returned = sum(sats(o['value']) for o in tx['vout'] if o['scriptPubKey']['hex'] == source_script)
    decrease = max(0, DEPOSIT - returned)
    allowed = decrease <= CAP
    check(decrease == (received + fee if reuse else DEPOSIT), 'net decrease disagrees with independent accounting')
    check(allowed == (reuse and subtract), 'unexpected H2 boundary result')
    policy = rpc('testmempoolaccept', [raw])[0]
    check(policy.get('allowed') is True, f'Core mempool check failed: {policy}')
    check(sats(policy['fees']['base']) == fee and policy['vsize'] == tx['vsize'], 'Core fee or size mismatch')
    return {'change_destination': 'source_script' if reuse else 'fresh_wallet_script',
            'fee_payer': 'recipient' if subtract else 'sender', 'txid': tx['txid'],
            'recipient_sat': received, 'fee_sat': fee, 'wallet_change_sat': sats(change['value']),
            'credited_change_sat': returned, 'net_decrease_sat': decrease,
            'cap_headroom_sat': CAP - decrease, 'weight_WU': tx['weight'], 'vsize_vB': tx['vsize'],
            'core_mempool_allowed': True, 'model_H2_allowed': allowed}, raw


def run():
    with regtest() as rpc:
        version = rpc('getnetworkinfo')['subversion']
        mining, outpoint, deposit, recipient, source_script, pay_script = fund(rpc)
        rows = []
        qualifying = []
        for reuse in (False, True):
            for subtract in (False, True):
                row, raw = measure(rpc, outpoint, deposit, recipient, source_script, pay_script, reuse, subtract)
                rows.append(row)
                if row['model_H2_allowed']:
                    qualifying.append((row, raw))
        check(len({r['txid'] for r in rows}) == 4, 'expected four distinct signed alternatives')
        check(len(qualifying) == 1, 'expected one qualifying payment')
        row, raw = qualifying[0]
        check(rpc('sendrawtransaction', raw) == row['txid'], 'broadcast txid mismatch')
        blockhash = rpc('generatetoaddress', 1, mining)[0]
        block = rpc('getblock', blockhash, 2)
        mined = [tx for tx in block['tx'] if tx['txid'] == row['txid']]
        check(len(block['tx']) == 2 and len(mined) == 1, 'expected qualifying spend and coinbase')
        check(mined[0]['hex'] == raw and mined[0]['weight'] == row['weight_WU'], 'mined transaction differs')
        return {'schema_version': 1, 'proposal': 'sit-bip-0401-exposed-key-rate-limit',
                'network': 'regtest', 'node': version, 'input_outpoint': outpoint,
                'input_sat': DEPOSIT, 'cap_sat': CAP, 'requested_payment_sat': CAP,
                'requested_fee_rate_sat_vB': FEE_RATE, 'rows': rows,
                'confirmed_txid': row['txid'], 'confirmed_blockhash': blockhash,
                'scope': 'Core signed and evaluated four alternatives against one unspent deposit. H2 was evaluated in Python for one exposed key-path input. Core mined the qualifying transaction under its existing rules.'}


def main():
    receipt = run()
    encoded = json.dumps(receipt, indent=2, sort_keys=True) + '\n'
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as tmp:
        staged = Path(tmp.name)
        try:
            tmp.write(encoded)
            tmp.flush()
            os.fsync(tmp.fileno())
        except BaseException:
            staged.unlink(missing_ok=True)
            raise
    try:
        check(json.loads(staged.read_text(encoding='utf-8')) == receipt, 'dataset round-trip failed')
        os.replace(staged, DATASET)
    finally:
        staged.unlink(missing_ok=True)
    print(encoded, end='')
    print('PASS', DATASET.relative_to(ROOT))


if __name__ == '__main__':
    main()
