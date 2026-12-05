"""Measure relay boundaries for an honest, fee-sponsored raw P2PK exit on regtest."""
import argparse
import base64
import hashlib
import json
import os
import platform
import secrets
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import Request, urlopen


PRINCIPAL = 20_000
SPONSOR_FEE = 2_000
SAT = 100_000_000
SOURCE = 'implementation/regtest/legacy_p2pk_capped_exit_dust.py'
DATASET = 'benchmarks/legacy_p2pk_capped_exit_dust.json'
VERIFY = f'python3 {SOURCE} --output {DATASET}'
# Public regtest fixture: scalar one, serialized as a historical uncompressed key.
PUBKEY = bytes.fromhex(
    '04'
    '79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798'
    '483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8'
)
PROTECTED = bytes([len(PUBKEY)]) + PUBKEY + b'\xac'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sats(value):
    number = Decimal(str(value)) * SAT
    check(number == number.to_integral_value(), 'fractional satoshi from RPC')
    return int(number)


def fixture_wif():
    payload = b'\xef' + (1).to_bytes(32, 'big')
    checksum = hashlib.sha256(hashlib.sha256(payload).digest()).digest()[:4]
    number = int.from_bytes(payload + checksum, 'big')
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    result = ''
    while number:
        number, digit = divmod(number, 58)
        result = alphabet[digit] + result
    return result


def raw_transaction(inputs, outputs):
    # All fixture counts and scripts use the single-byte CompactSize encoding.
    check(0 < len(inputs) < 253 and 0 < len(outputs) < 253, 'fixture count')
    raw = bytearray(struct.pack('<iB', 2, len(inputs)))
    for txid, index in inputs:
        raw.extend(bytes.fromhex(txid)[::-1] + struct.pack('<IBI', index, 0, 0xffffffff))
    raw.append(len(outputs))
    for amount, script in outputs:
        check(amount > 0 and len(script) < 253, 'fixture output')
        raw.extend(struct.pack('<QB', amount, len(script)) + script)
    raw.extend(bytes(4))
    return raw.hex()


class Node:
    def __init__(self, directory):
        self.directory = directory
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            self.port = sock.getsockname()[1]
        self.password = secrets.token_hex(24)
        binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
        check(binary, 'bitcoind must be on PATH or supplied via BITCOIND')
        args = [binary, f'-datadir={directory}', '-regtest', '-server=1', '-listen=0',
                '-connect=0', '-discover=0', '-dnsseed=0', '-printtoconsole=0',
                '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={self.port}',
                '-rpcuser=bench', f'-rpcpassword={self.password}', '-acceptnonstdtxn=0',
                '-dustrelayfee=0.00003000', '-minrelaytxfee=0.00001000']
        self.process = subprocess.Popen(args, stdout=subprocess.DEVNULL)

    def rpc(self, method, *params, wallet=False):
        path = '/wallet/bench' if wallet else '/'
        auth = base64.b64encode(f'bench:{self.password}'.encode()).decode()
        body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode()
        req = Request(f'http://127.0.0.1:{self.port}{path}', data=body,
                      headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=60) as response:
                result = json.load(response, parse_float=Decimal)
        except HTTPError as error:
            raise RuntimeError(f'{method}: {error.read().decode()}') from error
        check(result.get('error') is None, f'{method}: {result.get("error")}')
        return result['result']

    def ready(self):
        deadline = time.monotonic() + 45
        while time.monotonic() < deadline:
            check(self.process.poll() is None, 'bitcoind exited during startup')
            try:
                info = self.rpc('getblockchaininfo')
            except (OSError, RuntimeError):
                time.sleep(0.2)
                continue
            check(info['chain'] == 'regtest', 'regtest required')
            return
        raise TimeoutError('regtest RPC did not become ready')

    def close(self):
        if self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=30)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def benchmark(node):
    rpc = node.rpc
    rpc('createwallet', 'bench')
    miner = rpc('getnewaddress', '', 'bech32', wallet=True)
    receiver = rpc('getnewaddress', '', 'bech32m', wallet=True)
    fee_script = bytes.fromhex(rpc('getaddressinfo', miner, wallet=True)['scriptPubKey'])
    payout_script = bytes.fromhex(rpc('getaddressinfo', receiver, wallet=True)['scriptPubKey'])
    rpc('generatetoaddress', 101, miner)
    coin = rpc('listunspent', 101, 9999999, wallet=True)[0]
    funding_outputs = [(PRINCIPAL, PROTECTED), (SPONSOR_FEE, fee_script),
                       (SPONSOR_FEE, fee_script), (sats(coin['amount']) - PRINCIPAL - 3 * SPONSOR_FEE, fee_script)]
    unsigned = raw_transaction([(coin['txid'], coin['vout'])], funding_outputs)
    funded = rpc('signrawtransactionwithwallet', unsigned, wallet=True)
    check(funded['complete'], 'funding signature missing')
    fund = rpc('sendrawtransaction', funded['hex'])
    rpc('generatetoaddress', 1, miner)
    original = rpc('gettxout', fund, 0)
    check(sats(original['value']) == PRINCIPAL and original['scriptPubKey']['type'] == 'pubkey', 'funded P2PK required')
    key = fixture_wif()

    def candidate(parent, balance, sponsor_index, payout):
        change = balance - payout
        check(0 < payout <= balance, 'principal conservation')
        outputs = [(payout, payout_script)]
        if change:
            outputs.append((change, PROTECTED))
        unsigned = raw_transaction([parent, (fund, sponsor_index)], outputs)
        partial = rpc('signrawtransactionwithkey', unsigned, [key])
        signed = rpc('signrawtransactionwithwallet', partial['hex'], wallet=True)
        check(signed['complete'], 'P2PK and sponsor signatures required')
        admission = rpc('testmempoolaccept', [signed['hex']])[0]
        decoded = rpc('decoderawtransaction', signed['hex'])
        observed = [(sats(v['value']), bytes.fromhex(v['scriptPubKey']['hex'])) for v in decoded['vout']]
        check(observed == outputs, 'signed payment or protected change differs')
        check(sum(v for v, _ in observed) == balance, 'sponsor must pay the entire fee')
        row = {'payout_sat': payout, 'protected_change_sat': change, 'weight_wu': decoded['weight'],
               'vsize': decoded['vsize'], 'txid': decoded['txid'], 'allowed': admission['allowed']}
        if admission['allowed']:
            fee = sats(admission['fees']['base'])
            check(fee == SPONSOR_FEE, 'unexpected admitted fee')
            row['fee_sat'] = fee
        else:
            row['reject_reason'] = admission['reject-reason']
            check(row['reject_reason'] == 'dust', f'unexpected rejection: {row}')
        return signed['hex'], row

    start = (fund, 0)
    def threshold(side):
        cache = {}
        def probe(amount):
            if amount not in cache:
                payout = amount if side == 'payout' else PRINCIPAL - amount
                cache[amount] = candidate(start, PRINCIPAL, 1, payout)[1]
            return cache[amount]
        lo, hi = 1, PRINCIPAL // 2
        check(not probe(lo)['allowed'] and probe(hi)['allowed'], f'{side} boundary unbracketed')
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if probe(mid)['allowed']:
                hi = mid
            else:
                lo = mid
        check(not probe(lo)['allowed'] and probe(hi)['allowed'], 'boundary controls')
        return {'minimum_sat': hi, 'distinct_probes': len(cache), 'below': probe(lo), 'at': probe(hi)}

    payout_boundary = threshold('payout')
    change_boundary = threshold('protected_change')
    change_min = change_boundary['minimum_sat']
    payout_min = payout_boundary['minimum_sat']
    cap = PRINCIPAL - change_min + 1
    check(payout_min <= change_min <= cap < PRINCIPAL, 'fixture needs a feasible two-block exit')
    _, greedy = candidate(start, PRINCIPAL, 1, cap)
    _, direct = candidate(start, PRINCIPAL, 1, PRINCIPAL)
    check(not greedy['allowed'] and direct['allowed'], 'greedy and full-exit controls')

    def mine_step(parent, balance, sponsor_index, payout):
        check(payout <= cap, 'modeled cap exceeded')
        raw, row = candidate(parent, balance, sponsor_index, payout)
        check(row['allowed'], 'planned withdrawal failed relay')
        txid = rpc('sendrawtransaction', raw)
        block = rpc('generatetoaddress', 1, miner)[0]
        mined = rpc('getblock', block, 2)
        check(any(tx['txid'] == txid and tx['hex'] == raw for tx in mined['tx']), 'signed bytes missing from mined block')
        check(rpc('gettxout', *parent) is None, 'parent still unspent')
        row.update({'block': block, 'height': mined['height']})
        return row

    first = mine_step(start, PRINCIPAL, 1, PRINCIPAL - change_min)
    residue = rpc('gettxout', first['txid'], 1)
    check(sats(residue['value']) == change_min and residue['scriptPubKey']['hex'] == PROTECTED.hex(), 'protected lineage changed')
    last = mine_step((first['txid'], 1), change_min, 2, change_min)
    check(last['height'] == first['height'] + 1, 'nonconsecutive blocks')
    received = 0
    for step in (first, last):
        utxo = rpc('gettxout', step['txid'], 0)
        check(utxo['scriptPubKey']['hex'] == payout_script.hex(), 'wrong confirmed recipient')
        received += sats(utxo['value'])
    check(received == PRINCIPAL and last['protected_change_sat'] == 0, 'incomplete exit')
    return {'schema': 'sitoshi/legacy-p2pk-capped-exit-dust/1', 'result': 'PASS',
            'core': rpc('getnetworkinfo')['subversion'], 'chain': 'regtest', 'machine': platform.machine(),
            'configured_dustrelayfee_sat_per_kvb': 3000, 'configured_minrelaytxfee_sat_per_kvb': 1000,
            'principal_sat': PRINCIPAL, 'cap_sat_per_block': cap, 'sponsor_fee_sat_per_step': SPONSOR_FEE,
            'payout_relay_boundary': payout_boundary, 'protected_change_relay_boundary': change_boundary,
            'maximum_permitted_payout': greedy, 'uncapped_full_exit_control': direct,
            'mined_steps': [first, last], 'confirmed_payout_total_sat': received,
            'confirmed_sponsor_fees_sat': first['fee_sat'] + last['fee_sat'],
            'scope': 'One honest owner, one original bare P2PK lineage, one P2TR recipient and two confirmed sponsor fee coins. The fixed cap counts principal paid to the recipient. It is selected from the measured change threshold to exercise the one-satoshi boundary. Core enforces its configured relay policy. The harness enforces the illustrative withdrawal cap. R22 confirmation advice and historical ownership are outside this test.',
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'verify_cmd': VERIFY}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='sitoshi-p2pk-exit-') as directory:
        node = Node(directory)
        try:
            node.ready()
            result = benchmark(node)
        finally:
            node.close()
    payload = json.dumps(result, indent=2, sort_keys=True) + '\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=args.output.parent, delete=False) as stream:
            temporary = Path(stream.name)
            try:
                stream.write(payload)
            except BaseException:
                stream.close()
                temporary.unlink(missing_ok=True)
                raise
        try:
            os.replace(temporary, args.output)
        finally:
            temporary.unlink(missing_ok=True)
    print(payload, end='')


if __name__ == '__main__':
    main()
