#!/usr/bin/env python3
"""Measure entry into the proposed R23 terminal band under two Core relay policies."""
import argparse
import base64
import hashlib
import json
import os
import socket
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import ProxyHandler, Request, build_opener


PRINCIPAL = 2241
FLOOR = 2240
CAP = 165
FEE = 5000
SAT = Decimal(100000000)
VERIFY = 'python3 implementation/regtest/legacy_p2pk_r23_floor_entry.py --output benchmarks/legacy_p2pk_r23_floor_entry.json'
GENERATOR = bytes.fromhex(
    '04'
    '79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798'
    '483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8'
)
P2PK = b'\x41' + GENERATOR + b'\xac'


def require(condition, detail):
    if not condition:
        raise RuntimeError(str(detail))


def sats(value):
    amount = Decimal(str(value)) * SAT
    require(amount == amount.to_integral_value(), value)
    return int(amount)


def fixture_wif():
    payload = b'\xef' + (1).to_bytes(32, 'big')
    checksum = hashlib.sha256(hashlib.sha256(payload).digest()).digest()[:4]
    number = int.from_bytes(payload + checksum, 'big')
    digits = ''
    while number:
        number, digit = divmod(number, 58)
        digits = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'[digit] + digits
    return digits


def unsigned(inputs, outputs):
    # All fixture vector lengths and script lengths fit one-byte CompactSize.
    require(0 < len(inputs) < 253 and 0 < len(outputs) < 253, 'fixture vector length')
    data = bytearray(struct.pack('<iB', 2, len(inputs)))
    for txid, index in inputs:
        data.extend(bytes.fromhex(txid)[::-1] + struct.pack('<I', index) + b'\x00\xff\xff\xff\xff')
    data.append(len(outputs))
    for value, script in outputs:
        require(value >= 0 and len(script) < 253, 'fixture output')
        data.extend(struct.pack('<qB', value, len(script)) + script)
    return (data + bytes(4)).hex()


class RPC:
    def __init__(self, port, cookie):
        self.url = f'http://127.0.0.1:{port}'
        self.cookie = cookie
        self.client = build_opener(ProxyHandler({}))

    def call(self, method, *params, wallet=False):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        body = json.dumps({'jsonrpc': '1.0', 'id': 'r23', 'method': method, 'params': params}).encode()
        request = Request(self.url + ('/wallet/sponsor' if wallet else '/'), data=body,
                          headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            response = self.client.open(request, timeout=30)
        except HTTPError as error:
            response = error
        with response:
            reply = json.load(response, parse_float=Decimal)
        if reply['error']:
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']


@contextmanager
def node(rate):
    with tempfile.TemporaryDirectory(prefix='sitoshi-r23-entry-') as directory:
        with socket.socket() as reservation:
            reservation.bind(('127.0.0.1', 0))
            port = reservation.getsockname()[1]
        rpc = RPC(port, Path(directory) / 'regtest' / '.cookie')
        dust_fee_btc_kvb = Decimal(rate * 1000) / SAT
        args = ['bitcoind', '-regtest', f'-datadir={directory}', f'-rpcport={port}', '-listen=0',
                '-connect=0', '-server=1', '-printtoconsole=0', '-acceptnonstdtxn=0',
                f'-dustrelayfee={dust_fee_btc_kvb:.8f}']
        process = subprocess.Popen(args)
        try:
            deadline = time.monotonic() + 45
            while True:
                require(process.poll() is None, f'bitcoind exited with {process.returncode}')
                try:
                    rpc.call('getblockcount')
                    break
                except (OSError, RuntimeError, URLError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            yield rpc.call
        finally:
            if process.poll() is None:
                try:
                    rpc.call('stop')
                except (OSError, RuntimeError, URLError):
                    process.terminate()
                try:
                    process.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


def wallet_sign(rpc, raw):
    result = rpc('signrawtransactionwithwallet', raw, wallet=True)
    require(result['complete'], result.get('errors', 'incomplete wallet signature'))
    return result['hex']


def mine(rpc, raw, address):
    txid = rpc('sendrawtransaction', raw)
    block = rpc('generatetoaddress', 1, address)[0]
    require(txid in rpc('getblock', block, 1)['tx'], 'broadcast transaction missing from block')
    return txid, block


def check_coin(rpc, txid, vout, amount, script):
    coin = rpc('gettxout', txid, vout, False)
    require(coin and coin['confirmations'] >= 1 and sats(coin['value']) == amount
            and coin['scriptPubKey']['hex'] == script.hex(), f'confirmed output mismatch {txid}:{vout}')
    return sats(coin['value'])


def experiment(rate):
    with node(rate) as rpc:
        rpc('createwallet', 'sponsor')
        miner = rpc('getnewaddress', '', 'bech32', wallet=True)
        sponsor_script = bytes.fromhex(rpc('getaddressinfo', miner, wallet=True)['scriptPubKey'])
        # The recipient uses an independent wallet. Only the sponsor wallet signs or funds transactions.
        rpc('createwallet', 'recipient')
        recipient_descriptor = rpc('getdescriptorinfo', 'rawtr(79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798)')['descriptor']
        recipient_address = rpc('deriveaddresses', recipient_descriptor)[0]
        recipient_script = bytes.fromhex(rpc('validateaddress', recipient_address)['scriptPubKey'])
        require(len(recipient_script) == 34 and recipient_script[:2] == b'\x51\x20', 'P2TR destination')
        rpc('generatetoaddress', 101, miner)
        funding_coin = rpc('listunspent', 1, 9999999, [miner], wallet=True)[0]
        sponsor_value = sats(funding_coin['amount']) - PRINCIPAL - FEE
        funding = unsigned([(funding_coin['txid'], funding_coin['vout'])],
                           [(PRINCIPAL, P2PK), (sponsor_value, sponsor_script)])
        funding_id, _ = mine(rpc, wallet_sign(rpc, funding), miner)
        check_coin(rpc, funding_id, 0, PRINCIPAL, P2PK)
        check_coin(rpc, funding_id, 1, sponsor_value, sponsor_script)
        cases = {}

        def probe(name, previous, principal, sponsor_index, sponsor_in, residue, payout, allowed):
            debit = principal - residue
            topup = payout - debit
            require(0 <= residue <= principal and topup >= 0, 'invalid flow')
            sponsor_out = sponsor_in - FEE - topup
            outputs = ([(residue, P2PK)] if residue else []) + [(payout, recipient_script), (sponsor_out, sponsor_script)]
            require(principal + sponsor_in - sum(value for value, _ in outputs) == FEE, 'fee accounting')
            raw = unsigned([(previous, 0), (previous, sponsor_index)], outputs)
            partial = rpc('signrawtransactionwithkey', raw, [fixture_wif()])
            signed = wallet_sign(rpc, partial['hex'])
            tx = rpc('decoderawtransaction', signed)
            actual = [(sats(o['value']), bytes.fromhex(o['scriptPubKey']['hex'])) for o in tx['vout']]
            require(actual == outputs, name + ' signed output mismatch')
            policy = rpc('testmempoolaccept', [signed])[0]
            reason = policy.get('reject-reason')
            require(policy['txid'] == tx['txid'] and policy['allowed'] == allowed, (name, policy))
            if allowed:
                require(sats(policy['fees']['base']) == FEE and policy['vsize'] == tx['vsize'], (name, policy))
            else:
                require(reason == 'dust', (name, policy))
            cases[name] = {'txid': tx['txid'], 'principal_in_sat': principal, 'protected_change_sat': residue,
                           'principal_debit_sat': debit, 'recipient_sat': payout, 'sponsor_topup_sat': topup,
                           'sponsor_fee_sat': FEE, 'weight_wu': tx['weight'], 'vsize': tx['vsize'],
                           'core_allowed': allowed, 'reject_reason': reason, 'r22_cap_ok': debit <= CAP,
                           'r23_cap_ok': debit <= CAP or (residue == 0 and principal <= FLOOR)}
            return signed

        def opening(name, residue, payout, allowed):
            return probe(name, funding_id, PRINCIPAL, 1, sponsor_value, residue, payout, allowed)

        # Check adjacent values while the other output is independently standard.
        change_min = 224 * rate
        payout_min = 110 * rate
        opening('p2pk_one_below', change_min - 1, 3000, False)
        opening('p2pk_at_boundary', change_min, 3000, True)
        opening('p2tr_one_below', FLOOR, payout_min - 1, False)
        opening('p2tr_at_boundary', FLOOR, payout_min, True)
        opening('immediate_exit_above_floor', 0, PRINCIPAL, True)
        require(not cases['immediate_exit_above_floor']['r23_cap_ok'], 'terminal exception opened too early')

        debit = min(CAP, PRINCIPAL - change_min)
        residue = PRINCIPAL - debit
        require(0 < debit < payout_min and change_min <= residue <= FLOOR, 'entry preconditions')
        opening('fee_sponsorship_only', residue, debit, False)
        entry = opening('sponsored_recipient_topup', residue, payout_min, True)
        require(cases['sponsored_recipient_topup']['r22_cap_ok'], 'first debit exceeds ordinary cap')
        entry_id, entry_block = mine(rpc, entry, miner)
        require(entry_id == cases['sponsored_recipient_topup']['txid'], 'entry identity')
        check_coin(rpc, entry_id, 0, residue, P2PK)
        first_receipt = check_coin(rpc, entry_id, 1, payout_min, recipient_script)
        topup = payout_min - debit
        next_sponsor = check_coin(rpc, entry_id, 2, sponsor_value - topup - FEE, sponsor_script)
        closing = probe('terminal_exit', entry_id, residue, 2, next_sponsor, 0, residue, True)
        require(cases['terminal_exit']['r23_cap_ok'] and not cases['terminal_exit']['r22_cap_ok'], 'exit gate')
        exit_id, exit_block = mine(rpc, closing, miner)
        require(exit_id == cases['terminal_exit']['txid'], 'exit identity')
        second_receipt = check_coin(rpc, exit_id, 0, residue, recipient_script)
        final_sponsor = check_coin(rpc, exit_id, 1, next_sponsor - FEE, sponsor_script)
        require(rpc('gettxout', entry_id, 0, False) is None, 'protected output remains unspent')
        check_coin(rpc, entry_id, 1, first_receipt, recipient_script)
        require(first_receipt + second_receipt == PRINCIPAL + topup, 'recipient total')
        require(sponsor_value - final_sponsor == topup + 2 * FEE, 'sponsor total')
        return {'core_version': rpc('getnetworkinfo')['version'], 'dust_relay_sat_per_vb': rate,
                'p2pk_change_min_sat': change_min, 'p2tr_payout_min_sat': payout_min,
                'entry_block': entry_block, 'exit_block': exit_block, 'cases': cases,
                'confirmed_recipient_sat': first_receipt + second_receipt,
                'confirmed_principal_delivered_sat': first_receipt + second_receipt - topup,
                'confirmed_sponsor_topup_sat': topup, 'two_withdrawal_fees_sat': 2 * FEE}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    runs = [experiment(rate) for rate in (3, 10)]
    require(runs[0]['core_version'] == runs[1]['core_version'], 'different Core builds')
    report = {'schema': 'sitoshi/p2pk-r23-floor-entry/1', 'result': 'PASS', 'verify_cmd': VERIFY,
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'scope': 'One original uncompressed P2PK coin with one protected change output, one P2TR recipient and confirmed sponsor inputs. Core enforces relay policy. The harness evaluates the R22 debit cap and the proposed R23 whole-lineage exception. Recipient attribution is checked from confirmed UTXOs. Both dust rates are node settings. Mining uses an isolated regtest miner.',
              'principal_sat': PRINCIPAL, 'floor_sat': FLOOR, 'cap_sat': CAP, 'runs': runs}
    encoded = json.dumps(report, indent=2, sort_keys=True) + '\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile('w', dir=args.output.parent, encoding='utf-8', delete=False) as staged:
            staged.write(encoded)
        try:
            os.replace(staged.name, args.output)
        finally:
            Path(staged.name).unlink(missing_ok=True)
    print(encoded, end='')


if __name__ == '__main__':
    main()
