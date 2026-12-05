"""Measure pooled payouts and the next withdrawal from distinct bare P2PK lineages."""
import argparse
import base64
import hashlib
import json
import os
import platform
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import Request, urlopen


SAT = 100_000_000
CAP = 165
FEE = 2_000
CHANGE_FLOOR = 672  # Turn 848, rechecked on the paired fixtures below.
VERIFY = 'python3 implementation/regtest/legacy_p2pk_pooled_payout_residue.py --output benchmarks/legacy_p2pk_pooled_payout_residue.json'


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def sats(amount):
    value = Decimal(str(amount)) * SAT
    check(value == value.to_integral_value(), 'fractional satoshi')
    return int(value)


@contextmanager
def regtest():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        raise RuntimeError('Set BITCOIND to the Bitcoin Core daemon executable')
    with tempfile.TemporaryDirectory(prefix='sitoshi-p2pk-pool-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        root = Path(directory)
        cookie = root / 'regtest' / '.cookie'
        args = [binary, '-regtest', '-datadir=' + directory, '-server=1', '-listen=0', '-connect=0', '-discover=0', '-printtoconsole=0', '-acceptnonstdtxn=0', '-dustrelayfee=0.00003000', '-minrelaytxfee=0.00001000', f'-rpcport={port}']
        proc = subprocess.Popen(args)

        def rpc(method, *params, wallet=False):
            route = '/wallet/owner' if wallet else '/'
            data = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode()
            auth = base64.b64encode(cookie.read_bytes().strip()).decode()
            req = Request(f'http://127.0.0.1:{port}{route}', data, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            try:
                with urlopen(req, timeout=90) as response:
                    reply = json.load(response, parse_float=Decimal)
            except HTTPError as exc:
                raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
            if reply['error']:
                raise RuntimeError(f'{method}: {reply["error"]}')
            return reply['result']

        try:
            deadline = time.monotonic() + 60
            while True:
                if proc.poll() is not None:
                    log = root / 'regtest' / 'debug.log'
                    raise RuntimeError(log.read_text(errors='replace')[-2500:] if log.exists() else f'bitcoind exited {proc.returncode}')
                try:
                    if rpc('getblockchaininfo')['chain'] == 'regtest':
                        break
                except (OSError, RuntimeError):
                    pass
                if time.monotonic() >= deadline:
                    raise RuntimeError('regtest startup timeout')
                time.sleep(0.1)
            yield rpc
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def test_wif(scalar):
    # Publicly known regtest-only keys. Omit the compressed-key suffix for historical P2PK.
    payload = b'\xef' + scalar.to_bytes(32, 'big')
    checksum = hashlib.sha256(hashlib.sha256(payload).digest()).digest()[:4]
    value = int.from_bytes(payload + checksum, 'big')
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    encoded = ''
    while value:
        value, digit = divmod(value, 58)
        encoded = alphabet[digit] + encoded
    return encoded


def p2pk(rpc, key):
    descriptor = rpc('getdescriptorinfo', f'pk({key})')['descriptor'].split('#')[0]
    check(descriptor.startswith('pk(') and descriptor.endswith(')'), 'unexpected pk descriptor')
    pub = bytes.fromhex(descriptor[3:-1])
    check(len(pub) == 65 and pub[0] == 4, 'expected uncompressed SEC key')
    return (b'\x41' + pub + b'\xac').hex()


def raw_tx(inputs, outputs):
    # Every count and script length in this fixture fits a one-byte CompactSize.
    check(0 < len(inputs) < 253 and 0 < len(outputs) < 253, 'fixture counts')
    wire = bytearray(struct.pack('<iB', 2, len(inputs)))
    for txid, vout in inputs:
        wire.extend(bytes.fromhex(txid)[::-1] + struct.pack('<IBI', vout, 0, 0xffffffff))
    wire.append(len(outputs))
    for amount, script_hex in outputs:
        script = bytes.fromhex(script_hex)
        check(amount > 0 and len(script) < 253, 'fixture output')
        wire.extend(struct.pack('<QB', amount, len(script)) + script)
    return (wire + bytes(4)).hex()


def experiment(rpc):
    rpc('createwallet', 'owner')

    def wallet(method, *params):
        return rpc(method, *params, wallet=True)

    def address_script(kind):
        address = wallet('getnewaddress', '', kind)
        return address, wallet('getaddressinfo', address)['scriptPubKey']

    miner, fee_script = address_script('bech32')
    destinations = [address_script('bech32m')[1] for _ in range(2)]
    keys = [test_wif(i) for i in (1, 2)]
    scripts = [p2pk(rpc, key) for key in keys]
    check(scripts[0] != scripts[1], 'lineages need distinct scripts')
    rpc('generatetoaddress', 105, miner)
    coin = next(c for c in wallet('listunspent', 101) if c['spendable'])
    amounts = [837, 837, 836, 838]
    funded = [(amount, scripts[i % 2]) for i, amount in enumerate(amounts)]
    funded.extend([(FEE, fee_script), (FEE, fee_script)])
    funded.append((sats(coin['amount']) - sum(v for v, _ in funded) - FEE, fee_script))
    funding = wallet('signrawtransactionwithwallet', raw_tx([(coin['txid'], coin['vout'])], funded))
    check(funding['complete'], 'funding signatures')
    funding_id = rpc('sendrawtransaction', funding['hex'])
    rpc('generatetoaddress', 1, miner)

    # Each lineage owns one fixed return script. The separate confirmed fee input is fully consumed.
    # A source is (outpoint, principal, lineage index). Decode signed amounts to check the local cap.
    def probe(label, sources, fee_index, debits, payouts, want_core, want_cap):
        check(sum(debits) == sum(payouts), label + ': principal conservation')
        inputs = [s[0] for s in sources] + [(funding_id, fee_index)]
        outputs = [(v, destinations[i]) for i, v in enumerate(payouts)]
        for (_, principal, lineage), debit in zip(sources, debits, strict=True):
            check(0 <= debit <= principal, label + ': invalid debit')
            if principal > debit:
                outputs.append((principal - debit, scripts[lineage]))
        partial = rpc('signrawtransactionwithkey', raw_tx(inputs, outputs), keys)
        signed = wallet('signrawtransactionwithwallet', partial['hex'])
        check(signed['complete'], label + ': signatures')
        decoded = rpc('decoderawtransaction', signed['hex'])
        actual = [(sats(out['value']), out['scriptPubKey']['hex']) for out in decoded['vout']]
        check(actual == outputs, label + ': signed outputs')
        check([(i['txid'], i['vout']) for i in decoded['vin']] == inputs, label + ': signed inputs')
        per_lineage = [principal - sum(v for v, script in actual if script == scripts[lineage]) for _, principal, lineage in sources]
        cap_ok = all(0 <= debit <= CAP for debit in per_lineage)
        fee = sum(s[1] for s in sources) + FEE - sum(v for v, _ in actual)
        check(fee == FEE and per_lineage == debits and cap_ok == want_cap, label + ': accounting')
        admission = rpc('testmempoolaccept', [signed['hex']])[0]
        check(admission['allowed'] == want_core, f'{label}: {admission}')
        reason = admission.get('reject-reason')
        if want_core:
            check(sats(admission['fees']['base']) == fee, label + ': Core fee')
        else:
            check(reason == 'dust', f'{label}: unexpected reason {reason}')
        row = {'name': label, 'txid': decoded['txid'], 'payouts_sat': payouts, 'lineage_debits_sat': per_lineage, 'residues_sat': [s[1] - d for s, d in zip(sources, per_lineage)], 'local_cap_ok': cap_ok, 'core_allowed': admission['allowed'], 'reject_reason': reason, 'fee_sat': fee, 'vsize': decoded['vsize'], 'weight_wu': decoded['weight']}
        return row, signed['hex']

    rows = []
    even = [((funding_id, i), amounts[i], i) for i in (0, 1)]
    uneven = [((funding_id, i), amounts[i], i - 2) for i in (2, 3)]
    cases = [
        ('solo_a', even[:1], [165], [165], False, True),
        ('solo_b', even[1:], [165], [165], False, True),
        ('two_separate_payouts', even, [165, 165], [165, 165], False, True),
        ('pooled_one_sat_below', even, [164, 165], [329], False, True),
        ('uneven_one_change_below', uneven, [165, 165], [330], False, True),
        ('uneven_one_debit_above_cap', uneven, [164, 166], [330], True, False),
        ('pooled_at_boundary', even, [165, 165], [330], True, True),
    ]
    for label, sources, debits, payouts, core_ok, cap_ok in cases:
        row, signed_hex = probe(label, sources, 4, debits, payouts, core_ok, cap_ok)
        rows.append(row)
        if label == 'pooled_at_boundary':
            pooled_hex = signed_hex
            pooled_id = row['txid']
    check(rpc('sendrawtransaction', pooled_hex) == pooled_id, 'pooled txid')
    block = rpc('generatetoaddress', 1, miner)[0]
    check(rpc('getrawtransaction', pooled_id, False, block) == pooled_hex, 'mined bytes')
    terminal = []
    for i, (outpoint, _, lineage) in enumerate(even, 1):
        check(rpc('gettxout', *outpoint) is None, 'pooled input still live')
        utxo = rpc('gettxout', pooled_id, i)
        check(utxo['scriptPubKey']['hex'] == scripts[lineage] and utxo['confirmations'] == 1, 'confirmed change')
        principal = sats(utxo['value'])
        check(principal == CHANGE_FLOOR, 'unexpected confirmed balance')
        terminal.append(((pooled_id, i), principal, lineage))
    for label, debits, cap_ok, core_ok in [('next_capped_withdrawal', [165, 165], True, False), ('next_full_exit_control', [672, 672], False, True)]:
        row, _ = probe(label, terminal, 5, debits, [sum(debits)], core_ok, cap_ok)
        rows.append(row)

    # Enumerate the layout's arithmetic after measuring the change boundary. Include full exits.
    # Separability holds because each lineage has a distinct change script and its own fixed cap.
    def room(principal):
        return max(d for d in range(min(CAP, principal) + 1) if principal - d == 0 or principal - d >= CHANGE_FLOOR)

    maxima = {name: sum(room(s[1]) for s in sources) for name, sources in [('even_before', even), ('uneven_before', uneven), ('confirmed_after', terminal)]}
    check(maxima == {'even_before': 330, 'uneven_before': 329, 'confirmed_after': 0}, 'enumerated payout capacity')
    return {'schema': 'sitoshi/legacy-p2pk-pooled-payout-residue/1', 'result': 'PASS', 'core': rpc('getnetworkinfo')['subversion'], 'chain': rpc('getblockchaininfo')['chain'], 'machine': platform.machine(), 'cap_per_lineage_sat': CAP, 'sponsor_fee_sat': FEE, 'dust_relay_sat_per_kvb': 3000, 'funding_txid': funding_id, 'confirmed_pooled_block': block, 'signed_probes': rows, 'max_aggregate_debit_preserving_relayable_change_sat': maxima, 'confirmed_residues_sat': [s[1] for s in terminal], 'verify_cmd': VERIFY, 'scope': 'One owner controls both distinct legacy keys and can receive a shared P2TR payout. Each surviving lineage returns to its original uncompressed P2PK script. The sponsor pays fees only. The capacity enumeration assumes fixed allowances, no carry-forward, and no top-ups or merged change. Core checks relay policy. The harness checks the illustrative cap. These measurements do not establish historical ownership or implement R22.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    with regtest() as rpc:
        result = experiment(rpc)
    result['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    data = json.dumps(result, indent=2, sort_keys=True) + '\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile('w', dir=args.output.parent, delete=False, encoding='utf-8') as handle:
            handle.write(data)
            tmp = Path(handle.name)
        try:
            os.replace(tmp, args.output)
        finally:
            tmp.unlink(missing_ok=True)
    print(data, end='')


if __name__ == '__main__':
    main()
