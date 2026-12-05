"""Measure fee funding for partial exits from a synthetic raw P2PK coin on regtest."""
import hashlib
import json
import os
import socket
import struct
import subprocess
import tempfile
from decimal import Decimal

SAT = 100_000_000
CAPS = (50_000, 12_500)
RATES = (1, 25, 60, 100, 250, 500)
VERIFY = 'python3 implementation/crypto/legacy_p2pk_withdrawal_fee_capacity.py'


def check(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def sats(value):
    scaled = Decimal(value) * SAT
    check(scaled == scaled.to_integral_value(), 'fractional satoshi')
    return int(scaled)


def fixture_wif(scalar):
    # Fixed public test fixtures. All keys use compressed regtest WIF encoding.
    data = b'\xef' + scalar.to_bytes(32, 'big') + b'\x01'
    checksum = hashlib.sha256(hashlib.sha256(data).digest()).digest()[:4]
    number = int.from_bytes(data + checksum, 'big')
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    result = ''
    while number:
        number, digit = divmod(number, 58)
        result = alphabet[digit] + result
    return result


def short_vector(data):
    check(len(data) < 253, 'fixture needs a longer CompactSize')
    return bytes([len(data)]) + data


def serialize(inputs, outputs, owner_script_sig=b''):
    raw = bytearray(struct.pack('<iB', 2, len(inputs)))
    for index, coin in enumerate(inputs):
        raw.extend(bytes.fromhex(coin['txid'])[::-1])
        raw.extend(struct.pack('<I', coin['vout']))
        raw.extend(short_vector(owner_script_sig if index == 0 else b''))
        raw.extend(b'\xff' * 4)
    raw.append(len(outputs))
    for value, script in outputs:
        raw.extend(struct.pack('<Q', value))
        raw.extend(short_vector(script))
    raw.extend(bytes(4))
    return bytes(raw)


def mine_coin(rpc, descriptor):
    block_hash = rpc('generatetodescriptor', 1, descriptor)[0]
    coinbase = rpc('getblock', block_hash, 2)['tx'][0]
    paid, = [out for out in coinbase['vout'] if out['value'] > 0]
    return {'txid': coinbase['txid'], 'vout': paid['n'], 'value': sats(paid['value']),
            'script': bytes.fromhex(paid['scriptPubKey']['hex'])}


def run(rpc):
    owner_key, sponsor_key = fixture_wif(1), fixture_wif(2)
    owner_desc = rpc('getdescriptorinfo', 'pk(' + owner_key + ')')['descriptor']
    sponsor_desc = rpc('getdescriptorinfo', 'wpkh(' + sponsor_key + ')')['descriptor']
    owner = mine_coin(rpc, owner_desc)
    sponsor = mine_coin(rpc, sponsor_desc)
    rpc('generatetodescriptor', 100, owner_desc)
    check(owner['value'] == 50 * SAT and len(owner['script']) == 35 and
          owner['script'][:1] == b'\x21' and owner['script'][-1:] == b'\xac', 'owner fixture')
    check(len(sponsor['script']) == 22 and sponsor['script'][:2] == b'\x00\x14', 'fee coin fixture')
    # A standard 32-byte witness-program destination for measuring the paying tx.
    destination = b'\x00\x20' + hashlib.sha256(owner['script']).digest()

    def sign_and_test(inputs, outputs):
        keys = [owner_key] if len(inputs) == 1 else [owner_key, sponsor_key]
        signed = rpc('signrawtransactionwithkey', serialize(inputs, outputs).hex(), keys)
        check(signed['complete'], 'incomplete fixture signature')
        decoded = rpc('decoderawtransaction', signed['hex'])
        observed = [(sats(out['value']), bytes.fromhex(out['scriptPubKey']['hex']))
                    for out in decoded['vout']]
        check(observed == outputs, 'decoded outputs differ from the requested withdrawal')
        check([(txin['txid'], txin['vout']) for txin in decoded['vin']] ==
              [(coin['txid'], coin['vout']) for coin in inputs], 'input mismatch')
        admission, = rpc('testmempoolaccept', [signed['hex']], 0)
        fee = sum(coin['value'] for coin in inputs) - sum(value for value, _ in observed)
        if admission['allowed']:
            check(sats(admission['fees']['base']) == fee, 'Core fee mismatch')
            check(admission['vsize'] == decoded['vsize'], 'Core vsize mismatch')
        return decoded, admission, fee

    def standard_payment(amount):
        outputs = [(amount, destination), (owner['value'] - amount - 2000, owner['script'])]
        _, admission, _ = sign_and_test([owner], outputs)
        if not admission['allowed']:
            check(admission.get('reject-reason') == 'dust', admission)
        return admission['allowed']

    low, high = 0, min(CAPS)
    check(not standard_payment(low) and standard_payment(high), 'dust search bracket')
    while high - low > 1:
        middle = (low + high) // 2
        if standard_payment(middle):
            high = middle
        else:
            low = middle
    dust_floor = high
    check(not standard_payment(dust_floor - 1) and standard_payment(dust_floor), 'dust boundary replay')

    rows = []
    for cap in CAPS:
        for sponsored in (False, True):
            inputs = [owner, sponsor] if sponsored else [owner]
            outputs = [(cap, destination), (owner['value'] - cap, owner['script'])]
            if sponsored:
                outputs.append((sponsor['value'], sponsor['script']))
            unsigned_base_bytes = len(serialize(inputs, outputs))
            # Legacy scriptSig is a direct push of up to 73 bytes including the sighash byte.
            max_base_bytes = len(serialize(inputs, outputs, short_vector(bytes(73))))
            # SegWit marker/flag, empty owner witness, then the sponsor's two-item witness.
            witness_bytes = 2 + 1 + 1 + len(short_vector(bytes(73))) + len(short_vector(bytes(33))) if sponsored else 0
            reserved_vbytes = (4 * max_base_bytes + witness_bytes + 3) // 4
            for rate in RATES:
                reserve = rate * reserved_vbytes
                payment = cap if sponsored else max(dust_floor, cap - reserve)
                actual_outputs = [(payment, destination), (owner['value'] - cap, owner['script'])]
                if sponsored:
                    actual_outputs.append((sponsor['value'] - reserve, sponsor['script']))
                decoded, admission, fee = sign_and_test(inputs, actual_outputs)
                check(admission['allowed'], admission)
                check(decoded['vsize'] <= reserved_vbytes, 'fee sizing underestimated the signed tx')
                check(owner['value'] - sats(decoded['vout'][1]['value']) == cap, 'protected debit')
                check(fee == (reserve if sponsored else cap - payment), 'fee source')
                meets_rate = fee >= rate * decoded['vsize']
                # Even an empty owner scriptSig costs this many base bytes. This lower bound
                # can certify impossibility for the fixed output layout without assuming a DER length.
                impossible = not sponsored and cap < dust_floor + rate * unsigned_base_bytes
                check(not (impossible and meets_rate), 'contradictory fee bound')
                if sponsored:
                    check(payment == cap and meets_rate, 'external fee control')
                rows.append({'protected_debit_sat': cap, 'separate_fee_coin': sponsored,
                             'target_sat_per_vb': rate, 'payment_sat': payment, 'fee_sat': fee,
                             'signed_vsize': decoded['vsize'], 'signed_weight': decoded['weight'],
                             'fee_reserve_vbytes': reserved_vbytes, 'unsigned_base_bytes': unsigned_base_bytes,
                             'core_admitted': admission['allowed'], 'achieved_target_rate': meets_rate,
                             'self_funding_impossible_even_with_empty_scriptsig': impossible})
    for cap in CAPS:
        self_paid = [row for row in rows if row['protected_debit_sat'] == cap and not row['separate_fee_coin']]
        check(any(row['achieved_target_rate'] for row in self_paid), 'missing feasible self-funded control')
        check(any(row['self_funding_impossible_even_with_empty_scriptsig'] for row in self_paid), 'missing fee boundary')
    return {'schema': 'sitoshi/raw-p2pk-withdrawal-fee-capacity/1', 'result': 'PASS',
            'core': rpc('getnetworkinfo')['subversion'], 'min_standard_destination_sat': dust_floor,
            'dust_relay_sat_per_kvb': 3000, 'min_relay_sat_per_kvb': 1000, 'rows': rows,
            'scope': 'Independent signed candidates spending mature regtest coinbases. The modeled allowance counts the decrease in the original P2PK principal. Each transaction returns the residue to that script. The separate P2WPKH fee coin is outside the modeled protected class. P2WSH supplies the destination footprint only. Core tests local admission. Target fee rates are scenarios. The impossibility bound applies to this one-input, two-output self-funded layout. No confirmation forecast, PQ authorization, historical-owner authentication or R22 consensus enforcement is tested.',
            'verify_cmd': VERIFY}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-p2pk-fees-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        common = ['-regtest', '-datadir=' + datadir, '-rpcport=' + str(port)]
        daemon = subprocess.Popen([os.getenv('BITCOIND', 'bitcoind'), *common, '-listen=0',
                                   '-networkactive=0', '-acceptnonstdtxn=0', '-minrelaytxfee=0.00001000',
                                   '-dustrelayfee=0.00003000', '-printtoconsole=0'])
        cli = [os.getenv('BITCOIN_CLI', 'bitcoin-cli'), *common]

        def rpc(method, *args):
            argv = [arg if isinstance(arg, str) else json.dumps(arg) for arg in args]
            reply = subprocess.run([*cli, method, *argv], capture_output=True, text=True, timeout=90)
            check(reply.returncode == 0, method + ' ' + reply.stderr.strip())
            return json.loads(reply.stdout, parse_float=Decimal)

        try:
            subprocess.run([*cli, '-rpcwait', '-rpcwaittimeout=45', 'getblockchaininfo'],
                           check=True, stdout=subprocess.DEVNULL, timeout=50)
            result = run(rpc)
        finally:
            try:
                subprocess.run([*cli, 'stop'], capture_output=True, timeout=10)
                daemon.wait(timeout=15)
            except subprocess.TimeoutExpired:
                daemon.kill()
                daemon.wait()
        print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
