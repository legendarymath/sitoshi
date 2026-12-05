"""Check detached approval eligibility against mined Bitcoin Core key-path signatures."""

import argparse
import base64
from collections import Counter
from decimal import Decimal
import hashlib
import io
import json
import os
from pathlib import Path
import socket
import subprocess
import tempfile


HASH_TYPES = {
    'DEFAULT': 0x00,
    'ALL': 0x01,
    'NONE': 0x02,
    'SINGLE': 0x03,
    'ALL|ANYONECANPAY': 0x81,
    'NONE|ANYONECANPAY': 0x82,
    'SINGLE|ANYONECANPAY': 0x83,
}
ADMITTED = {0x00, 0x01, 0x81}
SAT = Decimal('0.00000001')
VERIFY = 'python3 implementation/regtest/hybrid_mined_approval_hashtype_matrix.py --output benchmarks/hybrid_mined_approval_hashtype_matrix.json'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def signature_type(signature):
    if len(signature) == 64:
        return 0
    if len(signature) == 65 and signature[-1] in {1, 2, 3, 129, 130, 131}:
        return signature[-1]
    raise ValueError('invalid Taproot key-path signature framing')


def approval_eligible(by_outpoint, required):
    return bool(required) and all(by_outpoint.get(point) in ADMITTED for point in required)


def read_exact(stream, size):
    data = stream.read(size)
    check(len(data) == size, 'truncated PSBT')
    return data


def compact_size(stream):
    prefix = read_exact(stream, 1)[0]
    if prefix < 253:
        return prefix
    width = {253: 2, 254: 4, 255: 8}[prefix]
    value = int.from_bytes(read_exact(stream, width), 'little')
    check(value >= {2: 253, 4: 65536, 8: 2**32}[width], 'noncanonical CompactSize')
    return value


def psbt_map(stream):
    result = {}
    while True:
        size = compact_size(stream)
        if size == 0:
            return result
        key = read_exact(stream, size)
        check(key not in result, 'duplicate PSBT key')
        result[key] = read_exact(stream, compact_size(stream))


def input_maps(encoded):
    # Core creates PSBTv0. Each fixture has two inputs and two outputs.
    stream = io.BytesIO(base64.b64decode(encoded, validate=True))
    check(read_exact(stream, 5) == b'psbt\xff', 'PSBT magic')
    check(b'\x00' in psbt_map(stream), 'missing v0 unsigned transaction')
    inputs = [psbt_map(stream), psbt_map(stream)]
    for _ in range(2):
        psbt_map(stream)
    check(not stream.read(1), 'unexpected PSBT maps')
    return inputs


def declared_type(fields, actual):
    raw = fields.get(b'\x03')
    if raw is None:
        return None
    check(raw == actual.to_bytes(4, 'little'), 'PSBT sighash declaration differs from signature')
    return actual


def outpoint(vin):
    return vin['txid'], vin['vout']


def run_matrix(rpc):
    network = rpc('getnetworkinfo')
    check(rpc('getblockchaininfo')['chain'] == 'regtest', 'expected isolated regtest')
    wallets = ('approver_a', 'approver_b')
    destinations = []
    funding_addresses = []
    for wallet in wallets:
        rpc('createwallet', wallet)
        address = rpc('getnewaddress', '', 'bech32m', wallet=wallet)
        funding_addresses.append(address)
        destinations.append(rpc('getnewaddress', '', 'bech32m', wallet=wallet))
        rpc('generatetoaddress', 49, address)
    mining_address = rpc('getnewaddress', '', 'bech32m', wallet=wallets[0])
    rpc('generatetoaddress', 101, mining_address)

    coins = []
    for wallet, address in zip(wallets, funding_addresses):
        entries = rpc('listunspent', 101, 9999999, [address], wallet=wallet)
        check(len(entries) == 49, 'expected 49 mature enrolled coinbases per wallet')
        check(all(e['spendable'] and e['address'] == address for e in entries), 'wallet enrollment')
        coins.append(sorted(entries, key=outpoint))

    cases = []
    pairs = [(a, b) for a in HASH_TYPES for b in HASH_TYPES]
    for index, pair in enumerate(pairs):
        # Alternate the signers' positions so input zero cannot stand in for the approver.
        order = (0, 1) if index % 2 == 0 else (1, 0)
        entries = [coins[owner][index] for owner in order]
        inputs = [{'txid': e['txid'], 'vout': e['vout']} for e in entries]
        outputs = [{destinations[owner]: format(e['amount'] - 500 * SAT, '.8f')} for owner, e in zip(order, entries)]
        unsigned = rpc('createpsbt', inputs, outputs)
        updated = rpc('utxoupdatepsbt', unsigned)
        check(all(b'\x01' in fields for fields in input_maps(updated)), 'missing witness UTXO before signing')
        partials = []
        signatures = {}
        for position, owner in enumerate(order):
            signed = rpc('walletprocesspsbt', updated, True, pair[owner], False, False, wallet=wallets[owner])
            partials.append(signed['psbt'])
            fields = input_maps(signed['psbt'])
            check(b'\x13' not in fields[1 - position], 'wallet signed a foreign input')
            signature = fields[position][b'\x13']
            check(signature_type(signature) == HASH_TYPES[pair[owner]], 'partial signature differs from requested hash type')
            signatures[outpoint(entries[position])] = signature

        joined = rpc('combinepsbt', partials)
        combined_fields = input_maps(joined)
        finalized = rpc('finalizepsbt', joined, False)
        check(finalized['complete'], 'Core could not finalize both inputs')
        final_fields = input_maps(finalized['psbt'])
        declarations = []
        for position, entry in enumerate(entries):
            signature = signatures[outpoint(entry)]
            check(combined_fields[position][b'\x13'] == signature, 'combination changed signature')
            # One witness item, with both CompactSize lengths below 253.
            expected_witness = bytes((1, len(signature))) + signature
            check(final_fields[position][b'\x08'] == expected_witness, 'final PSBT witness differs')
            actual = signature_type(signature)
            declarations.append({'combined': declared_type(combined_fields[position], actual), 'final': declared_type(final_fields[position], actual)})
        extracted = rpc('finalizepsbt', finalized['psbt'], True)
        check(extracted['complete'], 'Core could not extract final transaction')
        raw = extracted['hex']
        txid = rpc('sendrawtransaction', raw)
        cases.append((txid, raw, pair, order, entries, signatures, declarations))

    block_hash = rpc('generatetoaddress', 1, mining_address)[0]
    block = rpc('getblock', block_hash, 2)
    mined = {tx['txid']: tx for tx in block['tx'][1:]}
    check(len(mined) == len(cases) == 49 and set(mined) == {c[0] for c in cases}, 'mined coverage differs from submitted matrix')
    check(rpc('getblockhash', block['height']) == block_hash, 'inactive receipt block')
    totals = Counter()
    metadata_counts = Counter({'combined': 0, 'final': 0})
    records = []
    for txid, raw, pair, order, entries, signatures, declarations in cases:
        tx = mined[txid]
        observed = {}
        enrolled = {}
        input_records = []
        check(len(tx['vin']) == len(tx['vout']) == 2, 'unexpected mined transaction shape')
        for position, vin in enumerate(tx['vin']):
            owner = order[position]
            point = outpoint(vin)
            entry = entries[position]
            check(point == outpoint(entry), 'mined prevout differs from enrollment')
            witness = vin['txinwitness']
            check(len(witness) == 1, 'expected key-path witness without annex')
            signature = bytes.fromhex(witness[0])
            check(signature == signatures[point], 'mined signature differs from partial PSBT')
            observed[point] = signature_type(signature)
            enrolled[owner] = point
            for stage, value in declarations[position].items():
                metadata_counts[stage] += int(value is not None)
            input_records.append({'signer': wallets[owner], 'prev_txid': point[0], 'prev_vout': point[1], 'prev_sats': int(entry['amount'] / SAT), 'prev_script_hex': entry['scriptPubKey'], 'mined_hash_type': observed[point], 'signature_bytes': len(signature), 'psbt_declared_hash_type': declarations[position]})
        decisions = {
            'a': approval_eligible(observed, [enrolled[0]]),
            'b': approval_eligible(observed, [enrolled[1]]),
            'joint': approval_eligible(observed, [enrolled[0], enrolled[1]]),
        }
        expected = [name in ('DEFAULT', 'ALL', 'ALL|ANYONECANPAY') for name in pair]
        check(list(decisions.values()) == [*expected, all(expected)], 'mined approval policy differs from requested signer scopes')
        check(not approval_eligible(observed, []), 'empty approval scope')
        check(not approval_eligible(observed, [enrolled[0], ('00' * 32, 0)]), 'missing enrolled outpoint')
        totals.update({key: int(value) for key, value in decisions.items()})
        records.append({'txid': txid, 'wtxid': tx['hash'], 'raw_transaction_hex': raw, 'requested_a_b': pair, 'inputs': input_records, 'eligible': decisions})
    check(dict(totals) == {'a': 21, 'b': 21, 'joint': 9}, 'matrix totals')
    return {'schema': 'sitoshi/hybrid-mined-approval-hashtypes/1', 'result': 'PASS', 'core': network['subversion'], 'chain': 'regtest', 'block_hash': block_hash, 'height': block['height'], 'mined_payments': len(records), 'eligible_by_scope': dict(totals), 'inputs_with_explicit_psbt_sighash_field': dict(metadata_counts), 'records': records, 'scope': 'Core validates the mined key-path spends. The local wallet gate reads their signature hash types for specified enrolled outpoints. Script-path attribution, independent block inclusion proofs and detached ML-DSA verification are outside this fixture.', 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'verify_cmd': VERIFY}


def benchmark():
    with tempfile.TemporaryDirectory(prefix='sitoshi-mined-hashtypes-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        common = ['-regtest', '-datadir=' + datadir, '-rpcport=' + str(port)]
        node = subprocess.Popen(['bitcoind', *common, '-listen=0', '-connect=0', '-server=1', '-printtoconsole=0'], stdout=subprocess.DEVNULL)

        def rpc(method, *args, wallet=None):
            cmd = ['bitcoin-cli', *common, '-rpcwait', '-rpcwaittimeout=20']
            if wallet is not None:
                cmd.append('-rpcwallet=' + wallet)
            cmd.extend([method, *(arg if isinstance(arg, str) else json.dumps(arg) for arg in args)])
            text = subprocess.check_output(cmd, text=True, timeout=45).strip()
            return json.loads(text, parse_float=Decimal) if text.startswith(('[', '{')) else text

        try:
            return run_matrix(rpc)
        finally:
            if node.poll() is None:
                try:
                    rpc('stop')
                    node.wait(timeout=20)
                except (subprocess.SubprocessError, OSError):
                    if node.poll() is None:
                        node.kill()
                    node.wait()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = benchmark()
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=args.output.parent, encoding='utf-8', delete=False) as handle:
            temporary = Path(handle.name)
            json.dump(result, handle, indent=2)
            handle.write('\n')
        os.replace(temporary, args.output)
    print(json.dumps({key: value for key, value in result.items() if key != 'records'}, sort_keys=True))


if __name__ == '__main__':
    main()
