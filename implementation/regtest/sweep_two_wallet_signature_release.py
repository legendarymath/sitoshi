"""Exercise two independent Schnorr signature releases under a shared PQ wallet approval."""
import base64
import hashlib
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
from urllib.request import Request, urlopen

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_two_wallet_signature_release.json'
SAT = Decimal(100_000_000)
CAP = 10_280
ALG = 'ML-DSA-44'


def check(condition, message):
    if not condition:
        raise AssertionError(message)


class Refused(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise Refused(reason)


def sats(output):
    value = Decimal(output['value']) * SAT
    check(value == value.to_integral_value(), 'fractional satoshi from decoder')
    return int(value)


def amount(n):
    return format(Decimal(n) / SAT, '.8f')


def script(output):
    return bytes.fromhex(output['scriptPubKey']['hex'])


def prevout(vin):
    return vin['txid'], vin['vout']


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    return b'\xfe' + n.to_bytes(4, 'little')


def field(blob):
    return compact(len(blob)) + blob


def unsigned_psbt(candidate, prevouts, output_count):
    # BIP174 v0. Derive every witness UTXO anew from the authenticated parent.
    data = bytearray(b'psbt\xff' + field(b'\x00') + field(bytes.fromhex(candidate)) + b'\x00')
    for output in prevouts:
        txout = sats(output).to_bytes(8, 'little') + field(script(output))
        data.extend(field(b'\x01') + field(txout) + b'\x00')
    data.extend(bytes(output_count))
    return base64.b64encode(data).decode('ascii')


def psbt_size(encoded):
    return len(base64.b64decode(encoded, validate=True))


class Node:
    def __init__(self, directory):
        self.directory = Path(directory)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            self.port = sock.getsockname()[1]
        binary = os.getenv('BITCOIND') or shutil.which('bitcoind')
        check(binary, 'bitcoind executable required')
        self.process = subprocess.Popen([binary, '-regtest', '-server', '-listen=0', '-discover=0',
            '-networkactive=0', '-printtoconsole=0', '-fallbackfee=0.00020000',
            '-rpcbind=127.0.0.1', f'-rpcport={self.port}', f'-datadir={directory}'],
            stdout=subprocess.DEVNULL)

    def rpc(self, method, *params, wallet=None):
        cookie = (self.directory / 'regtest' / '.cookie').read_bytes().strip()
        url = f'http://127.0.0.1:{self.port}/' + (f'wallet/{wallet}' if wallet else '')
        request = Request(url, json.dumps({'id': 'sweep', 'method': method, 'params': params}).encode(),
                          {'Content-Type': 'application/json', 'Authorization': 'Basic ' + base64.b64encode(cookie).decode()})
        try:
            with urlopen(request, timeout=30) as response:
                reply = json.load(response, parse_float=Decimal)
        except HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
        if reply.get('error'):
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']

    def start(self):
        deadline = time.monotonic() + 30
        while time.monotonic() < deadline:
            check(self.process.poll() is None, 'regtest node exited during startup')
            try:
                return self.rpc('getnetworkinfo')['version']
            except (FileNotFoundError, URLError, RuntimeError):
                time.sleep(0.1)
        raise TimeoutError('regtest startup')

    def close(self):
        if self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=15)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def review(rpc, pin, parent_hex, candidate_hex):
    parent = rpc('decoderawtransaction', parent_hex, False)
    tx = rpc('decoderawtransaction', candidate_hex, False)
    require(len(parent['vin']) == 1 and prevout(parent['vin'][0]) == tuple(pin['root']), 'enrolled root')
    outputs = parent['vout']
    require(len(outputs) == 2 and [script(o).hex() for o in outputs] == pin['change'], 'change scripts')
    values = [sats(o) for o in outputs]
    require(min(values) > 0, 'change amount')
    split_fee = pin['root_sat'] - sum(values)
    require(0 <= split_fee <= pin['cap_sat'], 'split fee')
    carry = pin['cap_sat'] - split_fee
    portions = [divmod(carry * v, sum(values)) for v in values]
    require(all(rem == 0 for _, rem in portions), 'fixture requires exactly divisible shares')
    expected = {(parent['txid'], i) for i in range(len(outputs))}
    inputs = [prevout(v) for v in tx['vin']]
    require(len(inputs) == len(expected) and set(inputs) == expected, 'join prevouts')
    require(all(v['scriptSig']['hex'] == '' for v in tx['vin']), 'native unsigned inputs')
    require(len(tx['vout']) == 1 and script(tx['vout'][0]).hex() == pin['recipient'], 'reviewed recipient')
    fee = sum(values) - sats(tx['vout'][0])
    require(0 <= fee <= sum(portions[i][0] for _, i in inputs), 'join fee')
    psbt = unsigned_psbt(candidate_hex, [outputs[i] for _, i in inputs], len(tx['vout']))
    return psbt, fee, [q for q, _ in portions]


def approval_message(pin, candidate):
    enrollment = json.dumps(pin, sort_keys=True, separators=(',', ':')).encode('ascii')
    return b'Sitoshi/regtest/two-wallet-release/v1\x00' + hashlib.sha256(enrollment).digest() + bytes.fromhex(candidate)


def wallet_sign(rpc, wallet, psbt):
    return rpc('walletprocesspsbt', psbt, True, 'DEFAULT', False, False, wallet=wallet)['psbt']


def release(rpc, wallet, pin, parent, candidate, signature, calls):
    psbt, _, _ = review(rpc, pin, parent, candidate)
    with oqs.Signature(ALG) as verifier:
        require(verifier.verify(approval_message(pin, candidate), signature, bytes.fromhex(pin['pq_key'])), 'PQ approval')
    calls[wallet] += 1
    return wallet_sign(rpc, wallet, psbt)


def finalize(rpc, partials, expected_txid):
    lengths = []
    for owner, partial in enumerate(partials):
        decoded = rpc('decodepsbt', partial)
        signed = [i for i, row in enumerate(decoded['inputs']) if row.get('taproot_key_path_sig')]
        check(signed == [owner], f'wallet {owner} signature positions {signed}')
        check(not rpc('finalizepsbt', partial)['complete'], 'one wallet finalized both inputs')
        lengths.append(psbt_size(partial))
    final = rpc('finalizepsbt', rpc('combinepsbt', partials))
    check(final['complete'], 'joint finalization failed')
    tx = rpc('decoderawtransaction', final['hex'])
    check(tx['txid'] == expected_txid, 'finalized transaction differs from reviewed transaction')
    witness_sizes = [[len(bytes.fromhex(item)) for item in v['txinwitness']] for v in tx['vin']]
    check(witness_sizes == [[64], [64]], 'unexpected Taproot witness')
    return final['hex'], {'weight_wu': tx['weight'], 'vsize': tx['vsize'], 'partial_psbt_bytes': lengths,
                          'input_witness_item_bytes': witness_sizes, 'txid': tx['txid']}


def exercise(node, core_version):
    rpc = node.rpc
    owners = ('left', 'right')
    for wallet in ('funding', *owners):
        rpc('createwallet', wallet)
    def address(wallet):
        return rpc('getnewaddress', '', 'bech32m', wallet=wallet)
    miner, root_address, recipient = [address('funding') for _ in range(3)]
    changes = [address(owner) for owner in owners]
    def spk(addr):
        return rpc('validateaddress', addr)['scriptPubKey']
    def mine():
        return rpc('generatetoaddress', 1, miner)[0]
    rpc('generatetoaddress', 101, miner)
    root_sat = 1_202_000
    root_id = rpc('sendtoaddress', root_address, amount(root_sat), wallet='funding')
    funding = rpc('getrawtransaction', root_id, True)
    root_indices = [o['n'] for o in funding['vout'] if script(o).hex() == spk(root_address) and sats(o) == root_sat]
    check(len(root_indices) == 1, 'enrolled funding outpoint')
    mine()
    parent = rpc('createrawtransaction', [{'txid': root_id, 'vout': root_indices[0]}],
                 [{changes[0]: amount(400_000)}, {changes[1]: amount(800_000)}])
    signed_parent = rpc('signrawtransactionwithwallet', parent, wallet='funding')
    check(signed_parent['complete'], 'funding wallet failed to sign split')
    parent_id = rpc('sendrawtransaction', signed_parent['hex'])
    check(parent_id == rpc('decoderawtransaction', parent)['txid'], 'parent txid changed')
    split_block = mine()
    split_stats = rpc('getblockstats', split_block, ['totalfee', 'txs'])
    check(split_stats == {'totalfee': 2000, 'txs': 2}, 'unexpected split block accounting')
    inputs = [{'txid': parent_id, 'vout': i} for i in range(2)]
    def candidate(fee):
        return rpc('createrawtransaction', inputs, [{recipient: amount(1_200_000 - fee)}])
    valid, over, alternate = [candidate(fee) for fee in (8280, 8281, 8279)]
    calls = dict.fromkeys(owners, 0)
    with oqs.Signature(ALG) as issuer:
        pk = issuer.generate_keypair()
        pin = {'root': [root_id, root_indices[0]], 'root_sat': root_sat, 'cap_sat': CAP,
               'change': [spk(addr) for addr in changes], 'recipient': spk(recipient), 'pq_key': pk.hex()}
        clean_psbt, reviewed_fee, portions = review(rpc, pin, parent, valid)
        check(portions == [2760, 5520] and reviewed_fee == 8280, 'enrolled split accounting')
        approval = issuer.sign(approval_message(pin, valid))
    refusals = {}
    for owner in owners:
        for label, raw, reason in [('over_cap', over, 'join fee'), ('changed_in_budget_spend', alternate, 'PQ approval')]:
            try:
                release(rpc, owner, pin, parent, raw, approval, calls)
            except Refused as exc:
                check(str(exc) == reason, f'{owner} {label}: {exc}')
                refusals[f'{owner}/{label}'] = str(exc)
            else:
                raise AssertionError(f'{owner} released {label}')
    check(not any(calls.values()), 'refused requests reached private-key RPC')
    refused_rpc_calls = calls.copy()
    txid = rpc('decoderawtransaction', valid)['txid']
    baseline_hex, baseline = finalize(rpc, [wallet_sign(rpc, w, clean_psbt) for w in owners], txid)
    check(rpc('testmempoolaccept', [baseline_hex])[0]['allowed'], 'Schnorr control failed admission')
    guarded_hex, guarded = finalize(rpc, [release(rpc, w, pin, parent, valid, approval, calls) for w in owners], txid)
    check(calls == dict.fromkeys(owners, 1), 'expected one successful release per wallet')
    check(baseline['weight_wu'] == guarded['weight_wu'], 'paired transaction weights differ')
    check(rpc('sendrawtransaction', guarded_hex) == txid, 'guarded submission txid')
    join_block = mine()
    stats = rpc('getblockstats', join_block, ['totalfee', 'txs'])
    check(stats == {'totalfee': reviewed_fee, 'txs': 2} and txid in rpc('getblock', join_block)['tx'], 'join settlement')
    check(split_stats['totalfee'] + stats['totalfee'] == CAP, 'mined enrollment total')
    return {'schema': 'sitoshi/regtest/two-wallet-signature-release/1', 'core_version': core_version,
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'schnorr_control': baseline, 'pq_guarded': guarded, 'unsigned_psbt_bytes': psbt_size(clean_psbt),
            'detached_approval_bytes': len(approval), 'pq_public_key_bytes': len(pk), 'split_shares_sat': portions,
            'mined_split_fee_sat': split_stats['totalfee'], 'mined_join_fee_sat': stats['totalfee'],
            'mined_total_fee_sat': CAP, 'refusals': refusals, 'signing_rpc_calls_for_refused_requests': refused_rpc_calls,
            'signing_rpc_calls_for_approved_request': calls, 'join_block': join_block,
            'scope': 'Two descriptor wallets on one Core regtest node. A test-only software wrapper enforces a detached ML-DSA approval. Each reviewer starts from the same trusted enrollment pin and the stripped split parent. The fixture exercises an exactly divisible split. Core enforces the two Taproot signatures. Frozen draft integration, direct RPC access control, hardware isolation and PQ consensus enforcement remain open.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-two-wallet-') as directory:
        node = Node(directory)
        try:
            result = exercise(node, node.start())
        finally:
            node.close()
    payload = json.dumps(result, indent=2, sort_keys=True) + '\n'
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as tmp:
        tmp.write(payload)
        temporary = Path(tmp.name)
    try:
        os.replace(temporary, DATASET)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
