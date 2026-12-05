"""Exercise a host-side SIT-BIP-0103 fee approval before Core signs an RBF spend.

The receipt domain is local to this experiment. Core's decoder is the only RPC
used during review. The reviewer gets the funding transaction, enrolled outpoints,
recipient, network and fee ceiling through its trusted fixture setup. The signer
uses ordinary Taproot SIGHASH_DEFAULT. This trial covers a single replacement
family. Persistent cross-session exposure accounting and device behavior remain
separate qualification questions.
"""
import hashlib
import json
import os
import shutil
import socket
import subprocess
import tempfile
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path

import oqs


SAT = 100_000_000
CAP = 10_280
INITIAL_FEE = 2_000
DEPOSIT = 1_000_000
ALGORITHM = 'ML-DSA-44'
DOMAIN = b'Sitoshi/0103/host-fee-review/test-v1'


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def sats(amount):
    value = Decimal(str(amount)) * SAT
    require(value == value.to_integral_value(), 'fractional satoshi')
    return int(value)


def btc(amount):
    return format(Decimal(amount) / SAT, '.8f')


def binary(variable, name):
    path = os.environ.get(variable) or shutil.which(name)
    if not path:
        raise RuntimeError(f'{name} missing from PATH. Set {variable} to its executable.')
    return path


@contextmanager
def isolated_core():
    daemon = binary('BITCOIND', 'bitcoind')
    client = binary('BITCOIN_CLI', 'bitcoin-cli')
    with tempfile.TemporaryDirectory(prefix='sitoshi-0103-review-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        common = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
        with tempfile.TemporaryFile() as log:
            node = subprocess.Popen([daemon, *common, '-listen=0', '-connect=0', '-discover=0', '-dnsseed=0', '-fallbackfee=0.00010000', '-printtoconsole=1'], stdout=log, stderr=subprocess.STDOUT)
            try:
                def rpc(method, *params, wallet=None):
                    args = [client, *common]
                    if wallet is not None:
                        args.append(f'-rpcwallet={wallet}')
                    if method == 'getblockchaininfo':
                        args.extend(['-rpcwait', '-rpcwaittimeout=45'])
                    args.append(method)
                    args.extend(p if isinstance(p, str) else json.dumps(p) for p in params)
                    result = subprocess.run(args, text=True, capture_output=True, timeout=90)
                    if result.returncode:
                        raise RuntimeError(f'{method} failed: {result.stderr.strip()}')
                    value = result.stdout.strip()
                    if value.startswith(('{', '[')):
                        return json.loads(value, parse_float=Decimal)
                    return value

                require(rpc('getblockchaininfo')['chain'] == 'regtest', 'unexpected network')
                yield rpc
            finally:
                if node.poll() is None:
                    node.terminate()
                    try:
                        node.wait(timeout=30)
                    except subprocess.TimeoutExpired:
                        node.kill()
                        node.wait()


class Refusal(ValueError):
    pass


class Review:
    def __init__(self, decode, genesis, deposits, recipient_script, cap):
        self.decode = decode
        self.genesis = genesis
        self.deposits = dict(deposits)
        self.recipient_script = recipient_script
        self.cap = cap

    def statement(self, unsigned, funding):
        parent = self.decode(funding)
        tx = self.decode(unsigned)
        if tx['version'] != 2 or tx['locktime'] != 0:
            raise Refusal('transaction policy')
        inputs = tx['vin']
        points = [(v['txid'], v['vout']) for v in inputs]
        if len(points) != len(self.deposits) or set(points) != self.deposits.keys():
            raise Refusal('deposit set')
        if any(v['sequence'] != 0xfffffffd or v['scriptSig']['hex'] or 'txinwitness' in v for v in inputs):
            raise Refusal('unsigned input policy')
        prevouts = []
        for point in points:
            txid, index = point
            if txid != parent['txid'] or index >= len(parent['vout']):
                raise Refusal('funding identity')
            prev = parent['vout'][index]
            script = prev['scriptPubKey']['hex']
            if prev['n'] != index or script != self.deposits[point]:
                raise Refusal('funding output')
            prevouts.append([txid, index, sats(prev['value']), script])
        outputs = tx['vout']
        if len(outputs) != 1 or outputs[0]['scriptPubKey']['hex'] != self.recipient_script:
            raise Refusal('recipient')
        fee = sum(prev[2] for prev in prevouts) - sats(outputs[0]['value'])
        if not 0 <= fee <= self.cap:
            raise Refusal('fee cap')
        fields = [self.genesis, unsigned, prevouts, self.recipient_script, self.cap, fee]
        payload = json.dumps(fields, separators=(',', ':'), ensure_ascii=True).encode('ascii')
        return hashlib.sha256(DOMAIN + bytes([0]) + payload).digest(), fee


def expect_refusal(results, name, reason, action):
    try:
        action()
    except Refusal as error:
        require(str(error) == reason, f'{name}: expected {reason}, got {error}')
        results[name] = reason
    else:
        raise AssertionError(f'{name}: request passed')


def trial(rpc):
    for wallet in ('fund', 'owner'):
        rpc('createwallet', wallet)
    miner = rpc('getnewaddress', '', 'bech32m', wallet='fund')
    recipient = rpc('getnewaddress', '', 'bech32m', wallet='fund')
    recipient_script = rpc('getaddressinfo', recipient, wallet='fund')['scriptPubKey']
    rpc('generatetoaddress', 101, miner)
    addresses = [rpc('getnewaddress', '', 'bech32m', wallet='owner') for _ in range(8)]
    scripts = {rpc('getaddressinfo', addr, wallet='owner')['scriptPubKey'] for addr in addresses}
    require(len(scripts) == 8 and all(len(s) == 68 and s.startswith('5120') for s in scripts), 'expected eight distinct Taproot keys')
    parent_id = rpc('sendmany', '', {a: btc(DEPOSIT) for a in addresses}, wallet='fund')
    rpc('generatetoaddress', 1, miner)
    funding = rpc('gettransaction', parent_id, wallet='fund')['hex']

    def decode(raw):
        return rpc('decoderawtransaction', raw)

    parent = decode(funding)
    deposits = {(parent_id, v['n']): v['scriptPubKey']['hex'] for v in parent['vout'] if v['scriptPubKey']['hex'] in scripts}
    require(len(deposits) == 8 and set(deposits.values()) == scripts, 'incomplete funding fixture')
    require(all(sats(parent['vout'][i]['value']) == DEPOSIT for _, i in deposits), 'unexpected deposit amount')
    review = Review(decode, rpc('getblockhash', 0), deposits, recipient_script, CAP)
    ordered = list(deposits)

    def candidate(fee, destination=recipient, points=None):
        selected = ordered if points is None else points
        inputs = [{'txid': t, 'vout': i, 'sequence': 0xfffffffd} for t, i in selected]
        return rpc('createrawtransaction', inputs, [{destination: btc(len(ordered) * DEPOSIT - fee)}], 0, True)

    initial = candidate(INITIAL_FEE)
    replacement = candidate(CAP)
    excess = candidate(CAP + 1)
    require(decode(initial)['txid'] != decode(replacement)['txid'], 'replacement must change transaction identity')
    refusals = {}
    schnorr_calls = []
    altered_funding = funding[:-2] + format(int(funding[-2:], 16) ^ 1, '02x')
    require(decode(altered_funding)['txid'] != parent_id, 'funding control must change identity')
    with oqs.Signature(ALGORITHM) as offline, oqs.Signature(ALGORITHM) as verifier:
        public = offline.generate_keypair()

        def approve(raw):
            digest, _ = review.statement(raw, funding)
            return offline.sign(digest)

        def release(raw, receipt, evidence=funding):
            digest, fee = review.statement(raw, evidence)
            if not verifier.verify(digest, receipt, public):
                raise Refusal('fresh approval required')
            schnorr_calls.append(decode(raw)['txid'])
            result = rpc('signrawtransactionwithwallet', raw, [], 'DEFAULT', wallet='owner')
            require(result['complete'], 'wallet signing incomplete')
            signed = decode(result['hex'])
            require(signed['txid'] == schnorr_calls[-1], 'signing changed reviewed transaction')
            witnesses = [v['txinwitness'] for v in signed['vin']]
            require(all(len(w) == 1 and len(bytes.fromhex(w[0])) == 64 for w in witnesses), 'expected default key-path signatures')
            admission, = rpc('testmempoolaccept', [result['hex']])
            require(admission['allowed'], f'Core admission failed: {admission}')
            require(sats(admission['fees']['base']) == fee, 'offline fee differs from Core')
            txid = rpc('sendrawtransaction', result['hex'])
            require(txid == signed['txid'], 'unexpected broadcast identity')
            return txid, witnesses, {'fee_sat': fee, 'vbytes': admission['vsize'], 'approval_bytes': len(receipt)}

        original_receipt = approve(initial)
        first_id, first_witnesses, first_metrics = release(initial, original_receipt)
        reversed_raw = candidate(INITIAL_FEE, points=list(reversed(ordered)))
        wrong_recipient = candidate(INITIAL_FEE, destination=miner)
        duplicates = candidate(INITIAL_FEE, points=ordered[:-1] + [ordered[0]])
        expect_refusal(refusals, 'old_receipt_on_replacement', 'fresh approval required', lambda: release(replacement, original_receipt))
        expect_refusal(refusals, 'old_receipt_on_reordered_inputs', 'fresh approval required', lambda: release(reversed_raw, original_receipt))
        expect_refusal(refusals, 'different_funding_bytes', 'funding identity', lambda: release(initial, original_receipt, altered_funding))
        expect_refusal(refusals, 'changed_recipient', 'recipient', lambda: release(wrong_recipient, original_receipt))
        expect_refusal(refusals, 'repeated_outpoint', 'deposit set', lambda: release(duplicates, original_receipt))
        expect_refusal(refusals, 'approve_one_sat_over', 'fee cap', lambda: approve(excess))
        expect_refusal(refusals, 'release_one_sat_over', 'fee cap', lambda: release(excess, original_receipt))
        require(schnorr_calls == [first_id], 'a refused request reached Schnorr signing')
        fresh = approve(replacement)
        final_id, final_witnesses, final_metrics = release(replacement, fresh)
        require(schnorr_calls == [first_id, final_id], 'unexpected signing calls')
    changed = sum(a != b for a, b in zip(first_witnesses, final_witnesses, strict=True))
    require(changed == len(deposits), 'unexpected retained Schnorr signature')
    pool = rpc('getrawmempool')
    require(final_id in pool and first_id not in pool, 'replacement did not evict original')
    block_hash, = rpc('generatetoaddress', 1, miner)
    mined = rpc('getblock', block_hash, 1)['tx']
    require(final_id in mined and first_id not in mined, 'unexpected mined sweep')
    return {'schema': 'sitoshi/0103-host-fee-cap/1', 'core_version': rpc('getnetworkinfo')['version'], 'liboqs': oqs.oqs_version(), 'initial': first_metrics, 'replacement': final_metrics, 'fee_cap_sat': CAP, 'refusals': refusals, 'refused_requests_reaching_schnorr': 0, 'changed_schnorr_signatures': changed, 'replacement_mined': True, 'scope': 'Host approval guard, one funding transaction, one replacement, DEFAULT signatures; physical signer and persistent exposure ledger untested.'}


if __name__ == '__main__':
    with isolated_core() as core_rpc:
        report = trial(core_rpc)
    report['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print(json.dumps(report, sort_keys=True))
