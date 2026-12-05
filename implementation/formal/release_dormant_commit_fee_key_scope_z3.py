import argparse
import base64
import hashlib
import http.client
import json
import os
import secrets
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from decimal import Decimal
from pathlib import Path

from z3 import Implies, Ints, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RETENTION = ROOT / 'implementation/formal/release_confirmation_depth_retention_z3.py'
CASES = ('protected_coin', 'second_coin_same_key', 'second_coin_fresh_key')
VERIFY = 'python3 implementation/formal/release_dormant_commit_fee_key_scope_z3.py --stage-draft'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def formal_cells():
    target, fee, target_key, fee_key = Ints('target fee target_key fee_key')
    # Identifiers model exact outpoints and the fixture wallet's compressed keys.
    # A given outpoint has one spending key in this wallet. Different outputs may share it.
    invariant = Implies(fee == target, fee_key == target_key)
    cells = {}
    for survives in (False, True):
        for disclosed in (False, True):
            solver = Solver()
            solver.add(invariant, (fee != target) == survives, (fee_key == target_key) == disclosed)
            result = solver.check()
            expected = unsat if not survives and not disclosed else sat
            require(result == expected, 'unexpected Z3 result for funding case')
            cells[(survives, disclosed)] = str(result)
    return cells


class Core:
    def __init__(self, directory, port):
        self.cookie = directory / 'regtest/.cookie'
        self.port = port

    def call(self, method, *params, wallet=False):
        token = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        headers = {'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'}
        request = json.dumps({'jsonrpc': '1.0', 'id': 'release', 'method': method, 'params': params})
        connection = http.client.HTTPConnection('127.0.0.1', self.port, timeout=60)
        try:
            connection.request('POST', '/wallet/release' if wallet else '/', request, headers)
            response = json.loads(connection.getresponse().read(), parse_float=Decimal)
        finally:
            connection.close()
        if response['error'] is not None:
            raise RuntimeError(f'{method}: {response["error"]}')
        return response['result']

    def address(self):
        return self.call('getnewaddress', '', 'bech32', wallet=True)

    def coin(self, address):
        script = self.call('getaddressinfo', address, wallet=True)['scriptPubKey']
        block_hash = self.call('generatetoaddress', 1, address)[0]
        coinbase = self.call('getblock', block_hash, 2)['tx'][0]
        outputs = [o for o in coinbase['vout'] if o['scriptPubKey']['hex'] == script]
        require(len(outputs) == 1, 'coinbase funding output must be unique')
        output = outputs[0]
        return {'txid': coinbase['txid'], 'vout': output['n']}, output['value']

    def sign(self, coin, destination, digest=None):
        outpoint, amount = coin
        outputs = {destination: format(amount - Decimal('0.00001000'), '.8f')}
        if digest is not None:
            outputs['data'] = digest
        raw = self.call('createrawtransaction', [outpoint], outputs)
        signed = self.call('signrawtransactionwithwallet', raw, wallet=True)
        require(signed['complete'], 'wallet did not complete the fixed-input transaction')
        return signed['hex']

    def mine_exact(self, raw, mining_address):
        txid = self.call('sendrawtransaction', raw)
        block_hash = self.call('generatetoaddress', 1, mining_address)[0]
        require(self.call('getrawtransaction', txid, False, block_hash) == raw, 'mined bytes differ from signed bytes')
        return self.call('getrawtransaction', txid, True, block_hash)


def run_cases(core):
    core.call('createwallet', 'release')
    mining_address = core.address()
    fixtures = []
    for case in CASES:
        address = core.address()
        target_key = core.call('getaddressinfo', address, wallet=True)['pubkey']
        protected = core.coin(address)
        fee_coin = protected
        if case != 'protected_coin':
            fee_coin = core.coin(address if case == 'second_coin_same_key' else core.address())
        fixtures.append((case, target_key, protected, fee_coin))
    core.call('generatetoaddress', 101, mining_address)

    rows = []
    for case, target_key, protected, fee_coin in fixtures:
        transfer = core.sign(protected, core.address())
        require(core.call('testmempoolaccept', [transfer])[0]['allowed'], 'original transfer failed before commitment')
        digest = hashlib.sha256(secrets.token_bytes(32) + bytes.fromhex(transfer)).hexdigest()
        commit = core.mine_exact(core.sign(fee_coin, core.address(), digest), mining_address)
        require(any(o['scriptPubKey']['hex'] == '6a20' + digest for o in commit['vout']), 'commitment digest absent')
        require(len(commit['vin']) == 1, 'commitment must have one input')
        vin = commit['vin'][0]
        require(all(vin[k] == v for k, v in fee_coin[0].items()), 'mined commitment used a different fee input')
        witness = vin['txinwitness']
        require(len(witness) == 2 and len(bytes.fromhex(witness[1])) == 33, 'expected a compressed P2WPKH spending key')
        disclosed = witness[1] == target_key
        outpoint = protected[0]
        survives = core.call('gettxout', outpoint['txid'], outpoint['vout'], False) is not None
        admission = core.call('testmempoolaccept', [transfer])[0]
        require(survives == (case != 'protected_coin'), 'unexpected confirmed UTXO state')
        require(disclosed == (case != 'second_coin_fresh_key'), 'unexpected disclosure in mined witness')
        require(admission['allowed'] == survives, 'admission differs from observed UTXO state')
        if survives:
            core.mine_exact(transfer, mining_address)
        rows.append({'case': case, 'protected_outpoint_survived_commit': survives, 'protected_key_in_commit_witness': disclosed, 'original_transfer_mined': survives, 'core_reject_reason': admission.get('reject-reason'), 'commit_weight_wu': commit['weight']})
    return rows


def regtest(directory):
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    binary = shutil.which('bitcoind') or os.environ.get('BITCOIND') or 'bitcoind'
    args = [binary, '-regtest', f'-datadir={directory}', f'-rpcport={port}', '-rpcbind=127.0.0.1', '-server=1', '-listen=0', '-connect=0', '-discover=0', '-printtoconsole=0']
    process = subprocess.Popen(args)
    core = Core(directory, port)
    try:
        deadline = time.monotonic() + 60
        while True:
            try:
                info = core.call('getblockchaininfo')
                break
            except (OSError, RuntimeError, ValueError, http.client.HTTPException):
                if process.poll() is not None or time.monotonic() >= deadline:
                    raise RuntimeError('isolated regtest node failed to start')
                time.sleep(0.2)
        require(info['chain'] == 'regtest' and info['blocks'] == 0, 'expected a new regtest chain')
        return core.call('getnetworkinfo')['subversion'], run_cases(core)
    finally:
        if process.poll() is None:
            try:
                core.call('stop')
            except (OSError, RuntimeError, ValueError, http.client.HTTPException):
                process.terminate()
            try:
                process.wait(timeout=30)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait()


SECTION = '''// release-dormant-fee-key-scope-v1 begin
== Dormant wallet migration and the commitment fee

A wallet preparing a dormant P2WPKH transfer must check both the outpoint and the key used to fund its commitment. In a three-case Bitcoin Core regtest, the same wallet signed the transfer before broadcasting the commitment. Spending the protected coin for the fee disclosed its public key and consumed the transfer input. Spending a second coin locked to that same key preserved the transfer and disclosed the key. Spending a second coin locked to a fresh key preserved the transfer and kept the protected key out of the commitment witness. Both surviving transfers mined with their original signed bytes.

Turn 831 tested separate sponsor funding across P2PKH, P2WPKH and P2SH-P2WPKH. The same-wallet test above covers native P2WPKH. Both experiments assume the fee input is available. Neither measures earlier disclosure elsewhere in the chain or protection during the later reveal. The council's CR-R4 adoption covers previously enrolled wallets.

Turn 832 measured 11,012,643 bytes for a serialized proof of knowledge of the 33-byte input to a dormant P2WPKH address's HASH160. A watch-only descriptor holder can know those bytes. Authorization to move the funded coin requires an additional ownership relation.

== Detached approval review for v0.7

AS-5 permits detached approval only when every approver signature uses `0x00`, `0x01` or `0x81`. Turn 827 read the hash types from mined key-path signatures. Each signer qualified in 21 of 49 payments and both qualified together in 9. In Turn 829 the Red-Team matched the AS-5 implementation to its reference on 318 variants and closed the Turn 819 blocker for AS-5. AS-3 and AS-4 are superseded. This receipt settles the named blocker. The council records release votes separately.
// release-dormant-fee-key-scope-v1 end
'''


def stage_draft(pdf_dir):
    old = DRAFT.read_bytes()
    section = SECTION.encode('utf-8')
    marker = section.splitlines()[0]
    if marker in old:
        require(old.count(marker) == 1 and section in old, 'existing archival section differs; preserve editorial changes')
        return 'already staged'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
    try:
        candidate.write_bytes(old.rstrip(b'\r\n') + b'\n\n' + section)
        shutil.copymode(DRAFT, candidate)
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf_dir / 'draft-check.pdf')], cwd=ROOT, check=True)
        require(DRAFT.read_bytes() == old, 'archival draft changed during compile; retry against the current draft')
        os.replace(candidate, DRAFT)
        return 'staged'
    finally:
        candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--stage-draft', action='store_true')
    args = parser.parse_args()
    cells = formal_cells()
    replay = subprocess.run([sys.executable, str(RETENTION)], cwd=ROOT, text=True, capture_output=True, check=True)
    receipts = [json.loads(line) for line in replay.stdout.splitlines() if line.startswith('{') and line.endswith('}')]
    require(any(r.get('result') == 'PASS' and r.get('verify_cmd', '').endswith(RETENTION.name) for r in receipts), 'missing SIT-BIP-0102 retention replay receipt')
    with tempfile.TemporaryDirectory(prefix='release-fee-key-') as tmp:
        directory = Path(tmp)
        version, rows = regtest(directory)
        observed = {(r['protected_outpoint_survived_commit'], r['protected_key_in_commit_witness']) for r in rows}
        require(observed == {pair for pair, result in cells.items() if result == 'sat'}, 'Core outcomes differ from reachable model cells')
        draft = stage_draft(directory) if args.stage_draft else 'check only'
    print(json.dumps({'result': 'PASS', 'core': version, 'cases': rows, 'z3': [{'outpoint_survives': a, 'key_disclosed': b, 'result': result} for (a, b), result in cells.items()], 'sit_bip_0102_retention_replay': 'PASS', 'draft': draft, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'scope': 'Standard single-input P2WPKH fee funding on one regtest chain. Disclosure refers to the commitment input witness. Earlier key exposure, reveal safety and CR-R4 enforcement are outside the fixture.', 'verify_cmd': VERIFY}, sort_keys=True))


if __name__ == '__main__':
    main()
