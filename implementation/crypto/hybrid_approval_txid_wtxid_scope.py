"""Compare txid and wtxid as subjects of detached wallet approvals.

Each fixture is signed by its owning regtest wallet. Core evaluates each signed
transaction separately against the same unspent coin. The detached message is
specific to this experiment and does not reinterpret existing PSBT approvals.
"""
import base64
import hashlib
import json
import socket
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import Request, urlopen

import oqs


PROFILES = {
    'ML-DSA-44': ('ML-DSA-44',),
    'Falcon-padded-512': ('Falcon-padded-512',),
    'SLH-DSA-SHA2-128s': ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'),
}


def require(condition, description):
    if not condition:
        raise ValueError(description)


@contextmanager
def regtest():
    with tempfile.TemporaryDirectory(prefix='approval-subject-') as temp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        cookie = Path(temp, 'regtest', '.cookie')
        node = subprocess.Popen([
            'bitcoind', '-regtest', '-server=1', '-listen=0', '-connect=0',
            '-dnsseed=0', '-discover=0', '-printtoconsole=0',
            f'-datadir={temp}', f'-rpcport={port}',
        ])

        def rpc(method, *params, wallet=False):
            route = '/wallet/archive' if wallet else '/'
            auth = base64.b64encode(cookie.read_bytes().strip()).decode('ascii')
            request = Request(f'http://127.0.0.1:{port}{route}',
                              data=json.dumps({'id': 1, 'method': method, 'params': params}).encode(),
                              headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            try:
                with urlopen(request, timeout=30) as reply:
                    result = json.load(reply, parse_float=Decimal)
            except HTTPError as exc:
                raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
            if result.get('error'):
                raise RuntimeError(f'{method}: {result["error"]}')
            return result['result']

        try:
            deadline = time.monotonic() + 45
            while True:
                if node.poll() is not None:
                    raise RuntimeError(f'private bitcoind exited with {node.returncode}')
                try:
                    rpc('getblockchaininfo')
                    break
                except (OSError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            yield rpc
        finally:
            if node.poll() is None:
                node.terminate()
            try:
                node.wait(timeout=15)
            except subprocess.TimeoutExpired:
                node.kill()
                node.wait()


def bitcoin_id(raw_hex):
    first = hashlib.sha256(bytes.fromhex(raw_hex)).digest()
    return hashlib.sha256(first).digest()[::-1].hex()


def fixtures(rpc):
    rpc('createwallet', 'archive')
    mining = rpc('getnewaddress', '', 'bech32m', wallet=True)
    recipient = rpc('getnewaddress', '', 'bech32m', wallet=True)
    rpc('generatetoaddress', 101, mining)
    coins = rpc('listunspent', 101, 9999999, [mining], wallet=True)
    coin = next(c for c in coins if c['spendable'])
    inputs = [{'txid': coin['txid'], 'vout': coin['vout'], 'sequence': 4294967293}]
    outputs = [{recipient: format(coin['amount'] - Decimal('0.00001000'), '.8f')}]
    cases = [('default', 0, 'DEFAULT'), ('explicit_all', 0, 'ALL'), ('changed_locktime', 1, 'DEFAULT')]
    rows = {}
    for name, locktime, hash_type in cases:
        unsigned = rpc('createrawtransaction', inputs, outputs, locktime)
        signed = rpc('signrawtransactionwithwallet', unsigned, [], hash_type, wallet=True)
        require(signed['complete'], f'{name}: incomplete wallet signature')
        raw = signed['hex']
        decoded = rpc('decoderawtransaction', raw)
        admission, = rpc('testmempoolaccept', [raw])
        require(admission.get('allowed') is True, f'{name}: {admission}')
        require(bitcoin_id(unsigned) == decoded['txid'] == admission['txid'], f'{name}: stripped ID')
        require(bitcoin_id(raw) == decoded['hash'] == admission['wtxid'], f'{name}: witness ID')
        signature_hex, = decoded['vin'][0]['txinwitness']
        signature = bytes.fromhex(signature_hex)
        if hash_type == 'ALL':
            require(len(signature) == 65 and signature[-1] == 1, 'expected explicit SIGHASH_ALL')
        else:
            require(len(signature) == 64, 'expected SIGHASH_DEFAULT')
        rows[name] = {'txid': decoded['txid'], 'wtxid': decoded['hash'],
                      'raw_bytes': len(bytes.fromhex(raw)), 'signature_bytes': len(signature),
                      'vsize': admission['vsize'], 'individually_admitted': True}
    original, alternate, changed = (rows[name] for name, _, _ in cases)
    require(original['txid'] == alternate['txid'], 'the two encodings must spend the same payment')
    require(original['wtxid'] != alternate['wtxid'], 'the two witnesses must differ')
    require(changed['txid'] != original['txid'], 'locktime control must change the stripped transaction')
    return rows


def subject(profile, mode, genesis, row):
    # All identifiers below use the byte order of the displayed RPC hex string.
    label = b'Sitoshi/detached-approval-subject-test/v1\x00'
    prefix = label + profile.encode('ascii') + b'\x00' + mode.encode('ascii') + b'\x00'
    return hashlib.sha256(prefix + bytes.fromhex(genesis) + bytes.fromhex(row[mode])).digest()


def check_approvals(genesis, rows):
    enabled = set(oqs.get_enabled_sig_mechanisms())
    results = []
    for profile, names in PROFILES.items():
        provider = next((name for name in names if name in enabled), None)
        require(provider is not None, f'missing liboqs provider for {profile}')
        with oqs.Signature(provider) as signer, oqs.Signature(provider) as verifier:
            enrolled = signer.generate_keypair()
            for mode in ('txid', 'wtxid'):
                signature = signer.sign(subject(profile, mode, genesis, rows['default']))
                accepted = {name: bool(verifier.verify(subject(profile, mode, genesis, row), signature, enrolled))
                            for name, row in rows.items()}
                expected = {'default': True, 'explicit_all': mode == 'txid', 'changed_locktime': False}
                require(accepted == expected, f'{profile}/{mode}: {accepted}')
                other = 'wtxid' if mode == 'txid' else 'txid'
                require(not verifier.verify(subject(profile, other, genesis, rows['default']), signature, enrolled),
                        f'{profile}: approval subject type must be bound')
                results.append({'profile': profile, 'provider': provider, 'subject': mode,
                                'approval_signature_bytes': len(signature), 'verified': accepted})
    return results


def main():
    with regtest() as rpc:
        genesis = rpc('getblockhash', 0)
        core = rpc('getnetworkinfo')['subversion']
        rows = fixtures(rpc)
    approvals = check_approvals(genesis, rows)
    print(json.dumps({'result': 'PASS', 'core': core, 'transactions': rows, 'approvals': approvals,
                      'scope': 'Detached approvals by independently enrolled keys. Standalone Core admission on one unchanged regtest UTXO. No transaction was broadcast.',
                      'verify_cmd': 'python3 implementation/crypto/hybrid_approval_txid_wtxid_scope.py'}, sort_keys=True))


if __name__ == '__main__':
    main()
