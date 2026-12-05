"""Measure exact migration-opening recovery from a pre-funding Core wallet backup."""
import argparse
import base64
import hashlib
import http.client
import json
import os
from pathlib import Path
import platform
import secrets
import shutil
import socket
import subprocess
import tempfile
import time
from urllib.parse import quote


VERIFY = 'python3 implementation/regtest/dormant_commit_exact_opening_restore.py --output benchmarks/dormant_commit_exact_opening_restore.json'
TAG = b'Sitoshi/dormant-exact-opening-fixture/v1\x00'
KINDS = {'p2pkh': 'legacy', 'p2wpkh': 'bech32', 'p2sh_p2wpkh': 'p2sh-segwit'}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def length(raw):
    return len(bytes.fromhex(raw))


def opening(nonce, raw):
    require(len(nonce) == 32, 'invalid nonce width')
    return hashlib.sha256(TAG + nonce + bytes.fromhex(raw)).hexdigest()


def bitcoind_path():
    candidates = [os.environ.get('BITCOIND'), shutil.which('bitcoind'), '/workspace/sitoshi/bin/bitcoind', '/workspace/bitcoin/bin/bitcoind']
    for base in (Path('/workspace/sitoshi'), Path('/workspace'), Path('/opt')):
        candidates.extend(sorted(base.glob('bitcoin*/bin/bitcoind')))
    for name in candidates:
        if name and Path(name).is_file() and os.access(name, os.X_OK):
            return str(name)
    raise RuntimeError('Set BITCOIND to the installed Bitcoin Core daemon')


class Node:
    def __init__(self, folder):
        self.folder = folder
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            self.port = sock.getsockname()[1]
        self.cookie = folder / 'regtest' / '.cookie'
        self.proc = None

    def __enter__(self):
        self.proc = subprocess.Popen([bitcoind_path(), '-regtest', '-server=1', '-listen=0', '-connect=0', '-discover=0', '-dnsseed=0', '-printtoconsole=0', '-fallbackfee=0.0002', '-datadir=' + str(self.folder), '-rpcport=' + str(self.port)], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)
        try:
            deadline = time.monotonic() + 90
            while time.monotonic() < deadline and self.proc.poll() is None:
                try:
                    if self.call('getblockchaininfo')['chain'] == 'regtest':
                        return self
                except (OSError, RuntimeError, http.client.HTTPException):
                    pass
                time.sleep(0.15)
            raise RuntimeError('isolated regtest failed to start')
        except BaseException:
            self.__exit__(None, None, None)
            raise

    def __exit__(self, *_):
        if self.proc.poll() is None:
            self.proc.terminate()
            try:
                self.proc.wait(timeout=30)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait()

    def call(self, method, *params, wallet=None):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=90)
        route = '/' if wallet is None else '/wallet/' + quote(wallet, safe='')
        try:
            conn.request('POST', route, json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}), {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            reply = json.loads(conn.getresponse().read())
        finally:
            conn.close()
        if reply.get('error'):
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']


def sign_raw(node, template, wallet):
    signed = node.call('signrawtransactionwithwallet', template, wallet=wallet)
    require(signed['complete'], 'raw signing incomplete')
    return signed['hex']


def sign_psbt(node, template, wallet):
    unsigned = node.call('converttopsbt', template)
    processed = node.call('walletprocesspsbt', unsigned, wallet=wallet)
    final = node.call('finalizepsbt', processed['psbt'])
    require(final['complete'], 'restored PSBT signing incomplete')
    return final['hex']


def admitted(node, raw):
    result, = node.call('testmempoolaccept', [raw])
    require(result['allowed'], f'payment failed admission: {result}')


def make_commit(node, digest):
    unfilled = node.call('createrawtransaction', [], [{'data': digest}])
    funded = node.call('fundrawtransaction', unfilled, wallet='miner')
    return node.call('sendrawtransaction', sign_raw(node, funded['hex'], 'miner'))


def read_digest(tx):
    scripts = [out['scriptPubKey']['hex'] for out in tx['vout'] if out['scriptPubKey']['type'] == 'nulldata']
    require(len(scripts) == 1 and len(scripts[0]) == 68 and scripts[0].startswith('6a20'), 'expected one direct push of a 32-byte commitment')
    return scripts[0][4:]


def compare(node, template, nonce, mined_digest):
    # This function receives neither the original signature nor the original wallet.
    raw = sign_raw(node, template, 'restored')
    psbt = sign_psbt(node, template, 'restored')
    for signed in (raw, psbt):
        admitted(node, signed)
    # Locktime is the last four bytes of the stored unsigned transaction. Both
    # heights have passed. Keep the same inputs, output amounts and destinations.
    require(template.endswith('00000000'), 'unexpected original locktime')
    variant = sign_raw(node, template[:-8] + '01000000', 'restored')
    admitted(node, variant)
    different_nonce = bytes([nonce[0] ^ 1]) + nonce[1:]
    require(opening(nonce, variant) != mined_digest, 'changed locktime opened commitment')
    require(opening(different_nonce, raw) != mined_digest, 'changed nonce opened commitment')
    return {'raw': raw, 'psbt': psbt}, variant


def experiment(node, backup):
    for name in ('miner', 'original'):
        node.call('createwallet', name)
    miner_addr = node.call('getnewaddress', wallet='miner')
    node.call('generatetoaddress', 101, miner_addr)
    node.call('backupwallet', str(backup), wallet='original')
    addresses = {k: node.call('getnewaddress', '', t, wallet='original') for k, t in KINDS.items()}
    funding_id = node.call('sendmany', '', {addr: '0.02000000' for addr in addresses.values()}, wallet='miner')
    funding_block, = node.call('generatetoaddress', 1, miner_addr)
    funding = node.call('getrawtransaction', funding_id, True, funding_block)
    cases = {}
    for kind, addr in addresses.items():
        vout, = [v['n'] for v in funding['vout'] if v['scriptPubKey'].get('address') == addr]
        dest = node.call('getnewaddress', '', 'bech32', wallet='miner')
        template = node.call('createrawtransaction', [{'txid': funding_id, 'vout': vout, 'sequence': 4294967293}], [{dest: '0.01990000'}], 0)
        original = sign_raw(node, template, 'original')
        admitted(node, original)
        nonce = secrets.token_bytes(32)
        sponsor_id = make_commit(node, opening(nonce, original))
        cases[kind] = (vout, template, original, nonce, sponsor_id)
    node.call('unloadwallet', 'original')
    commit_block, = node.call('generatetoaddress', 1, miner_addr)
    node.call('restorewallet', 'restored', str(backup))
    require('original' not in node.call('listwallets'), 'original wallet is still loaded')
    restored_coins = {(r['txid'], r['vout']) for r in node.call('listunspent', wallet='restored')}
    rows = {}
    to_mine = {}
    for kind, (vout, template, original, nonce, sponsor_id) in cases.items():
        require((funding_id, vout) in restored_coins, 'pre-funding backup missed ' + kind)
        mined_digest = read_digest(node.call('getrawtransaction', sponsor_id, True, commit_block))
        require(opening(nonce, original) == mined_digest, 'archive control failed')
        attempts, variant = compare(node, template, nonce, mined_digest)
        baseline = node.call('decoderawtransaction', original)
        paths = {}
        for name, raw in attempts.items():
            tx = node.call('decoderawtransaction', raw)
            matches = opening(nonce, raw) == mined_digest
            exact = bytes.fromhex(raw) == bytes.fromhex(original)
            require(matches == exact, 'digest and full-byte comparison disagree')
            paths[name] = {'opens_mined_digest': matches, 'exact_signed_bytes': exact, 'same_txid': tx['txid'] == baseline['txid'], 'same_wtxid': tx['hash'] == baseline['hash'], 'serialized_bytes': length(raw)}
        rows[kind] = {'funding_vout': vout, 'sponsor_txid': sponsor_id, 'digest': mined_digest, 'archive_control_opens': True, 'wrong_nonce_rejected': True, 'changed_locktime_admitted_but_opening_rejected': True, 'changed_locktime_signed_bytes': length(variant), 'original_signed_bytes': length(original), 'unsigned_bytes': length(template), 'nonce_plus_signed_bytes': len(nonce) + length(original), 'nonce_plus_unsigned_bytes': len(nonce) + length(template), 'paths': paths}
        to_mine[kind] = attempts['raw']
    replay_ids = {k: node.call('sendrawtransaction', raw) for k, raw in to_mine.items()}
    spend_block, = node.call('generatetoaddress', 1, miner_addr)
    for kind, txid in replay_ids.items():
        mined = node.call('getrawtransaction', txid, False, spend_block)
        require(mined == to_mine[kind], 'mined witness bytes differ from submitted payment')
        rows[kind]['mined_raw_replay_txid'] = txid
    return {'schema': 'sitoshi/dormant-commit-exact-opening-restore/1', 'result': 'PASS', 'chain': 'regtest', 'core': node.call('getnetworkinfo')['subversion'], 'machine': platform.machine(), 'funding_block': funding_block, 'commitment_block': commit_block, 'spend_block': spend_block, 'cases': rows, 'exact_openings_by_path': {p: sum(r['paths'][p]['opens_mined_digest'] for r in rows.values()) for p in ('raw', 'psbt')}, 'scope': 'One fresh descriptor wallet backup on the same Core build. Replay uses the saved nonce, the exact unsigned transaction and a full node with the confirmed funding transaction. Payload sizes exclude wallet backup, container framing and inclusion evidence. The digest is fixture-specific. PASS means admission, archival controls and mined-byte checks succeeded. Read each signing path for exact-opening results. Cross-version signing, external signers, nonce recovery and CR-R4 authorization remain untested.', 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'verify_cmd': VERIFY}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='sitoshi-opening-') as tmp:
        folder = Path(tmp) / 'node'
        folder.mkdir()
        with Node(folder) as node:
            report = experiment(node, Path(tmp) / 'before-funding.dat')
    data = json.dumps(report, sort_keys=True, indent=2) + '\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=args.output.parent, delete=False) as out:
            out.write(data)
        os.replace(out.name, args.output)
    print(data, end='')


if __name__ == '__main__':
    main()
