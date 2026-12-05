"""Restore a pre-signed Hourglass recovery bundle on two independent Core regtests."""
import base64
import hashlib
import json
import os
import re
import secrets
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager
from datetime import datetime, timezone
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import ProxyHandler, Request, build_opener

SAT = 100_000_000
DEPOSIT = 50_000_000
FEE = 10_000
DELAY = 3
DATASET = Path(__file__).resolve().parents[2] / 'benchmarks/hourglass_dual_branch_backup.json'
ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def packed_json(obj):
    return (json.dumps(obj, sort_keys=True, separators=(',', ':')) + '\n').encode('ascii')


def rpc_client(port, cookie):
    opener = build_opener(ProxyHandler({}))

    def call(method, *params):
        auth = base64.b64encode(cookie.read_bytes().strip()).decode('ascii')
        req = Request(f'http://127.0.0.1:{port}/', data=packed_json({'id': 1, 'method': method, 'params': params}), headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            response = opener.open(req, timeout=30)
        except HTTPError as err:
            response = err
        with response:
            obj = json.load(response, parse_float=Decimal)
        if obj.get('error'):
            raise RuntimeError(f'{method}: {obj["error"]}')
        return obj['result']

    return call


@contextmanager
def node(directory):
    binary = os.getenv('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        raise RuntimeError('Set BITCOIND to the Bitcoin Core executable')
    directory.mkdir()
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    args = [binary, '-regtest', '-server', '-disablewallet', '-listen=0', '-connect=0', '-dnsseed=0', '-acceptnonstdtxn=0', '-persistmempool=0', '-printtoconsole=0', f'-datadir={directory}', f'-rpcport={port}']
    proc = subprocess.Popen(args, stdout=subprocess.DEVNULL)
    rpc = rpc_client(port, directory / 'regtest' / '.cookie')
    try:
        deadline = time.monotonic() + 45
        while time.monotonic() < deadline:
            if proc.poll() is not None:
                raise RuntimeError(f'bitcoind exited during startup: {proc.returncode}')
            try:
                rpc('getblockcount')
                break
            except (OSError, URLError, RuntimeError):
                time.sleep(0.1)
        else:
            raise RuntimeError('regtest startup timed out')
        yield rpc
    finally:
        if proc.poll() is None:
            try:
                rpc('stop')
            except (OSError, URLError, RuntimeError):
                proc.terminate()
            try:
                proc.wait(15)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()


def fixture_key(rpc):
    scalar = secrets.randbelow(ORDER - 1) + 1
    payload = b'\xef' + scalar.to_bytes(32, 'big') + b'\x01'
    checksum = hashlib.sha256(hashlib.sha256(payload).digest()).digest()[:4]
    number = int.from_bytes(payload + checksum, 'big')
    wif = ''
    while number:
        number, digit = divmod(number, 58)
        wif = ALPHABET[digit] + wif
    desc = rpc('getdescriptorinfo', f'pk({wif})')['descriptor']
    match = re.fullmatch(r'pk\(([0-9a-f]{66})\)#[a-z0-9]{8}', desc)
    require(match is not None, 'expected canonical public descriptor')
    pub = bytes.fromhex(match.group(1))
    keyhash = hashlib.new('ripemd160', hashlib.sha256(pub).digest()).digest()
    return wif, pub, b'\x00\x14' + keyhash


def output(value, script):
    require(0 < len(script) < 253 and value >= 0, 'unsupported fixture output')
    return struct.pack('<QB', value, len(script)) + script


def sign(rpc, wif, prev, outputs, version=2, sequence=0xffffffff):
    txid, index, value, script = prev
    require(0 < len(outputs) < 253 and sum(v for v, _ in outputs) == value - FEE, 'fixture fee mismatch')
    txin = bytes.fromhex(txid)[::-1] + struct.pack('<IBI', index, 0, sequence)
    raw = struct.pack('<iB', version, 1) + txin + bytes([len(outputs)]) + b''.join(output(v, s) for v, s in outputs) + bytes(4)
    coin = {'txid': txid, 'vout': index, 'scriptPubKey': script.hex(), 'amount': f'{value // SAT}.{value % SAT:08d}'}
    result = rpc('signrawtransactionwithkey', raw.hex(), [wif], [coin], 'ALL')
    require(result['complete'], 'fixture signature incomplete')
    return result['hex']


def create_fixture(rpc):
    fund_key, fund_pub, fund_script = fixture_key(rpc)
    parent_key, parent_pub, _ = fixture_key(rpc)
    recovery_key, _, recovery_script = fixture_key(rpc)
    _, _, payout_script = fixture_key(rpc)
    tagged_script = b'\x21' + parent_pub + b'\xac'
    desc = rpc('getdescriptorinfo', f'wpkh({fund_pub.hex()})')['descriptor']
    address = rpc('deriveaddresses', desc)[0]
    hashes = rpc('generatetoaddress', 101, address)
    coinbase = rpc('getblock', hashes[0], 2)['tx'][0]
    mine = next(o for o in coinbase['vout'] if o['scriptPubKey']['hex'] == fund_script.hex())
    reward = int(mine['value'] * SAT)
    funding = sign(rpc, fund_key, (coinbase['txid'], mine['n'], reward, fund_script), [(DEPOSIT, tagged_script), (reward - DEPOSIT - FEE, fund_script)])
    hashes.append(rpc('generateblock', address, [funding])['hash'])
    deposit_id = rpc('decoderawtransaction', funding)['txid']
    branches = {}
    for version in (2, 4):
        parent = sign(rpc, parent_key, (deposit_id, 0, DEPOSIT, tagged_script), [(DEPOSIT - FEE, recovery_script)], version)
        parent_id = rpc('decoderawtransaction', parent)['txid']
        child = sign(rpc, recovery_key, (parent_id, 0, DEPOSIT - FEE, recovery_script), [(DEPOSIT - 2 * FEE, payout_script)], sequence=DELAY)
        branches[str(version)] = {'parent': parent, 'child': child}
    bundle = {'format': 1, 'branches': branches}
    public = {'address': address, 'deposit_txid': deposit_id, 'deposit_script': tagged_script.hex(), 'recovery_script': recovery_script.hex(), 'payout_script': payout_script.hex(), 'tip': hashes[-1], 'prefix_height': len(hashes)}
    return bundle, public, [rpc('getblock', h, 0) for h in hashes]


def admission(rpc, raw):
    result = rpc('testmempoolaccept', [raw])[0]
    return {'allowed': result['allowed'], 'reason': result.get('reject-reason')}


def mined_tx(rpc, address, raw, txid):
    block = rpc('generateblock', address, [raw])['hash']
    info = rpc('getblock', block, 1)
    require(info['tx'][1:] == [txid], 'unexpected block contents')
    require(rpc('getrawtransaction', txid, False, block) == raw, 'mined transaction bytes differ from backup')
    return info['height']


def restore(rpc, backup_path, public, prefix, version):
    for block in prefix:
        require(rpc('submitblock', block) is None, 'funding prefix replay failed')
    require(rpc('getbestblockhash') == public['tip'], 'restored chain differs from fixture')
    deposit = rpc('gettxout', public['deposit_txid'], 0)
    require(deposit and int(deposit['value'] * SAT) == DEPOSIT and deposit['scriptPubKey']['hex'] == public['deposit_script'], 'deposit missing on restored chain')
    bundle = json.loads(backup_path.read_bytes())
    branch = bundle['branches'][str(version)]
    sibling = bundle['branches']['4' if version == 2 else '2']
    parent = rpc('decoderawtransaction', branch['parent'])
    child = rpc('decoderawtransaction', branch['child'])
    require(parent['version'] == version and child['version'] == 2, 'unexpected transaction version')
    require(parent['vin'][0]['txid'] == public['deposit_txid'] and parent['vin'][0]['vout'] == 0, 'wrong deposit outpoint')
    require(parent['vout'][0]['scriptPubKey']['hex'] == public['recovery_script'] and int(parent['vout'][0]['value'] * SAT) == DEPOSIT - FEE, 'wrong recovery output')
    require(child['vin'][0]['sequence'] == DELAY and child['vin'][0]['txid'] == parent['txid'] and child['vin'][0]['vout'] == 0, 'wrong delayed recovery outpoint')
    address = public['address']
    activation = public['prefix_height'] + 2
    if version == 4:
        rpc('generateblock', address, [])
    parent_policy = admission(rpc, branch['parent'])
    if version == 2:
        require(parent_policy['allowed'], f'original parent admission: {parent_policy}')
    else:
        require(parent_policy == {'allowed': False, 'reason': 'version'}, f'marked parent admission: {parent_policy}')
    ph = mined_tx(rpc, address, branch['parent'], parent['txid'])
    require(ph == activation - int(version == 2), 'parent on wrong side of modeled activation')
    sibling_result = admission(rpc, sibling['child'])
    require(sibling_result == {'allowed': False, 'reason': 'missing-inputs'}, f'wrong branch control: {sibling_result}')
    observations = []
    for distance in range(1, DELAY + 1):
        observed = admission(rpc, branch['child'])
        candidate = rpc('getblockcount') + 1
        require(candidate == ph + distance, 'unexpected candidate block height')
        expected = {'allowed': True, 'reason': None} if distance == DELAY else {'allowed': False, 'reason': 'non-BIP68-final'}
        require(observed == expected, f'relative lock at height {candidate}: {observed}')
        observations.append({'candidate_height': candidate, **observed})
        if distance < DELAY:
            rpc('generateblock', address, [])
    ch = mined_tx(rpc, address, branch['child'], child['txid'])
    coin = rpc('gettxout', child['txid'], 0)
    require(ch == ph + DELAY and coin and coin['confirmations'] == 1, 'recovery confirmation missing')
    require(coin['scriptPubKey']['hex'] == public['payout_script'] and int(coin['value'] * SAT) == DEPOSIT - 2 * FEE, 'recovery payout differs')
    return {'version': version, 'parent_txid': parent['txid'], 'child_txid': child['txid'], 'modeled_activation_height': activation, 'parent_height': ph, 'child_height': ch, 'parent_admission': parent_policy, 'sibling_child_admission': sibling_result, 'child_admission': observations, 'parent_raw_B': len(bytes.fromhex(branch['parent'])), 'child_raw_B': len(bytes.fromhex(branch['child'])), 'parent_WU': parent['weight'], 'child_WU': child['weight'], 'confirmed_payout_sat': int(coin['value'] * SAT), 'confirmed_script': coin['scriptPubKey']['hex']}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-branch-backup-') as tmp:
        work = Path(tmp)
        with node(work / 'signer') as signer:
            build = signer('getnetworkinfo')['subversion']
            bundle, public, prefix = create_fixture(signer)
        backup = work / 'public-recovery.json'
        backup.write_bytes(packed_json(bundle))
        single_bytes = len(packed_json({'format': 1, 'branches': {'2': bundle['branches']['2']}}))
        rows = []
        for version in (2, 4):
            with node(work / f'restore-{version}') as rpc:
                rows.append(restore(rpc, backup, public, prefix, version))
        require(rows[0]['parent_txid'] != rows[1]['parent_txid'] and rows[0]['child_txid'] != rows[1]['child_txid'], 'expected two distinct recovery paths')
        require(rows[0]['confirmed_script'] == rows[1]['confirmed_script'] and rows[0]['confirmed_payout_sat'] == rows[1]['confirmed_payout_sat'], 'branch payouts differ')
        size = backup.stat().st_size
        sums = [r['parent_raw_B'] + r['child_raw_B'] for r in rows]
        receipt = {'bitcoin_core': build, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'measured_at_utc': datetime.now(timezone.utc).isoformat(), 'common_tip': public['tip'], 'tagged_deposit_sat': DEPOSIT, 'modeled_block_cap_sat': SAT, 'relative_delay_blocks': DELAY, 'backup': {'encoding': 'compact sorted ASCII JSON, hex transactions, final LF', 'v2_only_file_B': single_bytes, 'both_versions_file_B': size, 'extra_file_B': size - single_bytes, 'v2_only_raw_transaction_B': sums[0], 'both_versions_raw_transaction_B': sum(sums), 'extra_raw_transaction_B': sums[1]}, 'branches': rows, 'scope': 'Prospective enrollment while both signers are available. The fixture designates one P2PK deposit as tagged and its witness payout as outside the tagged set. The parent withdraws less than the modeled 1 BTC cap. Stock Core enforces signatures and relative locks. The harness chooses the parent version at the modeled activation height and supplies the marked parent directly to a regtest miner. Miner transport, deployed Hourglass enforcement and wallets that already lost a signing key are outside this measurement.'}
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as out:
        pending = Path(out.name)
        json.dump(receipt, out, sort_keys=True, indent=2)
        out.write('\n')
    try:
        require(json.loads(pending.read_text()) == receipt, 'receipt round trip failed')
        os.replace(pending, DATASET)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps(receipt, sort_keys=True, indent=2))
    print('PASS benchmarks/hourglass_dual_branch_backup.json')


if __name__ == '__main__':
    main()
