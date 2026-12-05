"""Authenticate archived witness bytes against a locally validated, pruned Core chain.

The caller already knows the publication txid. The regtest uses nine opaque
commitments in a disposable P2WSH fixture. CR-F authorization is a separate check.
"""
import hashlib
import json
import shutil
import socket
import struct
import subprocess
import tempfile
from decimal import Decimal
from pathlib import Path


HERE = Path(__file__)
VERIFY = 'python3 implementation/crypto/dormant_ladder_pruned_witness_receipt.py'
SCRIPT = bytes([0x75]) * 9 + bytes([0x51])


def sha(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return sha(sha(data))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def binary(name):
    found = shutil.which(name)
    if found:
        return found
    for path in sorted(Path('/opt').glob('bitcoin*/bin/' + name)):
        if path.is_file():
            return str(path)
    raise FileNotFoundError(name)


def small_item(data):
    require(len(data) < 253, 'fixture item needs longer CompactSize')
    return bytes([len(data)]) + data


def publication(coin, tag, program):
    output = next(v for v in coin['vout'] if v['scriptPubKey']['hex'] == program.hex())
    value = int(Decimal(str(output['value'])) * 100000000)
    digests = [sha(b'0412 receipt fixture' + bytes([tag, i])) for i in range(9)]
    marker = bytes.fromhex('6a20') + sha(b''.join(digests))
    prevout = bytes.fromhex(coin['txid'])[::-1] + struct.pack('<I', output['n'])
    txin = prevout + bytes.fromhex('00ffffffff')
    outputs = struct.pack('<Q', 0) + small_item(marker)
    outputs += struct.pack('<Q', value - 2000) + small_item(program)
    witness = bytes([10]) + b''.join(map(small_item, digests + [SCRIPT]))
    raw = bytes.fromhex('02000000000101') + txin + bytes([2]) + outputs + witness + bytes(4)
    return raw.hex(), [d.hex() for d in digests]


def witness_path(leaves, position):
    siblings = []
    while len(leaves) > 1:
        other = position ^ 1
        if other < len(leaves):
            siblings.append(leaves[other].hex())
        if len(leaves) % 2:
            leaves = leaves + [leaves[-1]]
        leaves = [hash256(a + b) for a, b in zip(leaves[::2], leaves[1::2])]
        position //= 2
    return siblings


def restore(rpc, receipt, expected_txid):
    proof = bytes.fromhex(receipt['coinbase_proof'])
    require(len(proof) >= 80, 'short block header')
    block = hash256(proof[:80])[::-1].hex()
    header = rpc('getblockheader', block)
    require(header['confirmations'] > 0, 'disconnected receipt')
    coinbase = rpc('decoderawtransaction', receipt['coinbase'])
    require(len(coinbase['vin']) == 1 and 'coinbase' in coinbase['vin'][0], 'expected coinbase')
    require(rpc('verifytxoutproof', receipt['coinbase_proof']) == [coinbase['txid']], 'coinbase inclusion')
    reserved = coinbase['vin'][0].get('txinwitness', [])
    require(len(reserved) == 1 and len(bytes.fromhex(reserved[0])) == 32, 'coinbase reserved value')
    commitments = [bytes.fromhex(v['scriptPubKey']['hex']) for v in coinbase['vout']]
    prefix = bytes.fromhex('6a24aa21a9ed')
    commitments = [script[6:38] for script in commitments if len(script) >= 38 and script.startswith(prefix)]
    require(bool(commitments), 'missing BIP141 commitment')
    tx = rpc('decoderawtransaction', receipt['publication'])
    require(tx['txid'] == expected_txid, 'unexpected publication txid')
    root = bytes.fromhex(tx['hash'])[::-1]
    pos, width = receipt['position'], header['nTx']
    require(type(pos) is int and 0 < pos < width, 'invalid publication position')
    path = iter(receipt['witness_siblings'])
    while width > 1:
        other = root
        if (pos ^ 1) < width:
            encoded = next(path, None)
            require(encoded is not None, 'missing witness sibling')
            other = bytes.fromhex(encoded)
            require(len(other) == 32, 'witness sibling length')
        root = hash256(other + root if pos & 1 else root + other)
        pos //= 2
        width = (width + 1) // 2
    require(next(path, None) is None, 'unused witness sibling')
    require(hash256(root + bytes.fromhex(reserved[0])) == commitments[-1], 'witness commitment mismatch')
    return tx, header['height']


class RpcError(RuntimeError):
    pass


def rejected(action, reason):
    try:
        action()
    except (ValueError, RpcError) as exc:
        require(reason.lower() in str(exc).lower(), 'unexpected refusal: ' + str(exc))
        return
    raise AssertionError('expected refusal: ' + reason)


def run(rpc, directory):
    program = bytes.fromhex('0020') + sha(SCRIPT)
    address = rpc('decodescript', program.hex())['address']
    blocks = rpc('generatetoaddress', 104, address)
    fixtures = {}
    for tag, block in enumerate(blocks[:4]):
        coin = rpc('getblock', block, 2)['tx'][0]
        raw, digests = publication(coin, tag, program)
        txid = rpc('sendrawtransaction', raw)
        fixtures[txid] = digests
    block = rpc('generatetoaddress', 1, address)[0]
    txids = rpc('getblock', block)['tx']
    require(len(txids) == 5 and set(txids[1:]) == set(fixtures), 'unexpected mined publications')
    raw_txs = [rpc('getrawtransaction', txid, False, block) for txid in txids]
    leaves = [bytes(32)] + [bytes.fromhex(rpc('decoderawtransaction', raw)['hash'])[::-1] for raw in raw_txs[1:]]
    cb_proof = rpc('gettxoutproof', [txids[0]], block)
    saved = []
    rows = []
    for pos, txid in enumerate(txids[1:], 1):
        receipt = {'coinbase': raw_txs[0], 'coinbase_proof': cb_proof, 'publication': raw_txs[pos], 'position': pos, 'witness_siblings': witness_path(leaves, pos)}
        file = directory / (txid + '.json')
        file.write_bytes(json.dumps(receipt, separators=(',', ':'), sort_keys=True).encode('ascii'))
        tx, height = restore(rpc, json.loads(file.read_bytes()), txid)
        require(tx['vin'][0]['txinwitness'] == fixtures[txid] + [SCRIPT.hex()], 'archived witness differs from fixture')
        rows.append({'position': pos, 'standalone_json_receipt_B': file.stat().st_size, 'publication_wire_B': len(raw_txs[pos]) // 2, 'coinbase_wire_B': len(raw_txs[0]) // 2, 'coinbase_proof_B': len(cb_proof) // 2, 'explicit_witness_siblings': len(receipt['witness_siblings'])})
        saved.append((txid, file))
    txid, file = saved[-1]
    sample = json.loads(file.read_bytes())
    rpc('invalidateblock', block)
    rejected(lambda: restore(rpc, sample, txid), 'disconnected receipt')
    rpc('reconsiderblock', block)
    require(rpc('getbestblockhash') == block, 'original block did not return')
    rpc('generatetoaddress', 1100, address)
    rpc('pruneblockchain', 750)
    prune_height = rpc('getblockchaininfo')['pruneheight']
    require(prune_height > height, 'fixture block still retained')
    rejected(lambda: rpc('getblock', block, 0), 'pruned')
    for txid, file in saved:
        receipt = json.loads(file.read_bytes())
        tx, restored_height = restore(rpc, receipt, txid)
        require(restored_height == height and tx['vin'][0]['txinwitness'] == fixtures[txid] + [SCRIPT.hex()], 'post-prune recovery mismatch')
        original = bytes.fromhex(receipt['publication'])
        first = bytes.fromhex(fixtures[txid][0])
        require(original.count(first) == 1, 'ambiguous test byte')
        changed = original.replace(first, bytes([first[0] ^ 1]) + first[1:])
        altered = dict(receipt, publication=changed.hex())
        decoded = rpc('decoderawtransaction', altered['publication'])
        require(decoded['txid'] == txid and decoded['hash'] != tx['hash'], 'invalid witness-only control')
        rejected(lambda: restore(rpc, altered, txid), 'witness commitment mismatch')
    return {'result': 'PASS', 'core_version': rpc('getnetworkinfo')['version'], 'publication_block': block, 'publication_height': height, 'prune_height': prune_height, 'rows': rows, 'post_prune_witnesses_restored': len(saved), 'same_txid_changed_witnesses_refused': len(saved), 'disconnected_receipt_refused': True, 'verify_cmd': VERIFY, 'source_sha256': sha(HERE.read_bytes()).hex(), 'scope': 'Standalone uncompressed JSON receipts for a five-transaction regtest block. Recovery starts with a known txid and a receipt saved before pruning. Core supplies the active validated block index and checks coinbase inclusion. The witness branch authenticates exact publication bytes. The disposable P2WSH and opaque commitments isolate archival recovery. Sponsor authorization, receipt discovery, DR-1 and the mapping from a rung to a CR-F opening remain separate gates.'}


def main():
    cli, daemon = binary('bitcoin-cli'), binary('bitcoind')
    with tempfile.TemporaryDirectory(prefix='sitoshi-0412-receipt-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = ['-regtest', '-datadir=' + tmp, '-rpcport=' + str(port)]
        node = subprocess.Popen([daemon, *args, '-server=1', '-listen=0', '-connect=0', '-prune=1', '-fastprune=1', '-disablewallet=1', '-printtoconsole=0'])
        def rpc(method, *values):
            argv = [v if isinstance(v, str) else json.dumps(v, separators=(',', ':')) for v in values]
            result = subprocess.run([cli, *args, '-rpcclienttimeout=180', method, *argv], capture_output=True, text=True, timeout=190)
            if result.returncode:
                raise RpcError(result.stderr.strip())
            answer = result.stdout.strip()
            try:
                return json.loads(answer)
            except json.JSONDecodeError:
                return answer
        try:
            subprocess.run([cli, *args, '-rpcwait', '-rpcwaittimeout=30', 'getblockcount'], check=True, stdout=subprocess.DEVNULL, timeout=35)
            report = run(rpc, Path(tmp))
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()
        print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
