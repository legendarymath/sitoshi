"""Replay known migration registrations from active Bitcoin Core blocks.

Stock Core validates the P2WSH transport. The observer validates the migration
proofs. The reduced opening window tests ordering, not inclusion probability.
"""
import base64
import hashlib
import json
import os
from pathlib import Path
import secrets
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from urllib.error import HTTPError
from urllib.request import Request, urlopen

import oqs


ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / 'benchmarks/migration_deadline_branch_winner.json'
ALGORITHM = 'ML-DSA-44'
ANCHOR_SAT = 1_000_000
OPEN_FEE_SAT = 5_000
MAGIC = b'STM1'
ORDER = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def compact(n):
    if n < 253:
        return bytes([n])
    return b'\xfd' + struct.pack('<H', n)


def field(data):
    return compact(len(data)) + data


def outpoint(txid, index):
    return bytes.fromhex(txid)[::-1] + struct.pack('<I', index)


def private_wif():
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    secret = (1 + secrets.randbelow(ORDER - 1)).to_bytes(32, 'big')
    payload = b'\xef' + secret + b'\x01'
    number = int.from_bytes(payload + sha(sha(payload))[:4], 'big')
    chars = []
    while number:
        number, digit = divmod(number, 58)
        chars.append(alphabet[digit])
    return ''.join(reversed(chars))


class Core:
    def __init__(self, directory):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        binary = shutil.which('bitcoind')
        check(binary, 'bitcoind missing')
        self.cookie = Path(directory) / 'regtest/.cookie'
        self.url = f'http://127.0.0.1:{port}/'
        self.process = subprocess.Popen([binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-discover=0', '-listenonion=0', '-printtoconsole=0', '-fallbackfee=0.0002', f'-rpcport={port}', f'-datadir={directory}'])

    def rpc(self, method, *params):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode()
        request = Request(self.url, body, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(request, timeout=60) as response:
                answer = json.load(response)
        except HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
        check(answer['error'] is None, f'{method}: {answer["error"]}')
        return answer['result']

    def ready(self):
        end = time.monotonic() + 45
        while time.monotonic() < end:
            check(self.process.poll() is None, 'bitcoind exited during startup')
            try:
                if self.rpc('getblockchaininfo')['chain'] == 'regtest':
                    return
            except (OSError, RuntimeError):
                time.sleep(0.1)
        raise TimeoutError('regtest RPC startup')

    def close(self):
        if self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=20)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def authorize_digest(deposit, destination, public_key):
    return sha(b'Sitoshi migration deadline fixture v1\x00' + deposit + field(destination) + field(public_key))


def witness_script(chunks):
    # The last witness item is consumed first. Each check commits one chunk.
    return b''.join(b'\xa8\x20' + sha(chunk) + b'\x88' for chunk in reversed(chunks)) + b'\x51'


def lock_script(script):
    return b'\x00\x20' + sha(script)


def pay_and_confirm(rpc, miner, address, expected_script):
    txid = rpc('sendtoaddress', address, ANCHOR_SAT / 100_000_000)
    block_hash = rpc('generatetoaddress', 1, miner)[0]
    block = rpc('getblock', block_hash, 2)
    tx = next(tx for tx in block['tx'] if tx['txid'] == txid)
    matching = [v for v in tx['vout'] if v['scriptPubKey']['hex'] == expected_script.hex() and round(v['value'] * 100_000_000) == ANCHOR_SAT]
    check(len(matching) == 1, 'ambiguous registration or deposit output')
    return txid, matching[0]['n'], block['height']


def make_ticket(rpc, miner, label, deposit, wif):
    destination = bytes.fromhex(rpc('getaddressinfo', rpc('getnewaddress', '', 'bech32m'))['scriptPubKey'])
    with oqs.Signature(ALGORITHM) as signer:
        public_key = signer.generate_keypair()
        digest = authorize_digest(deposit, destination, public_key)
        signature = signer.sign(digest)
    legacy = base64.b64decode(rpc('signmessagewithprivkey', wif, digest.hex()), validate=True)
    check((len(public_key), len(signature), len(legacy)) == (1312, 2420, 65), 'unexpected proof encoding')
    payload = MAGIC + public_key + signature + legacy
    chunks = [payload[i:i + 80] for i in range(0, len(payload), 80)]
    script = witness_script(chunks)
    locking = lock_script(script)
    address = rpc('decodescript', locking.hex())['address']
    txid, index, height = pay_and_confirm(rpc, miner, address, locking)
    txin = outpoint(txid, index) + b'\x00' + bytes.fromhex('ffffffff')
    txout = struct.pack('<Q', ANCHOR_SAT - OPEN_FEE_SAT) + field(destination)
    stack = chunks + [script]
    raw = (struct.pack('<I', 2) + b'\x00\x01\x01' + txin + b'\x01' + txout + compact(len(stack)) + b''.join(field(item) for item in stack) + bytes(4)).hex()
    decoded = rpc('decoderawtransaction', raw)
    return {'label': label, 'registration': txid, 'index': index, 'height': height, 'raw': raw, 'txid': decoded['txid'], 'key_sha256': sha(public_key).hex()}


def inspect_opening(rpc, verifier, deposit, owner_address, prevout, tx):
    check(len(tx['vin']) == len(tx['vout']) == 1, 'unexpected opening shape')
    stack = [bytes.fromhex(item) for item in tx['vin'][0]['txinwitness']]
    chunks, script = stack[:-1], stack[-1]
    payload = b''.join(chunks)
    check(chunks == [payload[i:i + 80] for i in range(0, len(payload), 80)], 'noncanonical chunking')
    check(script == witness_script(chunks) and lock_script(script).hex() == prevout['scriptPubKey']['hex'], 'opening does not match registered commitment')
    check(payload.startswith(MAGIC) and len(payload) == 4 + 1312 + 2420 + 65, 'bad opening envelope')
    key, sig, legacy = payload[4:1316], payload[1316:-65], payload[-65:]
    destination = bytes.fromhex(tx['vout'][0]['scriptPubKey']['hex'])
    digest = authorize_digest(deposit, destination, key)
    proof = base64.b64encode(legacy).decode()
    check(verifier.verify(digest, sig, key) and rpc('verifymessage', owner_address, proof, digest.hex()), 'authorization failed')
    wrong = authorize_digest(deposit, destination + b'\x00', key)
    check(not verifier.verify(wrong, sig, key) and not rpc('verifymessage', owner_address, proof, wrong.hex()), 'changed destination accepted')
    fee = round(prevout['value'] * 100_000_000) - round(tx['vout'][0]['value'] * 100_000_000)
    check(fee == OPEN_FEE_SAT, 'confirmed fee mismatch')
    return {'key_sha256': sha(key).hex(), 'wtxid': tx['hash'], 'txid': tx['txid'], 'weight_wu': tx['weight'], 'vsize': tx['vsize'], 'serialized_bytes': tx['size'], 'fee_sat': fee, 'payload_bytes': len(payload), 'witness_script_bytes': len(script), 'payload_chunks': len(chunks)}


def replay(rpc, verifier, tickets, deposit, owner_address, cutoff, deadline):
    tip = rpc('getblockcount')
    entries = {}
    openings = {}
    by_reg = {t['registration']: t for t in tickets}
    for height in range(min(t['height'] for t in tickets), tip + 1):
        block = rpc('getblock', rpc('getblockhash', height), 2)
        for position, tx in enumerate(block['tx']):
            t = by_reg.get(tx['txid'])
            if t is not None and height <= cutoff:
                entries[(tx['txid'], t['index'])] = (height, position, t['label'], tx['vout'][t['index']])
            for vin in tx['vin']:
                entry = entries.get((vin.get('txid'), vin.get('vout')))
                if entry is None:
                    continue
                reg_height, _, label, prevout = entry
                check(reg_height < height and label not in openings, 'opening order')
                receipt = inspect_opening(rpc, verifier, deposit, owner_address, prevout, tx)
                openings[label] = dict(receipt, height=height, block_hash=block['hash'])
    check(len(entries) == len(tickets), 'registration missing on active branch')
    ordered = [row[2] for row in sorted(entries.values())]
    timely = [label for label in ordered if label in openings and openings[label]['height'] <= deadline]
    depth = max(0, tip - deadline + 1)
    return {'tip': tip, 'deadline_confirmations': depth, 'deadline_winner': (timely[0] if timely else 'none') if depth else 'pending', 'six_confirmation_report': depth >= 6, 'undated_winner': ordered[0] if ordered[0] in openings else 'pending', 'openings': openings}


def run(rpc):
    rpc('createwallet', 'migration_fixture')
    miner = rpc('getnewaddress', '', 'bech32')
    rpc('generatetoaddress', 101, miner)
    wif = private_wif()
    descriptor = rpc('getdescriptorinfo', f'pkh({wif})')['descriptor']
    owner = rpc('deriveaddresses', descriptor)[0]
    owner_script = bytes.fromhex(rpc('validateaddress', owner)['scriptPubKey'])
    dep_txid, dep_index, _ = pay_and_confirm(rpc, miner, owner, owner_script)
    deposit = outpoint(dep_txid, dep_index)
    tickets = [make_ticket(rpc, miner, label, deposit, wif) for label in ('A', 'B')]
    early, later = tickets
    check(early['height'] < later['height'] and early['key_sha256'] != later['key_sha256'], 'fixture must have ordered registrations for distinct keys')
    cutoff = later['height']
    deadline = cutoff + 3
    def submit(t):
        admission = rpc('testmempoolaccept', [t['raw']])[0]
        check(admission['allowed'], f'opening admission: {admission}')
        check(rpc('sendrawtransaction', t['raw']) == t['txid'], 'mempool txid mismatch')
    def mine(txids):
        return rpc('generateblock', miner, txids)['hash']
    with oqs.Signature(ALGORITHM) as verifier:
        def read():
            return replay(rpc, verifier, tickets, deposit, owner, cutoff, deadline)
        submit(later)
        mine([later['txid']])
        mine([])
        submit(early)
        check(early['txid'] in rpc('getrawmempool'), 'missing predeadline relay observation')
        before = read()
        old_block = mine([early['txid']])
        old_one = read()
        rpc('generatetoaddress', 5, miner)
        old_six = read()
        rpc('invalidateblock', old_block)
        check(rpc('getblockcount') == deadline - 1 and rpc('getblockheader', old_block)['confirmations'] == -1, 'deadline block still active')
        rolled_back = read()
        replacement = mine([])
        new_one = read()
        if early['txid'] not in rpc('getrawmempool'):
            submit(early)
        mine([early['txid']])
        rpc('generatetoaddress', 4, miner)
        new_six = read()
    snapshots = dict(before=before, original_one=old_one, original_six=old_six, rolled_back=rolled_back, replacement_one=new_one, replacement_six=new_six)
    expected = [('pending', 'pending', 0), ('A', 'A', 1), ('A', 'A', 6), ('pending', 'pending', 0), ('B', 'pending', 1), ('B', 'A', 6)]
    for view, (winner, undated, depth) in zip(snapshots.values(), expected):
        check((view['deadline_winner'], view['undated_winner'], view['deadline_confirmations'], view['six_confirmation_report']) == (winner, undated, depth, depth >= 6), 'branch verdict mismatch')
    check(rolled_back == before and replacement != old_block, 'rollback did not restore the predeadline view')
    check(old_six['openings']['B'] == new_six['openings']['B'], 'surviving opening changed')
    a, b = old_six['openings']['A'], new_six['openings']['A']
    check((a['height'], b['height']) == (deadline, deadline + 1), 'wrong boundary heights')
    check(all(a[k] == b[k] for k in a if k not in ('height', 'block_hash')), 'opening changed during reconfirmation')
    for t in tickets:
        check(new_six['openings'][t['label']]['key_sha256'] == t['key_sha256'], 'recovered wrong key')
    check(rpc('gettxout', dep_txid, dep_index) is not None, 'legacy deposit was spent')
    return {'core': rpc('getnetworkinfo')['subversion'], 'algorithm': ALGORITHM, 'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'deposit': {'txid': dep_txid, 'vout': dep_index}, 'registrations': [{k: t[k] for k in ('label', 'registration', 'index', 'height')} for t in tickets], 'cutoff': cutoff, 'deadline': deadline, 'original_deadline_block': old_block, 'replacement_deadline_block': replacement, 'snapshots': snapshots, 'scope': 'Known registrations for one unspent P2PKH deposit. Core checks P2WSH hash preimages. The observer checks a Bitcoin signed message and ML-DSA over the deposit, destination and key. Sizes apply to this carrier. A forced disconnect and a three-block opening window test branch replay only.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-deadline-') as directory:
        node = Core(directory)
        try:
            node.ready()
            result = run(node.rpc)
        finally:
            node.close()
    OUTPUT.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=OUTPUT.parent, delete=False) as out:
        json.dump(result, out, indent=2, sort_keys=True)
        out.write('\n')
    os.replace(out.name, OUTPUT)
    final = result['snapshots']['replacement_six']
    print(json.dumps({'core': result['core'], 'original_winner': result['snapshots']['original_six']['deadline_winner'], 'replacement_winner': final['deadline_winner'], 'undated_winner': final['undated_winner'], 'confirmed_opening': final['openings']['A']}, sort_keys=True))
    print('PASS', OUTPUT.relative_to(ROOT))


if __name__ == '__main__':
    main()
