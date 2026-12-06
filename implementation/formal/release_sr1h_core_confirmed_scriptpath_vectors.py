"""Generate funded, annex-free BIP342 SIGHASH_DEFAULT vectors on an isolated Core regtest."""
import base64
import hashlib
import http.client
import json
import os
import socket
import struct
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
PUBLIC_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
    'release_sr1h_scalar_range_prefix_deficits_z3.py': '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
}
FIELD = 2**256 - 2**32 - 977
ORDER = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
G = (0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798,
     0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(name, data):
    tag = sha(name.encode('ascii'))
    return sha(tag + tag + data)


def word(n):
    return n.to_bytes(32, 'big')


def u32(n):
    return struct.pack('<I', n)


def u64(n):
    return struct.pack('<Q', n)


def short(n):
    require(0 <= n < 253, 'fixture exceeds single-byte CompactSize domain')
    return bytes([n])


def item(data):
    return short(len(data)) + data


def add(a, b):
    if a is None or b is None:
        return b if a is None else a
    x, y = a
    xx, yy = b
    if x == xx and (y + yy) % FIELD == 0:
        return None
    num, den = (3*x*x, 2*y) if a == b else (yy-y, xx-x)
    slope = num * pow(den, -1, FIELD) % FIELD
    rx = (slope*slope - x - xx) % FIELD
    return rx, (slope*(x-rx) - y) % FIELD


def mul(k):
    p, result = G, None
    while k:
        if k & 1:
            result = add(result, p)
        p = add(p, p)
        k >>= 1
    return result


def sign_fixture(secret, digest):
    # Public test scalars, for the disposable regtest only.
    x, y = mul(secret)
    d = secret if y % 2 == 0 else ORDER - secret
    masked = bytes(a ^ b for a, b in zip(word(d), tagged('BIP0340/aux', bytes(32))))
    nonce = int.from_bytes(tagged('BIP0340/nonce', masked + word(x) + digest), 'big') % ORDER
    require(nonce != 0, 'zero fixture nonce')
    rx, ry = mul(nonce)
    if ry & 1:
        nonce = ORDER - nonce
    e = int.from_bytes(tagged('BIP0340/challenge', word(rx) + word(x) + digest), 'big')
    return word(rx) + word((nonce + e*d) % ORDER)


def leaf(secret):
    script = b'\x20' + word(mul(secret)[0]) + b'\xac'
    h = tagged('TapLeaf', b'\xc0' + item(script))
    tweak = int.from_bytes(tagged('TapTweak', word(G[0]) + h), 'big')
    require(tweak < ORDER, 'out-of-range tweak')
    qx, qy = add(G, mul(tweak))
    return {'secret': secret, 'script': script, 'hash': h, 'spk': b'\x51\x20' + word(qx),
            'control': bytes([0xc0 | (qy & 1)]) + word(G[0])}


class Node:
    def __init__(self, directory):
        with socket.socket() as s:
            s.bind(('127.0.0.1', 0))
            self.port = s.getsockname()[1]
        self.cookie = directory / 'regtest/.cookie'
        self.proc = subprocess.Popen(['bitcoind', '-regtest', '-server=1', '-listen=0', '-networkactive=0',
            '-daemon=0', '-printtoconsole=0', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1',
            '-datadir=' + str(directory), '-rpcport=' + str(self.port)])

    def rpc(self, method, *params):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=30)
        try:
            body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params})
            conn.request('POST', '/', body, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            result = json.loads(conn.getresponse().read(), parse_float=Decimal)
        finally:
            conn.close()
        if result.get('error'):
            raise RuntimeError(f'{method} returned {result["error"]}')
        return result['result']

    def ready(self):
        deadline = time.monotonic() + 30
        while time.monotonic() < deadline:
            require(self.proc.poll() is None, 'isolated bitcoind exited at startup')
            try:
                info = self.rpc('getblockchaininfo')
            except (OSError, RuntimeError, http.client.HTTPException):
                time.sleep(0.15)
                continue
            require(info['chain'] == 'regtest' and info['blocks'] == 0, 'expected a fresh regtest')
            return
        raise RuntimeError('regtest RPC startup timed out')

    def close(self):
        if self.proc.poll() is None:
            try:
                self.rpc('stop')
                self.proc.wait(timeout=12)
            except (OSError, RuntimeError, http.client.HTTPException, subprocess.TimeoutExpired):
                self.proc.terminate()
                self.proc.wait(timeout=10)


def prevout(node, txid, vout, key, sequence):
    utxo = node.rpc('gettxout', txid, vout)
    require(utxo is not None and utxo['confirmations'] > 0, 'missing confirmed prevout')
    spk = bytes.fromhex(utxo['scriptPubKey']['hex'])
    require(spk == key['spk'], 'Core UTXO script does not match control block fixture')
    sats = Decimal(utxo['value']) * 100000000
    require(sats == int(sats), 'fractional satoshi in RPC response')
    return {'txid': txid, 'vout': vout, 'amount': int(sats), 'spk': spk, 'key': key,
            'outpoint': bytes.fromhex(txid)[::-1] + u32(vout), 'sequence': sequence}


def pay(node, miner, inputs, outputs):
    fee = sum(p['amount'] for p in inputs) - sum(v for v, _ in outputs)
    require(fee == 2000, 'unexpected fixture fee')
    txins = b''.join(p['outpoint'] + b'\x00' + u32(p['sequence']) for p in inputs)
    txouts = b''.join(u64(v) + item(s) for v, s in outputs)
    body = short(len(inputs)) + txins + short(len(outputs)) + txouts
    version, lock = u32(2), u32(0)
    stripped = version + body + lock
    fields = [b''.join(p['outpoint'] for p in inputs), b''.join(u64(p['amount']) for p in inputs),
              b''.join(item(p['spk']) for p in inputs), b''.join(u32(p['sequence']) for p in inputs), txouts]
    common = b'\x00\x00' + version + lock + b''.join(sha(f) for f in fields)
    witnesses, rows = [], []
    for index, p in enumerate(inputs):
        key = p['key']
        # Epoch 0, DEFAULT, ext_flag=1, annex_present=0, key_version=0, no OP_CODESEPARATOR.
        preimage = common + b'\x02' + u32(index) + key['hash'] + b'\x00' + b'\xff'*4
        digest = tagged('TapSighash', preimage)
        sig = sign_fixture(key['secret'], digest)
        witnesses.append(b'\x03' + item(sig) + item(key['script']) + item(key['control']))
        rows.append({'input_index': index, 'prev_txid': p['txid'], 'vout': p['vout'], 'amount_sat': p['amount'],
                     'script_pubkey': p['spk'].hex(), 'tapleaf_hash': key['hash'].hex(),
                     'epoch_and_sigmsg_and_extension': preimage.hex(), 'digest': digest.hex()})
    raw = version + b'\x00\x01' + body + b''.join(witnesses) + lock
    txid = sha(sha(stripped))[::-1].hex()
    wtxid = sha(sha(raw))[::-1].hex()
    weight = 3*len(stripped) + len(raw)
    check, = node.rpc('testmempoolaccept', [raw.hex()])
    require(check.get('allowed') is True, f'Core admission failed: {check}')
    require(check['txid'] == txid and check['wtxid'] == wtxid, 'Core admission identifiers differ')
    require(check['vsize'] == (weight+3)//4, 'Core virtual size differs')
    require(node.rpc('sendrawtransaction', raw.hex()) == txid, 'unexpected submitted txid')
    block, = node.rpc('generatetoaddress', 1, miner)
    mined, = [t for t in node.rpc('getblock', block, 2)['tx'] if t['txid'] == txid]
    require(mined['hash'] == wtxid and mined['weight'] == weight, 'confirmed witness or weight differs')
    return {'txid': txid, 'wtxid': wtxid, 'weight': weight, 'block': block, 'signed_tx_hex': raw.hex(),
            'unsigned_tx_hex': stripped.hex(), 'inputs': rows}


def core_panel():
    with tempfile.TemporaryDirectory(prefix='sr1-core-vectors-') as directory:
        node = Node(Path(directory))
        try:
            node.ready()
            a, b = leaf(7), leaf(11)
            miner = node.rpc('decodescript', a['spk'].hex())['address']
            blocks = node.rpc('generatetoaddress', 105, miner)
            def reward(block, sequence):
                cb = node.rpc('getblock', block, 2)['tx'][0]
                out, = [o for o in cb['vout'] if o['scriptPubKey']['hex'] == a['spk'].hex()]
                return prevout(node, cb['txid'], out['n'], a, sequence)
            first = reward(blocks[0], 0xfffffffd)
            tx1 = pay(node, miner, [first], [(first['amount']-12000, b['spk']), (10000, a['spk'])])
            left = reward(blocks[2], 0xfffffffe)
            right = prevout(node, tx1['txid'], 0, b, 0xfffffffd)
            require(left['amount'] != right['amount'] and left['spk'] != right['spk'], 'prevout diversity lost')
            tx2 = pay(node, miner, [left, right], [(left['amount']+right['amount']-2000, a['spk'])])
            return node.rpc('getnetworkinfo')['subversion'], [tx1, tx2]
        finally:
            node.close()


def formal_replays():
    import sys
    results = {}
    for name, expected in REPLAYS.items():
        path = FORMAL / name
        require(sha(path.read_bytes()).hex() == expected, 'replay source changed: ' + name)
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, stdout=subprocess.PIPE, check=True, timeout=45)
        results[name] = {'source_sha256': expected, 'stdout_sha256': sha(run.stdout).hex(), 'exit_code': 0}
    return results


def check_public():
    require(sha(PUBLIC.read_bytes()).hex() == PUBLIC_HASH, 'public v0.9 digest mismatch')
    manifest = (PUBLIC.parent / 'SHA256SUMS.txt').read_text()
    require(any(PUBLIC.name in line and PUBLIC_HASH in line.lower() for line in manifest.splitlines()),
            'public v0.9 manifest entry missing')


def archive():
    marker = '// sr1-core-confirmed-scriptpath-vectors-v1'
    section = (marker + '\n== Recovery payment digest checked by Bitcoin Core\n\n'
        'Bitcoin Core confirmed two annex-free regtest payments made with ordinary tapscript CHECKSIG leaves. '
        'All three inputs used 64-byte SIGHASH_DEFAULT signatures. The second payment spent two confirmed outputs '
        'with different amounts, scriptPubKeys and tapleaf hashes. Core validated the signatures at input indices '
        'zero and one. The replay prints both transactions, their spent output amounts and scripts, and the exact '
        'digest preimage for each signature.\n\n'
        'These vectors cover the Bitcoin signature operation. Comparing R9.11 on the same funded inputs remains '
        'open. F47 still requires an explicit carrier-annex rule. F36 still requires independent verification '
        'and timing of a complete serialized recovery payment proof.\n')
    initial = DRAFT.read_bytes()
    if section.encode() in initial:
        return 'already recorded'
    require(marker.encode() not in initial, 'existing archive entry requires reconciliation')
    proposed = initial + b'\n\n' + section.encode()
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release_core_vectors_', suffix='.typ', delete=False) as f:
        source = Path(f.name)
    try:
        source.write_bytes(proposed)
        os.chmod(source, DRAFT.stat().st_mode)
        with tempfile.TemporaryDirectory(prefix='private-core-vectors-') as tmp:
            pdf = Path(tmp) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)], cwd=ROOT, check=True, timeout=120)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'private Typst output missing PDF header')
        require(DRAFT.read_bytes() == initial, 'draft changed during private compile')
        check_public()
        os.replace(source, DRAFT)
        return 'added after private compile'
    finally:
        source.unlink(missing_ok=True)


def main():
    check_public()
    replays = formal_replays()
    core, payments = core_panel()
    digests = [row['digest'] for tx in payments for row in tx['inputs']]
    require(len(set(digests)) == len(digests) == 3, 'expected three distinct signed digests')
    result = {'status': 'PASS', 'bitcoin_core': core, 'confirmed_payments': payments, 'formal_replays': replays,
              'public_v09_sha256': PUBLIC_HASH, 'release_editor_vote': 'WORKING', 'full_recovery_verify_ms': None,
              'scope': 'Regtest tapscript signature validation with public fixture keys. Exact transaction IDs depend on mined funding blocks. The signed bytes and prevouts allow independent digest replay. R9.11 same-input comparison, annex policy and recovery-proof acceptance remain open.'}
    result['archive'] = archive()
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
