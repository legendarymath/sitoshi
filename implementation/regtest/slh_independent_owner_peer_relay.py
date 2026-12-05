"""Measure full SLH-DSA approval carriage between two standard-policy regtest nodes.

Bitcoin Core enforces the ECDSA spend. The detached verifier enforces the SLH
approvals against the funded scripts and the complete unsigned transaction.
Run from the repository root with bitcoind, openssl and liboqs-python available.
"""
import base64
import contextlib
import hashlib
import json
import os
from pathlib import Path
import socket
import struct
import subprocess
import tempfile
import time
import urllib.error
import urllib.request

import oqs


OWNERS = 16
SLOTS = 99
FUND_SAT = 200_000
FEE_SAT = 160_000
ORDER = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
DATASET = Path('benchmarks/slh_independent_owner_peer_relay.json')
SEQUENCE = bytes.fromhex('feffffff')
VERSION = struct.pack('<I', 2)
LOCKTIME = bytes(4)
HEADER = b'SLR1' + bytes([OWNERS])


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return sha(sha(data))


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + struct.pack('<I', n)


def field(data):
    return compact(len(data)) + data


def wait_for(probe, description, seconds=75):
    until = time.monotonic() + seconds
    last = None
    while time.monotonic() < until:
        try:
            result = probe()
            if result:
                return result
        except (OSError, ValueError, RuntimeError) as exc:
            last = exc
        time.sleep(0.2)
    raise RuntimeError(f'Timeout waiting for {description}. Last error {last}')


class Node:
    def __init__(self, directory, rpc_port, p2p_port):
        self.directory = directory
        self.rpc_port = rpc_port
        self.p2p_port = p2p_port
        self.http = urllib.request.build_opener(urllib.request.ProxyHandler({}))

    def __enter__(self):
        self.directory.mkdir()
        self.log = (self.directory / 'process.log').open('wb')
        args = ['bitcoind', '-regtest', f'-datadir={self.directory}', '-server',
                f'-rpcport={self.rpc_port}', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1',
                f'-port={self.p2p_port}', f'-bind=127.0.0.1:{self.p2p_port}',
                '-connect=0', '-listen=1', '-listenonion=0', '-discover=0', '-dnsseed=0',
                '-fixedseeds=0', '-acceptnonstdtxn=0', '-fallbackfee=0.00005000']
        try:
            self.process = subprocess.Popen(args, stdout=self.log, stderr=subprocess.STDOUT)
            def started():
                if self.process.poll() is not None:
                    raise ChildProcessError((self.directory / 'process.log').read_text()[-1500:])
                return self.call('getblockchaininfo')
            wait_for(started, 'regtest RPC', 30)
        except BaseException:
            self.__exit__(None, None, None)
            raise
        return self

    def call(self, method, *params, wallet=False):
        auth = (self.directory / 'regtest' / '.cookie').read_bytes().strip()
        url = f'http://127.0.0.1:{self.rpc_port}' + ('/wallet/bench' if wallet else '/')
        body = json.dumps(dict(jsonrpc='1.0', id='bench', method=method, params=params)).encode()
        headers = {'Authorization': 'Basic ' + base64.b64encode(auth).decode(), 'Content-Type': 'application/json'}
        request = urllib.request.Request(url, body, headers)
        try:
            with self.http.open(request, timeout=45) as response:
                reply = json.load(response)
        except urllib.error.HTTPError as exc:
            raise RuntimeError(f'{method} {exc.read().decode()[:600]}') from exc
        check(reply['error'] is None, f"{method} {reply['error']}")
        return reply['result']

    def __exit__(self, *_):
        process = getattr(self, 'process', None)
        try:
            if process is not None and process.poll() is None:
                with contextlib.suppress(OSError, RuntimeError):
                    self.call('stop')
                try:
                    process.wait(timeout=12)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()
        finally:
            self.log.close()


def port_numbers():
    with contextlib.ExitStack() as stack:
        sockets = [stack.enter_context(socket.socket()) for _ in range(4)]
        for sock in sockets:
            sock.bind(('127.0.0.1', 0))
        return [sock.getsockname()[1] for sock in sockets]


def openssl(args, data=b''):
    return subprocess.run(['openssl', *args], input=data, capture_output=True, check=True).stdout


def bitcoin_key(directory, index):
    path = str(directory / f'ecdsa-{index}.pem')
    openssl(['ecparam', '-name', 'secp256k1', '-genkey', '-noout', '-out', path])
    der = openssl(['ec', '-in', path, '-pubout', '-conv_form', 'compressed', '-outform', 'DER'])
    prefix = bytes.fromhex('3036301006072a8648ce3d020106052b8104000a032200')
    check(der.startswith(prefix) and len(der) == len(prefix) + 33, 'unexpected public key encoding')
    return path, der[-33:]


def sign_bip143(path, preimage):
    # dgst hashes its input once, producing SHA256d(preimage).
    der = openssl(['dgst', '-sha256', '-sign', path], sha(preimage))
    check(der[:1] == b'\x30' and der[1] == len(der) - 2 and der[2] == 2, 'ECDSA sequence')
    end_r = 4 + der[3]
    check(der[end_r] == 2 and end_r + 2 + der[end_r + 1] == len(der), 'ECDSA scalar length')
    s = int.from_bytes(der[end_r + 2:], 'big')
    check(0 < s < ORDER, 'ECDSA scalar range')
    s = min(s, ORDER - s)
    limb = s.to_bytes((s.bit_length() + 7) // 8, 'big')
    if limb[0] & 128:
        limb = b'\0' + limb
    pair = der[2:end_r] + b'\x02' + bytes([len(limb)]) + limb
    return b'\x30' + bytes([len(pair)]) + pair + b'\x01'


def funded_script(pq_key, ec_key):
    # Consume 99 data items, leaving the ECDSA signature on the stack.
    return b'\x6d' * (SLOTS // 2) + b'\x75' + b'\x20' + sha(pq_key) + b'\x75\x21' + ec_key + b'\xac'


def pack_items(record, mode, index):
    width = 520 if mode == 'wide520' else 80
    if mode == 'single81' and index == 0:
        items = [record[:81], record[81:160]]
        record = record[160:]
    else:
        items = []
    items.extend(record[i:i + width] for i in range(0, len(record), width))
    check(len(items) <= SLOTS, 'approval exceeds funded slot count')
    return items + [b''] * (SLOTS - len(items))


def verify_records(algorithm, packet, digest, scripts, ec_keys):
    check(packet.startswith(HEADER) and len(packet) == len(HEADER) + OWNERS * (32 + 7856), 'packet framing')
    with oqs.Signature(algorithm) as verifier:
        for i in range(OWNERS):
            start = len(HEADER) + i * (32 + 7856)
            key = packet[start:start + 32]
            signature = packet[start + 32:start + 32 + 7856]
            if funded_script(key, ec_keys[i]) != scripts[i] or not verifier.verify(digest, signature, key):
                return False
    return True


def experiment(a, b, directory, stack):
    normalize = lambda name: ''.join(c for c in name.lower() if c.isalnum())
    names = [name for name in oqs.get_enabled_sig_mechanisms()
             if normalize(name) in {'slhdsasha2128s', 'slhdsapuresha2128s'}]
    check(bool(names), 'standard pure SLH-DSA-SHA2-128s unavailable')
    algorithm = sorted(names)[0]
    a.call('addnode', f'127.0.0.1:{b.p2p_port}', 'onetry')
    wait_for(lambda: a.call('getconnectioncount') == b.call('getconnectioncount') == 1, 'one P2P link')
    a.call('createwallet', 'bench')
    miner = a.call('getnewaddress', '', 'bech32', wallet=True)
    a.call('generatetoaddress', 101, miner)
    print('Generating 16 independent funded keys', flush=True)
    signers = [stack.enter_context(oqs.Signature(algorithm)) for _ in range(OWNERS)]
    pq_keys = [signer.generate_keypair() for signer in signers]
    ec_paths, ec_keys = zip(*(bitcoin_key(directory, i) for i in range(OWNERS)))
    check(len(set(pq_keys)) == len(set(ec_keys)) == OWNERS, 'unique owner keys')
    scripts = [funded_script(pk, ec) for pk, ec in zip(pq_keys, ec_keys)]
    programs = [(b'\x00\x20' + sha(script)).hex() for script in scripts]
    addresses = [a.call('decodescript', program)['address'] for program in programs]
    funding = a.call('sendmany', '', {addr: '0.00200000' for addr in addresses}, wallet=True)
    parent = a.call('generatetoaddress', 1, miner)[0]
    wait_for(lambda: b.call('getbestblockhash') == parent and not b.call('getblockchaininfo')['initialblockdownload'], 'peer funding tip')
    outputs = a.call('getrawtransaction', funding, True, parent)['vout']
    by_script = {v['scriptPubKey']['hex']: v for v in outputs}
    chosen = [by_script[p] for p in programs]
    from decimal import Decimal
    check(all(Decimal(str(v['value'])) * 100_000_000 == FUND_SAT for v in chosen), 'prevout values')
    prevouts = [bytes.fromhex(funding)[::-1] + struct.pack('<I', v['n']) for v in chosen]
    dest = bytes.fromhex(a.call('getaddressinfo', miner, wallet=True)['scriptPubKey'])
    output = struct.pack('<Q', OWNERS * FUND_SAT - FEE_SAT) + field(dest)
    body = compact(OWNERS) + b''.join(p + b'\0' + SEQUENCE for p in prevouts) + b'\x01' + output
    unsigned = VERSION + body + LOCKTIME
    amounts = struct.pack('<Q', FUND_SAT)
    context = b''.join(amounts + field(bytes.fromhex(p)) for p in programs)
    digest = sha(b'Sitoshi/SLR1/regtest\x00' + field(unsigned) + context)
    records = [pk + signer.sign(digest) for pk, signer in zip(pq_keys, signers)]
    check(all(len(pk) == 32 and len(record) == 7888 for pk, record in zip(pq_keys, records)), 'algorithm widths')
    records[0] = HEADER + records[0]
    packet = b''.join(records)
    check(verify_records(algorithm, packet, digest, scripts, ec_keys), 'funded approvals')
    changed_output = struct.pack('<Q', OWNERS * FUND_SAT - FEE_SAT - 1) + field(dest)
    changed_tx = VERSION + body[:-len(output)] + changed_output + LOCKTIME
    changed_digest = sha(b'Sitoshi/SLR1/regtest\x00' + field(changed_tx) + context)
    check(not verify_records(algorithm, packet, changed_digest, scripts, ec_keys), 'changed payout accepted')
    head = VERSION + hash256(b''.join(prevouts)) + hash256(SEQUENCE * OWNERS)
    tail = SEQUENCE + hash256(output) + LOCKTIME + struct.pack('<I', 1)
    auth = [sign_bip143(path, head + p + field(script) + amounts + tail)
            for path, p, script in zip(ec_paths, prevouts, scripts)]
    rows = {}
    raws = {}
    txid = hash256(unsigned)[::-1].hex()
    for mode in ('wide520', 'single81', 'standard80'):
        chunks = [pack_items(record, mode, i) for i, record in enumerate(records)]
        check([b''.join(group) for group in chunks] == records, 'record reconstruction')
        oversize = sum(len(item) > 80 for group in chunks for item in group)
        if mode != 'wide520':
            check(oversize == int(mode == 'single81'), 'boundary control')
        witnesses = [[sig, *group, script] for sig, group, script in zip(auth, chunks, scripts)]
        wire = b''.join(compact(len(wit)) + b''.join(field(item) for item in wit) for wit in witnesses)
        raw = VERSION + b'\x00\x01' + body + wire + LOCKTIME
        raws[mode] = raw.hex()
        core = a.call('decoderawtransaction', raw.hex())
        decision = a.call('testmempoolaccept', [raw.hex()])[0]
        weight = 3 * len(unsigned) + len(raw)
        check(core['txid'] == txid and core['hash'] == hash256(raw)[::-1].hex(), 'transaction identifiers')
        check(core['weight'] == weight and core['vsize'] == (weight + 3) // 4, 'transaction weight')
        rows[mode] = dict(wtxid=core['hash'], tx_bytes=len(raw), weight_wu=weight, vsize=core['vsize'],
                          cargo_items_over_80=oversize, largest_cargo_item=max(len(x) for g in chunks for x in g),
                          allowed=decision['allowed'], reject_reason=decision.get('reject-reason'))
        print(json.dumps({mode: rows[mode]}), flush=True)
    check(len({row['wtxid'] for row in rows.values()}) == 3, 'distinct witness encodings')
    check(rows['standard80']['allowed'], f'80-byte carrier policy {rows}')
    for mode in ('single81', 'wide520'):
        check(not rows[mode]['allowed'] and rows[mode]['reject_reason'] == 'bad-witness-nonstandard', f'{mode} policy {rows}')
    check(txid not in b.call('getrawmempool'), 'peer already has spend')
    check(a.call('sendrawtransaction', raws['standard80']) == txid, 'sender submission')
    wait_for(lambda: txid in b.call('getrawmempool'), 'transaction on peer via P2P')
    check(b.call('getmempoolentry', txid)['wtxid'] == rows['standard80']['wtxid'], 'peer mempool witness id')
    check(b.call('getrawtransaction', txid) == raws['standard80'], 'peer mempool bytes')
    mined = b.call('generatetoaddress', 1, miner)[0]
    wait_for(lambda: a.call('getbestblockhash') == mined, 'mined block on sender')
    decoded = a.call('getrawtransaction', txid, True, mined)
    check(decoded['hex'] == raws['standard80'] and decoded['hash'] == rows['standard80']['wtxid'], 'mined bytes')
    recovered = []
    for i, vin in enumerate(decoded['vin']):
        items = [bytes.fromhex(item) for item in vin['txinwitness']]
        check(len(items) == SLOTS + 2 and items[0] == auth[i] and items[-1] == scripts[i], 'mined witness layout')
        recovered.append(b''.join(items[1:-1]))
    readback = b''.join(recovered)
    check(readback == packet and verify_records(algorithm, readback, digest, scripts, ec_keys), 'mined approval verification')
    network = a.call('getnetworkinfo')
    return dict(status='PASS', bitcoin_core=network['subversion'], relay_fee_btc_per_kvb=network['relayfee'],
                scheme=algorithm, owners=OWNERS, inputs=OWNERS, approval_packet_bytes=len(packet),
                packet_sha256=sha(packet).hex(), signed_digest=digest.hex(), funding_txid=funding,
                stripped_tx_bytes=len(unsigned), fee_sat=FEE_SAT, txid=txid, carriers=rows,
                peer_received_exact_witness=True, peer_mined_block=mined, block_weight_wu=a.call('getblock', mined)['weight'],
                mined_approvals_verified=OWNERS, changed_payout_rejected=True,
                source_sha256=sha(Path(__file__).read_bytes()).hex(),
                scope='Two local standard-policy regtest nodes. ECDSA authorizes the Bitcoin spend. An external verifier checks the SLH-DSA approvals. Each funded script reserves 99 cargo slots.')


def main():
    ports = port_numbers()
    with tempfile.TemporaryDirectory(prefix='sitoshi-slh-relay-') as tmp, contextlib.ExitStack() as stack:
        directory = Path(tmp)
        a = stack.enter_context(Node(directory / 'sender', *ports[:2]))
        b = stack.enter_context(Node(directory / 'peer', *ports[2:]))
        report = experiment(a, b, directory, stack)
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as out:
        json.dump(report, out, sort_keys=True, indent=2)
        out.write('\n')
    os.replace(out.name, DATASET)
    print(json.dumps(dict(dataset=str(DATASET), sha256=sha(DATASET.read_bytes()).hex(), **report)), flush=True)


if __name__ == '__main__':
    main()
