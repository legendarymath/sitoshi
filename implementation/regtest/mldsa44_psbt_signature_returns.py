'''Measure full PSBT replies and indexed signature replies against the same enrollment-bearing request.'''
import base64
import contextlib
import hashlib
import io
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
import urllib.error
import urllib.request
from decimal import Decimal
from pathlib import Path

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'mldsa44_psbt_signature_returns.json'
MAGIC = b'psbt\xff'
RETURN = b'SSR\x01'
# BIP174 proprietary key type, compact identifier length, identifier, subtype.
PROP = b'\xfc\x07sitoshi'
PUB, REF, SIG = (PROP + bytes([i]) for i in (1, 2, 3))
FINAL_WITNESS = b'\x08'
ALGORITHM = 'ML-DSA-44'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def compact(value):
    if value < 253:
        return bytes([value])
    for tag, width in ((253, 2), (254, 4), (255, 8)):
        if value < 1 << (8 * width):
            return bytes([tag]) + value.to_bytes(width, 'little')
    raise ValueError('integer outside CompactSize')


def take(stream, size):
    data = stream.read(size)
    require(len(data) == size, 'truncated field')
    return data


def integer(stream):
    tag = take(stream, 1)[0]
    if tag < 253:
        return tag
    raw = take(stream, {253: 2, 254: 4, 255: 8}[tag])
    value = int.from_bytes(raw, 'little')
    require(compact(value) == bytes([tag]) + raw, 'nonminimal length')
    return value


def field(data):
    return compact(len(data)) + data


def read_field(stream, limit):
    size = integer(stream)
    require(size <= limit, 'field outside fixture bound')
    return take(stream, size)


def unpack_psbt(raw, n):
    stream = io.BytesIO(raw)
    require(take(stream, len(MAGIC)) == MAGIC, 'PSBT magic')
    maps = []
    for _ in range(n + 2):  # global, n inputs, one payment output
        current = {}
        while True:
            key = read_field(stream, 1_000_000)
            if not key:
                break
            require(key not in current, 'duplicate PSBT field')
            current[key] = read_field(stream, 1_000_000)
        maps.append(current)
    require(stream.read() == b'', 'extra PSBT maps')
    return maps


def pack_psbt(maps):
    return MAGIC + b''.join(b''.join(field(k) + field(v) for k, v in sorted(m.items())) + b'\x00' for m in maps)


def b64(raw):
    return base64.b64encode(raw).decode('ascii')


def un64(text):
    return base64.b64decode(text, validate=True)


@contextlib.contextmanager
def regtest():
    exe = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    require(exe, 'bitcoind executable required')
    with tempfile.TemporaryDirectory(prefix='sitoshi-signer-returns-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        proc = subprocess.Popen(
            [
                exe, '-regtest', '-server=1', '-listen=0', '-connect=0',
                '-discover=0', '-printtoconsole=0',
                # The fresh chain has no fee history for the funding transaction.
                '-fallbackfee=0.0002',
                f'-datadir={directory}', f'-rpcport={port}',
            ],
            stdout=subprocess.DEVNULL,
        )
        cookie = Path(directory) / 'regtest' / '.cookie'

        def rpc(method, *params, wallet=None):
            url = f'http://127.0.0.1:{port}/' + (f'wallet/{wallet}' if wallet else '')
            body = json.dumps({'jsonrpc': '1.0', 'id': 'returns', 'method': method, 'params': params}).encode()
            req = urllib.request.Request(url, data=body, headers={'Authorization': 'Basic ' + b64(cookie.read_bytes().strip()), 'Content-Type': 'application/json'})
            try:
                with urllib.request.urlopen(req, timeout=60) as response:
                    answer = json.load(response)
            except urllib.error.HTTPError as exc:
                raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
            if answer.get('error'):
                raise RuntimeError(f'{method}: {answer["error"]}')
            return answer['result']

        try:
            deadline = time.monotonic() + 60
            while True:
                require(proc.poll() is None, 'regtest daemon exited during startup')
                try:
                    rpc('getblockchaininfo')
                    break
                except (OSError, RuntimeError):
                    if time.monotonic() > deadline:
                        raise
                    time.sleep(0.2)
            yield rpc
        finally:
            if proc.poll() is None:
                try:
                    rpc('stop')
                except (OSError, RuntimeError):
                    proc.terminate()
                try:
                    proc.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def funding(rpc):
    for name in ('miner', 'alice', 'bob'):
        rpc('createwallet', name)
    miner = rpc('getnewaddress', wallet='miner')
    rpc('generatetoaddress', 101, miner)
    addresses = [rpc('getnewaddress', '', 'bech32', wallet=('alice', 'bob')[i % 2]) for i in range(16)]
    txid = rpc('sendmany', '', {a: '0.01000000' for a in addresses}, wallet='miner')
    block = rpc('generatetoaddress', 1, miner)[0]
    tx = rpc('getrawtransaction', txid, True, block)
    by_address = {o['scriptPubKey'].get('address'): o for o in tx['vout']}
    outputs = [by_address[a] for a in addresses]
    require(all(Decimal(str(o['value'])) == Decimal('0.01') for o in outputs), 'funding amounts')
    coins = [{'txid': txid, 'vout': o['n']} for o in outputs]
    scripts = [bytes.fromhex(o['scriptPubKey']['hex']) for o in outputs]
    return coins, scripts, miner


def request(rpc, coins, scripts, destination, key_ids, public):
    n = len(key_ids)
    amount = format(Decimal(n * 1_000_000 - 5000) / 100_000_000, '.8f')
    unsigned = rpc('createpsbt', coins[:n], [{destination: amount}])
    maps = unpack_psbt(un64(rpc('utxoupdatepsbt', unsigned)), n)
    for index in sorted(set(key_ids)):
        maps[0][PUB + compact(index)] = public[index]
    for i, index in enumerate(key_ids):
        expected = (1_000_000).to_bytes(8, 'little') + field(scripts[i])
        require(maps[i + 1].get(b'\x01') == expected, 'witness UTXO differs from mined funding output')
        maps[i + 1][REF] = compact(index)
    return pack_psbt(maps)


def message(base_id, i):
    return hashlib.sha256(b'Sitoshi/PSBT-return/payment/v1\x00' + base_id + compact(i)).digest()


def make_packet(base_id, records):
    return RETURN + base_id + compact(len(records)) + b''.join(compact(i) + field(w) + field(s) for i, w, s in records)


def parse_packet(packet, base_id, expected):
    stream = io.BytesIO(packet)
    require(take(stream, 4) == RETURN and take(stream, 32) == base_id, 'wrong request')
    require(integer(stream) == len(expected), 'wrong contribution count')
    records = []
    for i in expected:
        require(integer(stream) == i, 'unexpected input index')
        witness = read_field(stream, 512)
        sig = read_field(stream, 2420)
        require(bool(witness) and len(sig) == 2420, 'invalid contribution size')
        records.append((i, witness, sig))
    require(stream.read() == b'', 'trailing reply data')
    return records


def assemble(raw, n, replies, verifier):
    maps = unpack_psbt(raw, n)
    base_id = hashlib.sha256(raw).digest()
    seen = set()
    for owner, packet in replies:
        require(owner in (0, 1) and owner not in seen, 'duplicate or unknown signer')
        seen.add(owner)
        for i, witness, signature in parse_packet(packet, base_id, range(owner, n, 2)):
            inp = maps[i + 1]
            public = maps[0][PUB + inp[REF]]
            require(verifier.verify(message(base_id, i), signature, public), 'payment authorization failed')
            inp[FINAL_WITNESS] = witness
            inp[SIG] = signature
    require(seen == {0, 1}, 'missing signer')
    return maps


def negative(run, reason):
    try:
        run()
    except ValueError as exc:
        require(str(exc) == reason, f'expected {reason}, received {exc}')
    else:
        raise ValueError(f'accepted negative control: {reason}')


def finalize(rpc, psbt):
    result = rpc('finalizepsbt', psbt)
    require(result['complete'], 'Core could not finalize payment')
    return result['hex']


def measure(rpc, raw, key_ids, signers, verifier):
    n = len(key_ids)
    base_id = hashlib.sha256(raw).digest()
    full = []
    replies = []
    original = {}
    for owner, wallet in enumerate(('alice', 'bob')):
        result = rpc('walletprocesspsbt', b64(raw), True, 'ALL', False, wallet=wallet)
        partial = unpack_psbt(un64(result['psbt']), n)
        expected = list(range(owner, n, 2))
        require([i for i in range(n) if FINAL_WITNESS in partial[i + 1]] == expected, 'wallet signed unexpected inputs')
        records = []
        for i in expected:
            witness = partial[i + 1][FINAL_WITNESS]
            sig = signers[key_ids[i]].sign(message(base_id, i))
            partial[i + 1][SIG] = sig
            records.append((i, witness, sig))
            original[i] = (witness, sig)
        full.append(pack_psbt(partial))
        replies.append((owner, make_packet(base_id, records)))

    reference = finalize(rpc, rpc('combinepsbt', [b64(item) for item in full]))
    for owner, partial in enumerate(full):
        reread = unpack_psbt(partial, n)
        for i in range(owner, n, 2):
            require((reread[i + 1][FINAL_WITNESS], reread[i + 1][SIG]) == original[i], 'full reply lost contribution')
    merged = assemble(raw, n, replies, verifier)
    reverse = assemble(raw, n, replies[::-1], verifier)
    require(merged == reverse, 'result depends on reply order')
    for i in range(n):
        require((merged[i + 1][FINAL_WITNESS], merged[i + 1][SIG]) == original[i], 'indexed reply changed contribution')
    final = finalize(rpc, b64(pack_psbt(merged)))
    require(final == reference, 'final transaction differs from full PSBT control')
    admission = rpc('testmempoolaccept', [final])[0]
    require(admission['allowed'], f'Core rejected final payment: {admission}')

    def reject(altered, reason):
        negative(lambda: assemble(raw, n, altered, verifier), reason)

    reject(replies[:1], 'missing signer')
    reject([replies[0], replies[0]], 'duplicate or unknown signer')
    first = replies[0][1]
    wrong_request = first[:4] + bytes([first[4] ^ 1]) + first[5:]
    reject([(0, wrong_request), replies[1]], 'wrong request')
    # A genuine authorization for another input gives a well-formed negative control.
    wrong_sig = [(i, original[i][0], original[1][1] if i == 0 else original[i][1]) for i in range(0, n, 2)]
    reject([(0, make_packet(base_id, wrong_sig)), replies[1]], 'payment authorization failed')
    full_sizes = list(map(len, full))
    indexed_sizes = [len(p) for _, p in replies]
    sent = 2 * len(raw)
    return {'inputs': n, 'request_sha256': base_id.hex(), 'bitcoin_wtxid': admission['wtxid'], 'request_each_B': len(raw), 'outbound_requests_B': sent, 'full_replies_B': full_sizes, 'indexed_replies_B': indexed_sizes, 'full_round_trip_B': sent + sum(full_sizes), 'indexed_round_trip_B': sent + sum(indexed_sizes), 'round_trip_saving_B': sum(full_sizes) - sum(indexed_sizes), 'ml_dsa_authorizations_verified': n, 'merge_orders_checked': 2, 'negative_controls_passed': 4}


def main():
    rows = []
    with regtest() as rpc, contextlib.ExitStack() as stack:
        core = rpc('getnetworkinfo')['subversion']
        coins, scripts, destination = funding(rpc)
        signers = [stack.enter_context(oqs.Signature(ALGORITHM)) for _ in coins]
        public = [s.generate_keypair() for s in signers]
        verifier = stack.enter_context(oqs.Signature(ALGORITHM))
        for n in (2, 8, 16):
            for label, indexes in [('shared', [0] * n), ('alternating', [i % 2 for i in range(n)]), ('distinct', list(range(n)))]:
                raw = request(rpc, coins, scripts, destination, indexes, public)
                row = measure(rpc, raw, indexes, signers, verifier)
                rows.append(dict(row, enrollment=label, enrolled_keys=len(set(indexes))))
    dataset = {'schema': 'sitoshi-psbt-signature-returns/1', 'status': 'passed', 'core': core, 'algorithm': ALGORITHM, 'rows': rows, 'scope': 'Binary application payloads. Each signer receives one identical PSBT with mined witness UTXOs and a request-scoped enrollment table. Both reply formats reuse the exact same signatures. Full replies preserve the fields returned by walletprocesspsbt plus the local PQ signatures. Indexed replies require the coordinator to retain the exact request and input assignment. Core checks native P2WPKH spends. liboqs checks a fixture authorization bound to the full request and input index. Alternative spends are tested independently against the same unspent coins. No PQ consensus enforcement, network framing, or R6.5 timing is measured.'}
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATA.parent, prefix=DATA.stem + '-', suffix='.tmp', delete=False, encoding='utf-8') as output:
        temp = Path(output.name)
        try:
            json.dump(dataset, output, indent=2, sort_keys=True)
            output.write('\n')
            output.flush()
            os.fsync(output.fileno())
        except BaseException:
            output.close()
            temp.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(temp.read_text(encoding='utf-8')) == dataset, 'dataset round trip')
        os.replace(temp, DATA)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'status': 'passed', 'dataset': str(DATA.relative_to(ROOT)), 'core': core, 'rows': [{k: row[k] for k in ('inputs', 'enrollment', 'full_round_trip_B', 'indexed_round_trip_B', 'round_trip_saving_B')} for row in rows]}))


if __name__ == '__main__':
    main()
