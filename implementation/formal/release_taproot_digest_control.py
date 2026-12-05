"""Bitcoin Core script-path digest control for release review.

Run this file to print the unsigned transactions, spent output, digest messages,
signatures and Core verdicts. The control uses Bitcoin's active Schnorr rule.
The PQ verifier can compare the common transaction fields before applying its
own leaf, algorithm binding and signing rule. No PQ verdict is inferred here.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
from decimal import Decimal

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
V01 = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
V01_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
ARCHIVE = ROOT / 'benchmarks/block_weight_baseline.json'
ARCHIVE_SHA = '987f643aed7391133b86f6c5db81a003420a1f21717343939a290d29926fb924'
FIELD = 2**256 - 2**32 - 977
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798, 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    prefix = sha(tag.encode('ascii'))
    return sha(prefix + prefix + data)


def be32(number):
    return number.to_bytes(32, 'big')


def le(number, size):
    return number.to_bytes(size, 'little')


def item(data):
    require(len(data) < 253, 'fixture exceeds one-byte CompactSize')
    return bytes([len(data)]) + data


def add(left, right):
    if left is None or right is None:
        return right if left is None else left
    x, y = left
    u, v = right
    if x == u and (y + v) % FIELD == 0:
        return None
    numerator, denominator = (3*x*x, 2*y) if left == right else (v-y, u-x)
    slope = numerator * pow(denominator % FIELD, -1, FIELD) % FIELD
    out_x = (slope*slope - x - u) % FIELD
    return out_x, (slope*(x-out_x) - y) % FIELD


def multiply(scalar):
    point, result = G, None
    while scalar:
        if scalar & 1:
            result = add(result, point)
        scalar >>= 1
        point = add(point, point)
    return result


def fixture_sign(message):
    # Public regtest fixture secret 1. G has even y. BIP340 auxiliary data is zero.
    pub = be32(G[0])
    masked = bytes(a ^ b for a, b in zip(be32(1), tagged('BIP0340/aux', bytes(32))))
    nonce = int.from_bytes(tagged('BIP0340/nonce', masked + pub + message), 'big') % ORDER
    require(nonce != 0, 'zero fixture nonce')
    x, y = multiply(nonce)
    if y & 1:
        nonce = ORDER - nonce
    r = be32(x)
    challenge = int.from_bytes(tagged('BIP0340/challenge', r + pub + message), 'big')
    return r + be32((nonce + challenge) % ORDER)


def script_path():
    internal = be32(G[0])
    script = item(internal) + b'\xac'
    leaf = tagged('TapLeaf', b'\xc0' + item(script))
    tweak = int.from_bytes(tagged('TapTweak', internal + leaf), 'big')
    require(tweak < ORDER, 'invalid fixture tweak')
    key = add(G, multiply(tweak))
    require(key is not None, 'invalid output key')
    control = bytes([0xc0 | (key[1] & 1)]) + internal
    return script, leaf, control, b'\x51\x20' + be32(key[0])


def spend(outpoint, script_pubkey, amount, payment, leaf):
    version, locktime, sequence = le(2, 4), le(0, 4), le(0xfffffffd, 4)
    txin = outpoint + b'\x00' + sequence
    txout = le(payment, 8) + item(script_pubkey)
    body = b'\x01' + txin + b'\x01' + txout
    # Epoch 0, SIGHASH_DEFAULT, one script-path input, no annex, no OP_CODESEPARATOR.
    parts = [b'\x00\x00', version, locktime, sha(outpoint), sha(le(amount, 8)),
             sha(item(script_pubkey)), sha(sequence), sha(txout), b'\x02', le(0, 4),
             leaf, b'\x00', le(0xffffffff, 4)]
    preimage = b''.join(parts)
    return body, version + body + locktime, preimage, tagged('TapSighash', preimage)


def signed_wire(body, sig, script, control):
    witness = b'\x03' + item(sig) + item(script) + item(control)
    return (le(2, 4) + b'\x00\x01' + body + witness + le(0, 4)).hex()


def core_control(datadir):
    daemon = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    require(daemon, 'bitcoind executable required')
    cli = os.environ.get('BITCOIN_CLI') or shutil.which('bitcoin-cli') or str(Path(daemon).with_name('bitcoin-cli'))
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    common = ['-regtest', '-datadir=' + str(datadir), '-rpcport=' + str(port)]
    def rpc(*args):
        call = subprocess.run([cli, *common, '-rpcwait', '-rpcwaittimeout=40', *args], capture_output=True, text=True, timeout=90)
        require(call.returncode == 0, 'RPC ' + args[0] + ' failed: ' + call.stderr[-1000:])
        return call.stdout.strip()
    process = subprocess.Popen([daemon, *common, '-listen=0', '-connect=0', '-dnsseed=0', '-disablewallet=1', '-printtoconsole=0', '-mocktime=1700000000'], stdout=subprocess.DEVNULL)
    try:
        info = json.loads(rpc('getnetworkinfo'))
        require(json.loads(rpc('getblockchaininfo'))['chain'] == 'regtest', 'expected private regtest')
        script, leaf, control, spk = script_path()
        desc = json.loads(rpc('getdescriptorinfo', 'raw(' + spk.hex() + ')'))['descriptor']
        addr = json.loads(rpc('deriveaddresses', desc))[0]
        blocks = json.loads(rpc('generatetoaddress', '101', addr))
        block = json.loads(rpc('getblock', blocks[0], '2'), parse_float=Decimal)
        coinbase = block['tx'][0]
        prev = next(v for v in coinbase['vout'] if v['scriptPubKey']['hex'] == spk.hex())
        sats = int(Decimal(prev['value']) * 100000000)
        outpoint = bytes.fromhex(coinbase['txid'])[::-1] + le(prev['n'], 4)
        fixtures = [spend(outpoint, spk, sats, sats - fee, leaf) for fee in (10000, 10001)]
        wrong_amount = spend(outpoint, spk, sats + 1, sats - 10000, leaf)
        require(fixtures[0][1] == wrong_amount[1], 'spent-amount control changed the spending transaction')
        require(len({fixtures[0][3], fixtures[1][3], wrong_amount[3]}) == 3, 'digest controls collapsed')
        signatures = [fixture_sign(row[3]) for row in [*fixtures, wrong_amount]]
        verdicts = {}
        for name, tx, signer, expected in [('A/A', 0, 0, True), ('B/B', 1, 1, True), ('A/B', 0, 1, False), ('B/A', 1, 0, False), ('A/wrong-spent-amount', 0, 2, False)]:
            wire = signed_wire(fixtures[tx][0], signatures[signer], script, control)
            result, = json.loads(rpc('testmempoolaccept', json.dumps([wire])))
            require(result.get('allowed') is expected, name + ' ' + str(result))
            if not expected:
                require('schnorr' in json.dumps(result).lower(), name + ' failed outside the signature check: ' + str(result))
            verdicts[name] = {'allowed': result['allowed'], 'reason': result.get('reject-reason')}
        return {'core': info['subversion'], 'spent_amount_sat': sats, 'spent_script': spk.hex(), 'script': script.hex(), 'control': control.hex(), 'unsigned_transactions': [row[1].hex() for row in fixtures], 'tap_sighash_messages_including_epoch': [row[2].hex() for row in [*fixtures, wrong_amount]], 'digests': [row[3].hex() for row in [*fixtures, wrong_amount]], 'signatures': [sig.hex() for sig in signatures], 'verdicts': verdicts}
    finally:
        if process.poll() is None:
            process.terminate()
            try:
                process.wait(timeout=30)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait()


def render_amendment(temp, install):
    original = DRAFT.read_bytes()
    marker = '// BEGIN release-taproot-digest-control'
    end = '// END release-taproot-digest-control'
    source = original.decode('utf-8')
    require(source.count(marker) == source.count(end) and source.count(marker) <= 1, 'ambiguous archive markers')
    section = '''// BEGIN release-taproot-digest-control
== Transaction-derived signing digests
The Turn 265 C++ self-test measured 3,973 WU for disclosure and 2,658 serialized WU for a reference charged at 3,256 WU. The executable agreed on 11 distinct ML-DSA signature records. The receipt recorded zero independently evaluated full PQ transactions.

The release control spends a mature regtest coinbase through a single Schnorr tapscript leaf. Two transactions send amounts one satoshi apart. Bitcoin Core accepted each transaction with its own signature and rejected both exchanged signatures. It also rejected a signature calculated with the spent amount overstated by one satoshi. The control publishes the unsigned transactions, spent script and amount, digest messages, signatures, and node verdicts for comparison. Independent native PQ replay still needs to derive the specified signing digest from transaction and spent-output data and validate the PQ leaf and key-reference rules.

The Turn 266 CR-R2 replay passed 20 named migration vectors. Across 197 comparisons and 106 reorgs, including two of depth 2,050, its index agreed with replay. Eligibility spans commitment ages 144 through 2,016 inclusive. The Turn 263 wallet fixture admitted the 330-satoshi anchor packages with both tested parent fees. Fee-source protection and replacement of competing children remain open for migration adoption.
// END release-taproot-digest-control'''
    if marker in source:
        start = source.index(marker)
        stop = source.index(end, start) + len(end)
        source = source[:start] + section + source[stop:]
    else:
        source += '\n\n' + section + '\n'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release-digest-', suffix='.typ', delete=False) as stream:
        candidate = Path(stream.name)
        stream.write(source.encode('utf-8'))
    try:
        pdf = temp / 'private.pdf'
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], check=True, timeout=120)
        rendered = pdf.read_bytes()
        require(rendered.startswith(b'%PDF-'), 'private render is missing')
        if install:
            require(DRAFT.read_bytes() == original, 'archival draft changed during the build')
            candidate.chmod(DRAFT.stat().st_mode & 0o777)
            os.replace(candidate, DRAFT)
        return {'draft_sha256': sha(source.encode('utf-8')).hex(), 'private_pdf_sha256': sha(rendered).hex(), 'installed': install}
    finally:
        if candidate.exists():
            candidate.unlink()


def main():
    import sys
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    require(sha(V01.read_bytes()).hex() == V01_SHA, 'public v0.1 checksum mismatch')
    require(sha(ARCHIVE.read_bytes()).hex() == ARCHIVE_SHA, 'block-weight archive differs from the Turn 256 replay input')
    for name in ('migration_destination_binding_z3.py', 'first_use_input_budget_z3.py'):
        path = FORMAL / name
        result = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, text=True, timeout=120)
        require(result.returncode == 0, name + '\n' + (result.stdout + result.stderr)[-1500:])
        print(json.dumps({'formal_replay': name, 'source_sha256': sha(path.read_bytes()).hex(), 'exit_code': result.returncode}), flush=True)
    with tempfile.TemporaryDirectory(prefix='sitoshi-release-digest-') as work:
        temp = Path(work)
        node_dir = temp / 'node'
        node_dir.mkdir()
        print(json.dumps(core_control(node_dir), sort_keys=True), flush=True)
        print(json.dumps(render_amendment(temp, args.update_draft)), flush=True)
    print('PASS Bitcoin Core script-path digest controls, both formal replays and private archive build')


if __name__ == '__main__':
    main()
