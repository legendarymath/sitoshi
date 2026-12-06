"""Seed-only ML-DSA-44 address recognition on a disposable Bitcoin Core chain.

The fixture KDF is HMAC-SHA256(root, domain || branch_u8 || index_be32).
The regtest P2WSH leaf checks a 32-byte hash preimage derived from the PQ
public key. This lets stock Core fund and spend an identifiable output. It
is a test carrier, not a PQ authorization rule. Only public fixture seeds
are used. The native helper's deterministic RNG exists only in its process.
"""
import base64
import hashlib
import hmac
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from urllib.error import HTTPError, URLError
from urllib.request import Request, build_opener, ProxyHandler


NATIVE = r'''
#include <oqs/oqs.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint8_t seed[32];
static unsigned draws;

static void fixture_entropy(uint8_t *out, size_t length) {
    if (length != sizeof seed || draws != 0) {
        fputs("unexpected ML-DSA keygen entropy request\n", stderr);
        exit(2);
    }
    ++draws;
    memcpy(out, seed, length);
}

int main(void) {
    OQS_init();
    OQS_SIG *alg = OQS_SIG_new("ML-DSA-44");
    if (!alg || alg->length_public_key != 1312) return 3;
    uint8_t *pk = malloc(alg->length_public_key);
    uint8_t *sk = malloc(alg->length_secret_key);
    if (!pk || !sk) return 4;
    fprintf(stderr, "%s\n", OQS_version());
    OQS_randombytes_custom_algorithm(fixture_entropy);
    for (;;) {
        size_t n = fread(seed, 1, sizeof seed, stdin);
        if (!n && feof(stdin)) break;
        if (n != sizeof seed) return 5;
        draws = 0;
        if (OQS_SIG_keypair(alg, pk, sk) != OQS_SUCCESS || draws != 1) return 6;
        if (fwrite(pk, 1, alg->length_public_key, stdout) != alg->length_public_key) return 7;
    }
    OQS_MEM_cleanse(seed, sizeof seed);
    OQS_MEM_secure_free(sk, alg->length_secret_key);
    free(pk);
    OQS_SIG_free(alg);
    OQS_destroy();
    return fflush(stdout) == 0 ? 0 : 8;
}
'''


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def build_helper(directory):
    import shlex
    source = directory / 'fixture_keygen.c'
    binary = directory / 'fixture_keygen'
    source.write_text(NATIVE)
    flags = ['-loqs']
    if shutil.which('pkg-config'):
        pkg = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'], capture_output=True, text=True)
        if pkg.returncode == 0:
            flags = shlex.split(pkg.stdout)
    subprocess.run(['cc', '-std=c11', '-O2', str(source), '-o', str(binary), *flags, '-pthread'], check=True)
    return binary


def derive(binary, root, coords):
    coords = list(coords)
    domain = b'Sitoshi/discovery/regtest-fixture/v1\x00'
    seeds = b''.join(hmac.digest(root, domain + struct.pack('>BI', *coord), 'sha256') for coord in coords)
    result = subprocess.run([str(binary)], input=seeds, capture_output=True, timeout=30)
    check(result.returncode == 0, 'native keygen: ' + result.stderr.decode(errors='replace'))
    check(len(result.stdout) == len(coords) * 1312, 'truncated native public keys')
    entries = {}
    for i, coord in enumerate(coords):
        preimage = sha(result.stdout[1312*i:1312*(i+1)])
        leaf = b'\xa8\x20' + sha(preimage) + b'\x87'
        script = (b'\x00\x20' + sha(leaf)).hex()
        check(script not in entries, 'duplicate derived script')
        entries[script] = (coord, preimage, leaf)
    return entries, result.stderr.decode().strip()


class Core:
    def __init__(self, directory):
        self.directory = directory
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        self.url = f'http://127.0.0.1:{port}/'
        self.http = build_opener(ProxyHandler({}))
        self.process = subprocess.Popen(['bitcoind', '-regtest', '-server=1', '-listen=0', '-connect=0',
            '-discover=0', '-dnsseed=0', '-disablewallet=1', '-printtoconsole=0',
            '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={port}', f'-datadir={directory}'])

    def call(self, method, *params):
        cookie = (self.directory / 'regtest' / '.cookie').read_bytes().strip()
        request = Request(self.url, json.dumps({'jsonrpc': '1.0', 'id': 'survey', 'method': method, 'params': params}).encode(),
                          {'Content-Type': 'application/json', 'Authorization': 'Basic ' + base64.b64encode(cookie).decode()})
        try:
            with self.http.open(request, timeout=45) as response:
                result = json.load(response)
        except HTTPError as err:
            raise RuntimeError(f'{method}: {err.read().decode()}') from err
        check(result['error'] is None, f'{method}: {result["error"]}')
        return result['result']

    def ready(self):
        deadline = time.monotonic() + 25
        while time.monotonic() < deadline:
            check(self.process.poll() is None, 'private bitcoind exited at startup')
            try:
                if self.call('getblockchaininfo')['chain'] == 'regtest':
                    return
            except (OSError, URLError, RuntimeError):
                time.sleep(0.1)
        raise RuntimeError('private regtest RPC startup timed out')

    def close(self):
        if self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=12)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def redeem_coinbase(core, outpoint, preimage, leaf):
    txid, vout = outpoint
    prevout = bytes.fromhex(txid)[::-1] + struct.pack('<I', vout)
    # One zero-value OP_RETURN and one spendable OP_TRUE P2WSH change output.
    # All fixture funding is in the first subsidy interval. Pay a 1,000 sat fee.
    utxo = core.call('gettxout', txid, vout)
    check(utxo is not None and utxo['coinbase'] and utxo['value'] == 50, 'unexpected fixture coinbase')
    change = b'\x00\x20' + sha(b'\x51')
    outputs = b'\x02' + struct.pack('<Q', 0) + b'\x01\x6a' + struct.pack('<Q', 5_000_000_000 - 1000) + bytes([len(change)]) + change
    witness = b'\x02\x20' + preimage + bytes([len(leaf)]) + leaf
    raw = b'\x02\x00\x00\x00\x00\x01\x01' + prevout + b'\x00\xff\xff\xff\xff' + outputs + witness + bytes(4)
    return core.call('sendrawtransaction', raw.hex())


def discover(core, entries, history, tip):
    coords = {script: row[0] for script, row in entries.items()}
    descriptors = [f'raw({script})' for script in coords]
    scan = core.call('scantxoutset', 'start', descriptors)
    check(scan['success'] and scan['bestblock'] == tip, 'UTXO scan incomplete or tip changed')
    live = {(item['txid'], item['vout']): coords[item['scriptPubKey']] for item in scan['unspents']}
    prior = {outpoint: coords[script] for outpoint, script in history if script in coords}
    return prior, live


def gap_scan(hits, limit, gap=20):
    recognized = set()
    for branch in (0, 1):
        unused = 0
        for index in range(limit + 1):
            coord = (branch, index)
            if coord in hits:
                recognized.add(coord)
                unused = 0
            else:
                unused += 1
                if unused == gap:
                    break
    return recognized


def run(binary, core):
    root = sha(b'Sitoshi public seed-only discovery fixture 1')
    funding = [(0, 41), (1, 31), (0, 3), (1, 45), (0, 24), (0, 0), (1, 8), (0, 48)]
    enrolled, library = derive(binary, root, funding)
    expected = {}
    for script, (coord, preimage, leaf) in enrolled.items():
        blockhash, = core.call('generatetodescriptor', 1, f'raw({script})')
        coinbase = core.call('getblock', blockhash, 2)['tx'][0]
        match, = [v for v in coinbase['vout'] if v['scriptPubKey']['hex'] == script]
        outpoint = (coinbase['txid'], match['n'])
        expected[outpoint] = coord
        if coord == (0, 3):
            spent = outpoint, preimage, leaf
    core.call('generatetodescriptor', 100, 'raw(51)')
    spend = redeem_coinbase(core, *spent)
    tip, = core.call('generatetodescriptor', 1, 'raw(51)')
    check(spend in core.call('getblock', tip)['tx'], 'fixture spend missing from block')
    check(core.call('gettxout', *spent[0]) is None, 'fixture coinbase still live')
    del enrolled
    height = core.call('getblockcount')
    history = []
    for h in range(height + 1):
        block = core.call('getblock', core.call('getblockhash', h), 2)
        for tx in block['tx']:
            history.extend(((tx['txid'], v['n']), v['scriptPubKey']['hex']) for v in tx['vout'])
    receipts = []
    for label, seed, limit in [('bound47', root, 47), ('bound48', root, 48), ('wrong_seed', sha(root), 48)]:
        # Each trial runs keygen in a new process given only the derived child seeds.
        coords = [(b, i) for b in (0, 1) for i in range(limit + 1)]
        entries, version = derive(binary, seed, coords)
        check(version == library, 'liboqs version changed')
        prior, live = discover(core, entries, history, tip)
        wanted = {op: c for op, c in expected.items() if seed == root and c[1] <= limit}
        check(prior == wanted, 'historical outpoint or path mismatch: ' + label)
        check(live == {op: c for op, c in wanted.items() if op != spent[0]}, 'live outpoint or path mismatch: ' + label)
        historical_gap = gap_scan(set(prior.values()), limit)
        live_gap = gap_scan(set(live.values()), limit)
        if seed == root:
            check(historical_gap == {(0, 0), (0, 3), (1, 8)}, 'historical gap boundary')
            check(live_gap == {(0, 0), (1, 8)}, 'live gap boundary')
        receipts.append({'trial': label, 'inclusive_max_index': limit, 'derived_keys': len(coords),
            'history_paths': sorted(prior.values()), 'utxo_paths': sorted(live.values()),
            'history_gap20_paths': sorted(historical_gap), 'utxo_gap20_paths': sorted(live_gap)})
    check(core.call('getbestblockhash') == tip, 'history scan crossed a tip change')
    print(json.dumps({'status': 'PASS', 'liboqs': library, 'core_version': core.call('getnetworkinfo')['subversion'],
        'height': height, 'tip': tip, 'spent_path': [0, 3], 'trials': receipts,
        'scope': 'Two known branches, private regtest, bounded indices, fixture HMAC derivation and P2WSH recognition carrier. No device or PQ consensus validation.'}, sort_keys=True))


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-ml44-discovery-') as name:
        directory = Path(name)
        binary = build_helper(directory)
        data = directory / 'chain'
        data.mkdir(mode=0o700)
        core = Core(data)
        try:
            core.ready()
            run(binary, core)
        finally:
            core.close()


if __name__ == '__main__':
    main()
