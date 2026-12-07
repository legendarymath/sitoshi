"""Measure G1 first-disclosure capacity on independently signed, private regtest payments.

Core checks the Taproot openings and BIP141 weight. The 0xc2 leaf is a wire
fixture. This program independently checks the PQ signature over the BIP341
script-path payment digest and applies the historical F5/G1 field prices.
"""
import ast
import base64
import hashlib
import http.client
import json
import os
import platform
import shutil
import socket
import subprocess
import tempfile
import time
from contextlib import ExitStack, contextmanager
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
F5 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_f5_merged_covering_literals.py'
DATA = ROOT / 'benchmarks/qruov_g1_first_spend_block_capacity.json'
AES = 'QRUOV-1q31L3-aes'
SHAKE = 'QRUOV-1q31L3-shake'
MAYO = 'MAYO-2'
COUNT = 256
LIMIT = 4_000_000
VALUE = 100_000
VERSION = (2).to_bytes(4, 'little')
ZERO4 = bytes(4)
FINAL = bytes.fromhex('ffffffff')
P = 2**256 - 2**32 - 977
ORDER = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
GX = 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
INTERNAL = bytes.fromhex('50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0')


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def txid(data):
    return sha(sha(data))[::-1].hex()


def tagged(tag, data):
    prefix = sha(tag.encode('ascii'))
    return sha(prefix + prefix + data)


def cs(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    return b'\xfe' + n.to_bytes(4, 'little')


def field(data):
    return cs(len(data)) + data


def output(value, script):
    return value.to_bytes(8, 'little') + field(script)


def even_point(x):
    y = pow((x*x*x + 7) % P, (P + 1)//4, P)
    check(y*y % P == (x*x*x + 7) % P, 'invalid internal point')
    return x, y if y % 2 == 0 else P-y


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    slope = (3*x*x * pow(2*y, -1, P) if x == u else (v-y)*pow(u-x, -1, P)) % P
    z = (slope*slope-x-u) % P
    return z, (slope*(x-z)-y) % P


POWERS = [even_point(GX)]
for _ in range(255):
    POWERS.append(add(POWERS[-1], POWERS[-1]))
NUMS = even_point(int.from_bytes(INTERNAL, 'big'))


def opening(name, pk):
    commitment = tagged('Sitoshi/G1/regtest-key', field(name.encode()) + pk)
    script = b'\x20' + commitment + b'\x75\x51'
    leaf = tagged('TapLeaf', b'\xc2' + field(script))
    tweak = int.from_bytes(tagged('TapTweak', INTERNAL + leaf), 'big')
    check(tweak < ORDER, 'invalid Taproot tweak')
    point = NUMS
    for i in range(tweak.bit_length()):
        if (tweak >> i) & 1:
            point = add(point, POWERS[i])
    x, y = point
    return b'\x51\x20' + x.to_bytes(32, 'big'), script, leaf, bytes([0xc2 | (y & 1)]) + INTERNAL


def serialize(prevout, outputs, witness):
    body = b'\x01' + prevout + b'\x00' + FINAL + cs(len(outputs)) + b''.join(outputs)
    stripped = VERSION + body + ZERO4
    full = VERSION + b'\x00\x01' + body + cs(len(witness)) + b''.join(map(field, witness)) + ZERO4
    return full, stripped, 3*len(stripped) + len(full)


def payment_digest(prevout, spk, leaf, payment):
    # Epoch, SIGHASH_DEFAULT, version, locktime, five BIP341 component hashes,
    # script-path spend type, input index, leaf hash, key version, no codesep.
    msg = (b'\x00\x00' + VERSION + ZERO4 + sha(prevout) + sha(VALUE.to_bytes(8, 'little'))
           + sha(field(spk)) + sha(FINAL) + sha(payment) + b'\x02' + ZERO4 + leaf + b'\x00' + FINAL)
    return tagged('TapSighash', msg)


def first_prices():
    for node in ast.parse(F5.read_text(encoding='utf-8')).body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'FROZEN_FIRST' for t in node.targets):
            table = ast.literal_eval(node.value)
            return {MAYO: int(table[MAYO]), AES: 23802, SHAKE: 28139}
    raise RuntimeError('F5 first-disclosure table missing')


@contextmanager
def private_core():
    exe = shutil.which('bitcoind')
    check(exe is not None, 'bitcoind missing')
    with tempfile.TemporaryDirectory(prefix='sitoshi_g1_capacity_') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        cookie = Path(datadir) / 'regtest/.cookie'
        args = [exe, '-regtest', '-datadir=' + datadir, '-listen=0', '-connect=0', '-dnsseed=0',
                '-discover=0', '-disablewallet', '-persistmempool=0', '-printtoconsole=0', '-rpcport=' + str(port)]
        proc = subprocess.Popen(args, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

        def rpc(method, *params):
            auth = base64.b64encode(cookie.read_bytes().strip()).decode()
            conn = http.client.HTTPConnection('127.0.0.1', port, timeout=90)
            try:
                conn.request('POST', '/', json.dumps({'id': 1, 'method': method, 'params': params}),
                             {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
                reply = json.loads(conn.getresponse().read())
                if reply.get('error'):
                    raise RuntimeError(str(reply['error']))
                return reply['result']
            finally:
                conn.close()

        try:
            for _ in range(150):
                check(proc.poll() is None, 'regtest node exited during startup')
                try:
                    if rpc('getblockchaininfo')['chain'] == 'regtest':
                        break
                except (OSError, ValueError, RuntimeError):
                    pass
                time.sleep(0.1)
            else:
                raise RuntimeError('regtest RPC startup timed out')
            yield rpc
        finally:
            if proc.poll() is None:
                try:
                    rpc('stop')
                except (OSError, ValueError, RuntimeError, http.client.HTTPException):
                    proc.terminate()
                try:
                    proc.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def outpoint(display_id, index):
    return bytes.fromhex(display_id)[::-1] + index.to_bytes(4, 'little')


def run():
    prices = first_prices()
    mine_script = b'\x00\x20' + sha(b'\x51')
    pools = {name: [] for name in prices}
    samples = {}
    with private_core() as rpc, ExitStack() as signers:
        core = rpc('getnetworkinfo')['subversion']
        desc = rpc('getdescriptorinfo', 'raw(' + mine_script.hex() + ')')['descriptor']
        first_block = rpc('generatetodescriptor', 101, desc)[0]
        cb = rpc('getblock', first_block, 2)['tx'][0]
        coin = next(v for v in cb['vout'] if v['scriptPubKey']['hex'] == mine_script.hex())
        keys, outputs, seen = [], [], set()
        for name in prices:
            for _ in range(COUNT):
                signer = signers.enter_context(oqs.Signature(name))
                pk = signer.generate_keypair()
                spk, script, leaf, control = opening(name, pk)
                check(spk not in seen, 'duplicate funded key commitment')
                seen.add(spk)
                keys.append((name, signer, pk, spk, script, leaf, control))
                outputs.append(output(VALUE, spk))
        # The initial regtest coinbase at height one pays exactly 50 BTC.
        check(coin['value'] == 50, 'unexpected funding coin value')
        outputs.append(output(5_000_000_000 - len(keys)*VALUE - 100_000, mine_script))
        fund, stripped, fw = serialize(outpoint(cb['txid'], coin['n']), outputs, [b'\x51'])
        fund_id = txid(stripped)
        parent = rpc('generateblock', desc, [fund.hex()])['hash']
        block = rpc('getblock', parent, 2)
        check(len(block['tx']) == 2 and block['tx'][1]['hash'] == txid(fund) and block['tx'][1]['weight'] == fw, 'funding receipt')
        # Both candidate blocks use the same parent and coinbase script. Count
        # expands from two transactions to 257. Check overhead again after mining.
        overhead = block['weight'] - fw + 4*(len(cs(COUNT+1)) - len(cs(2)))
        for index, (name, signer, pk, spk, script, leaf, control) in enumerate(keys):
            prev = outpoint(fund_id, index)
            # Fresh, fixed-size P2TR destination for wire accounting.
            recipient = spk
            pay = output(VALUE-1000, recipient)
            digest = payment_digest(prev, spk, leaf, pay)
            sig = signer.sign(digest)
            check(signer.verify(digest, sig, pk), 'PQ payment rejected')
            if name not in samples:
                changed = payment_digest(prev, spk, leaf, output(VALUE-1001, recipient))
                check(not signer.verify(changed, sig, pk), 'changed payment accepted')
            raw, bare, wire = serialize(prev, [pay], [sig, pk, script, control])
            fields = len(field(sig)) + len(field(pk))
            charge = wire + max(0, prices[name]-fields)
            row = {'raw': raw, 'txid': txid(bare), 'wtxid': txid(raw), 'wire': wire, 'charged': charge}
            pools[name].append(row)
            samples.setdefault(name, {'public_key_B': len(pk), 'signature_B': len(sig), 'priced_fields_B': fields,
                                      'first_price_WU': prices[name], 'changed_amount_rejected': True})
        signers.close()
        prefixes = {}
        for name, rows in pools.items():
            wire = [0]
            charged = [0]
            for row in rows:
                wire.append(wire[-1]+row['wire'])
                charged.append(charged[-1]+row['charged'])
            prefixes[name] = wire, charged

        def point(a, s):
            m = COUNT-a-s
            counts = {AES: a, SHAKE: s, MAYO: m}
            wire, charged = (overhead + sum(prefixes[name][i][n] for name, n in counts.items()) for i in (0, 1))
            return {'aes': a, 'shake': s, 'mayo2': m, 'wire_WU': wire, 'charged_WU': charged,
                    'fits': max(wire, charged) <= LIMIT}

        boundaries = {}
        for name in (AES, SHAKE):
            sweep = [point(n, 0) if name == AES else point(0, n) for n in range(COUNT+1)]
            last = max(i for i, row in enumerate(sweep) if row['fits'])
            check(last < COUNT and all(row['fits'] == (i <= last) for i, row in enumerate(sweep)), 'non-prefix capacity frontier')
            selected = pools[name][:last] + pools[MAYO][:COUNT-last]
            h = rpc('generateblock', desc, [row['raw'].hex() for row in selected])['hash']
            mined = rpc('getblock', h, 2)
            check(mined['previousblockhash'] == parent and mined['weight'] == sweep[last]['wire_WU'], 'Core boundary weight mismatch')
            check(len(mined['tx']) == COUNT+1, 'unexpected transaction count')
            for tx, row in zip(mined['tx'][1:], selected):
                check((tx['txid'], tx['hash'], tx['weight']) == (row['txid'], row['wtxid'], row['wire']), 'mined payment mismatch')
            boundaries[name] = {'last_fit': sweep[last], 'first_over': sweep[last+1], 'block_hash': h,
                                'core_weight_WU': mined['weight'], 'verified_mined_wtxids': len(selected),
                                'last_fit_wire_alone': max(i for i, row in enumerate(sweep) if row['wire_WU'] <= LIMIT)}
            # Return this disposable node to the identical funding UTXO set.
            rpc('invalidateblock', h)
            check(rpc('getbestblockhash') == parent, 'private fork reset failed')
        mixed = [point(148-s, s) for s in range(149)]
        return {'status': 'PASS', 'core': core, 'liboqs': oqs.oqs_version(), 'host': platform.machine(),
                'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'f5_source_sha256': sha(F5.read_bytes()).hex(),
                'g1_price_receipt': 'T2349 / 78ce7ca3e88d365217413937f82004f35a6574ce4778e44f025dd4fa971124d2',
                'funding_block': parent, 'signed_independent_candidates': len(keys), 'payments_per_block': COUNT,
                'limit_WU': LIMIT, 'block_overhead_WU': overhead, 'samples': samples, 'boundaries': boundaries,
                'q31_148_mayo2_108_splits': mixed, 'feasible_148_splits': sum(row['fits'] for row in mixed),
                'scope': 'Two private forks. One distinct first-disclosed key per input. Each one-input payment returns change-free value to its own funding script. Core validates the future-leaf commitment and wire weight. The benchmark validates PQ authorization and replaces the two framed field lengths with their candidate floor when larger. No claim of activated consensus, standard relay, timing-veto closure, or reproduction of the T2331 portfolio.'}


if __name__ == '__main__':
    result = run()
    DATA.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATA.parent, delete=False) as f:
        tmp = Path(f.name)
        json.dump(result, f, indent=2, sort_keys=True)
        f.write('\n')
    try:
        check(json.loads(tmp.read_text(encoding='utf-8')) == result, 'dataset readback failed')
        os.replace(tmp, DATA)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATA.relative_to(ROOT)), 'boundaries': result['boundaries'],
                      'feasible_148_splits': result['feasible_148_splits']}, sort_keys=True))
