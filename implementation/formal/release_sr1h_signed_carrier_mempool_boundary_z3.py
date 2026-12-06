"""Prove and test the ordinary signed-stack carrier boundary on isolated Core 28 regtest."""
import argparse
import hashlib
import json
import os
import shutil
import socket
import subprocess
import sys
import tempfile
from decimal import Decimal
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
V09 = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
CAP = 400000
EDGE = 390940
ENVELOPE = 397425
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': ('2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c', 'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': ('058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb', '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def le(n, size):
    return n.to_bytes(size, 'little')


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + le(n, 2)
    return b'\xfe' + le(n, 4)


def item(data):
    return compact(len(data)) + data


def formal_gate():
    e, n, k = z3.Ints('payload chunks carrier_inputs')
    # Every carrier signs and consumes its ordinary arguments with OP_2DROP/OP_DROP.
    # At most 999 data arguments fit alongside the signature. The smallest stack
    # has at least n - 999*(k-1) chunks regardless of how the bytes are split.
    smallest = n - 999 * (k - 1)
    # Fixed per input: signature 65, control item 34, authorization script 34,
    # stack count >=1 and script length prefix >=1. Discounts are witness-only.
    # At m>=250, CompactSize(m+3) occupies 3 bytes. At m>=437 the script
    # is at least 34+ceil(m/2) = 253 bytes and its prefix occupies 3 bytes.
    extra = z3.If(smallest >= 250, 2*k, 0) + z3.If(smallest >= 437, 2*k, 0)
    floor = 4*(53 + 41*k) + 2 + 135*k + extra + e + n + (n+1)/2
    s = z3.Solver()
    s.set(timeout=20000)
    s.add(k >= 1, n >= k, n <= 999*k, e <= 80*n, e >= EDGE+1, floor <= CAP)
    result = s.check()
    need(result == z3.unsat, f'larger standard carrier: {result}')
    # This second obstruction holds even with a free argument consumer, arbitrary
    # input count, zero base bytes and zero signature bytes. Only item prefixes count.
    s = z3.Solver()
    s.add(n >= 0, 80*n >= ENVELOPE, ENVELOPE+n <= CAP)
    bare = s.check()
    need(bare == z3.unsat, f'R9.15 argument-only bound: {bare}')
    return {'larger_signed_carrier': str(result), 'r915_payload_and_prefixes_only': str(bare)}


P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798, 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
GX = G[0].to_bytes(32, 'big')
DEST = b'\x51\x20' + GX
SEQ = le(0xfffffffd, 4)
VER = le(2, 4)
LOCK = le(0, 4)


def tagged(name, data):
    tag = sha(name.encode('ascii'))
    return sha(tag + tag + data)


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y+v) % P == 0:
        return None
    slope = (3*x*x * pow(2*y, -1, P) if a == b else (v-y) * pow(u-x, -1, P)) % P
    nx = (slope*slope-x-u) % P
    return nx, (slope*(x-nx)-y) % P


def mul_g(scalar):
    result, base = None, G
    while scalar:
        if scalar & 1:
            result = add(result, base)
        base = add(base, base)
        scalar >>= 1
    return result


def sign_fixture(msg):
    # Public regtest fixture secret 1, BIP340 auxiliary string of 32 zero bytes.
    masked = bytes(a ^ b for a, b in zip((1).to_bytes(32, 'big'), tagged('BIP0340/aux', bytes(32))))
    nonce = int.from_bytes(tagged('BIP0340/nonce', masked + GX + msg), 'big') % N
    need(nonce != 0, 'fixture nonce')
    rx, ry = mul_g(nonce)
    r = rx.to_bytes(32, 'big')
    d = int.from_bytes(tagged('BIP0340/challenge', r + GX + msg), 'big') % N
    return r + (((N-nonce if ry & 1 else nonce) + d) % N).to_bytes(32, 'big')


def carrier(m):
    script = b'\x6d'*(m//2) + b'\x75'*(m%2) + b'\x20' + GX + b'\xac'
    leaf = tagged('TapLeaf', b'\xc0' + item(script))
    tweak = int.from_bytes(tagged('TapTweak', GX + leaf), 'big')
    need(tweak < N, 'fixture tweak')
    x, y = add(G, mul_g(tweak))
    return script, leaf, bytes([0xc0 | (y & 1)]) + GX, b'\x51\x20' + x.to_bytes(32, 'big')


def layout(size):
    chunks = (size+79)//80
    pairs, odd = divmod(chunks, 2)
    base, extra = divmod(pairs, 5)
    counts = [2*(base + int(i < extra)) for i in range(5)]
    counts[-1] += odd
    need(max(counts) <= 999 and sum(counts) == chunks, 'fixture partition')
    return tuple(counts)


def signed_tx(size, counts, coins):
    prevouts = b''.join(c[0] for c in coins)
    amounts = b''.join(le(c[1], 8) for c in coins)
    scripts = b''.join(item(c[2][3]) for c in coins)
    ins = compact(len(coins)) + b''.join(c[0] + b'\x00' + SEQ for c in coins)
    output = le(sum(c[1] for c in coins)-150000, 8) + item(DEST)
    body = ins + b'\x01' + output
    common = b'\x00\x00' + VER + LOCK + sha(prevouts) + sha(amounts) + sha(scripts) + sha(SEQ*len(coins)) + sha(output) + b'\x02'
    payload = (bytes(range(256))*((size+255)//256))[:size]
    chunks = [payload[i:i+80] for i in range(0, size, 80)]
    witness = bytearray()
    cursor = 0
    for idx, (m, coin) in enumerate(zip(counts, coins)):
        script, leaf, control, _ = coin[2]
        msg = tagged('TapSighash', common + le(idx, 4) + leaf + b'\x00' + b'\xff'*4)
        witness.extend(compact(m+3) + item(sign_fixture(msg)))
        for chunk in chunks[cursor:cursor+m]:
            witness.extend(item(chunk))
        cursor += m
        witness.extend(item(script) + item(control))
    need(cursor == len(chunks), 'payload coverage')
    stripped = VER + body + LOCK
    raw = VER + b'\x00\x01' + body + witness + LOCK
    return raw, len(raw) + 3*len(stripped)


def core_gate():
    daemon, cli = shutil.which('bitcoind'), shutil.which('bitcoin-cli')
    need(daemon and cli, 'bitcoind and bitcoin-cli required')
    with tempfile.TemporaryDirectory(prefix='sr1h_boundary_') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        opts = [f'-datadir={datadir}', '-regtest', f'-rpcport={port}']
        node = subprocess.Popen([daemon, *opts, '-listen=0', '-discover=0', '-dnsseed=0', '-acceptnonstdtxn=0', '-printtoconsole=0'], stdout=subprocess.DEVNULL)
        def rpc(method, *params):
            args = '\n'.join(str(p) for p in params) + ('\n' if params else '')
            res = subprocess.run([cli, *opts, '-rpcwait', '-rpcwaittimeout=15', '-stdin', method], input=args, text=True, capture_output=True, timeout=30)
            need(res.returncode == 0, f'{method}: {res.stderr[:500]}')
            return json.loads(res.stdout, parse_float=Decimal)
        try:
            info = rpc('getnetworkinfo')
            need(info['version']//10000 == 28, f'Core 28 required, got {info["version"]}')
            sizes = (EDGE, EDGE+1, ENVELOPE)
            groups = {}
            for counts in dict.fromkeys(layout(size) for size in sizes):
                coins = []
                for m in counts:
                    desc = carrier(m)
                    spk = desc[3].hex()
                    block = rpc('generatetodescriptor', 1, 'raw(' + spk + ')')[0]
                    cb = rpc('getblock', block, 2)['tx'][0]
                    matches = [o for o in cb['vout'] if o['scriptPubKey']['hex'] == spk]
                    need(len(matches) == 1, 'coinbase funding output')
                    out = matches[0]
                    prev = bytes.fromhex(cb['txid'])[::-1] + le(out['n'], 4)
                    coins.append((prev, int(out['value']*100000000), desc))
                groups[counts] = coins
            rpc('generatetodescriptor', 101, 'raw(' + DEST.hex() + ')')
            rows = []
            for size in sizes:
                counts = layout(size)
                raw, weight = signed_tx(size, counts, groups[counts])
                decoded = rpc('decoderawtransaction', raw.hex())
                need(decoded['weight'] == weight, 'independent Core weight mismatch')
                verdict = rpc('testmempoolaccept', json.dumps([raw.hex()]))[0]
                allowed = verdict['allowed']
                reason = verdict.get('reject-reason')
                if size == EDGE:
                    need(weight == CAP and allowed, f'constructive boundary failed: {verdict}')
                else:
                    need(weight > CAP and not allowed and reason == 'tx-size', f'weight rejection failed: {verdict}')
                if size == EDGE+1:
                    need(weight == CAP+1, 'one-byte boundary missed')
                rows.append({'payload_bytes': size, 'chunks_per_input': counts, 'weight_wu': weight, 'allowed': allowed, 'reject_reason': reason})
            return info['subversion'], rows
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()


def replays():
    results = {}
    for name, (src, stdout) in REPLAYS.items():
        file = FORMAL / name
        need(sha(file.read_bytes()).hex() == src, f'source drift: {name}')
        p = subprocess.run([sys.executable, str(file)], cwd=ROOT, capture_output=True, timeout=40, check=True)
        actual = sha(p.stdout).hex()
        need(actual == stdout, f'replay output drift: {name}')
        results[name] = {'source_sha256': src, 'stdout_sha256': actual}
    return results


def archive(rows):
    title = 'SR-1H signed carrier boundary on Bitcoin Core 28'
    a, b, r = rows
    section = (f'\n\n== {title}\n\nBitcoin Core 28 admitted a funded transaction carrying {a["payload_bytes"]:,} synthetic payload bytes at exactly {a["weight_wu"]:,} WU in its regtest mempool admission test. Increasing the payload by one byte produced {b["weight_wu"]:,} WU and a weight rejection. Each of the five inputs supplied a valid tapscript signature and ordinary data arguments of up to 80 bytes. The transaction paid one Taproot output. Each depth-zero script consumed its data with pairwise drops and a final single drop when needed.\n\nZ3 excluded any larger payload under the same layout across all input counts and partitions. The {ENVELOPE:,}-byte R9.15 envelope weighed {r["weight_wu"]:,} WU in the signed fixture. Reaching the boundary requires removing at least {ENVELOPE-EDGE:,} payload bytes in this layout. Even before signatures and transaction overhead, the envelope and its ordinary argument length prefixes exceed the relay weight limit. These fixtures test transport and payment authorization. Independent recovery-proof verification and its CPU debit remain open.\n').encode()
    original = DRAFT.read_bytes()
    if title.encode() in original:
        need(original.count(section) == 1, 'existing archive entry differs')
        return 'already recorded'
    candidate = None
    try:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='sr1h_boundary_', suffix='.typ', delete=False) as f:
            candidate = Path(f.name)
            f.write(original + section)
        with tempfile.TemporaryDirectory() as td:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(td)/'check.pdf')], cwd=ROOT, timeout=55, check=True)
        need(DRAFT.read_bytes() == original, 'archival source changed during compile')
        shutil.copymode(DRAFT, candidate)
        os.replace(candidate, DRAFT)
        return 'recorded after private compile'
    finally:
        if candidate is not None:
            candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    need(sha(PUBLIC.read_bytes()).hex() == V09, 'public v0.9 digest mismatch')
    proofs = formal_gate()
    controls = replays()
    version, rows = core_gate()
    entry = archive(rows) if args.archive else 'read-only replay'
    print(json.dumps({'status': 'PASS', 'core': version, 'z3_version': z3.get_version_string(), 'z3': proofs, 'repository_replays': controls, 'mempool': rows, 'signed_payload_ceiling_bytes': EDGE, 'r915_excess_payload_bytes': ENVELOPE-EDGE, 'archive': entry, 'public_v09_sha256': V09, 'vote': 'WORKING', 'scope': 'Default standardness enforced on regtest. Real signatures on synthetic envelope bytes. No recovery verifier, proof timing or deployment claim.'}, sort_keys=True))


if __name__ == '__main__':
    main()
