"""Measure replacement fee headroom for the weight of the frozen 0102 sweep.

Core validates standard P2WSH preimages in this fixture. R5.4 supplies the
owner ceiling and Turn 532 supplies the transaction dimensions. Only the
within-ceiling replacement is submitted for mining. Higher fee probes use
single-transaction testmempoolaccept against the same original transaction.
"""
import base64
import hashlib
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[2]
DEST = ROOT / 'benchmarks/sweep_r54_replacement_relay_headroom.json'
VERIFY = 'python3 implementation/regtest/sweep_r54_replacement_relay_headroom.py'
INPUTS = 13
DEPOSIT = 1_000_000
PAYMENT = 70_000
ORIGINAL = 2_400
CEILING = 4_000
REFERENCE = {'inputs': 13, 'outputs': 2, 'stripped_bytes': 617, 'signed_bytes': 4537, 'weight_wu': 6388}


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def sats(btc):
    exact = Decimal(str(btc)) * 100_000_000
    check(exact == exact.to_integral_value(), 'fractional satoshi in Core receipt')
    return int(exact)


def compact(n):
    if n < 253:
        return bytes([n])
    return b'\xfd' + struct.pack('<H', n)


def field(data):
    return compact(len(data)) + data


def rpc_client(datadir, port):
    def rpc(method, *params, wallet=False):
        token = (datadir / 'regtest/.cookie').read_bytes().strip()
        headers = {'Authorization': 'Basic ' + base64.b64encode(token).decode(), 'Content-Type': 'application/json'}
        body = json.dumps({'id': 1, 'method': method, 'params': params}).encode()
        path = '/wallet/bench' if wallet else '/'
        req = Request(f'http://127.0.0.1:{port}{path}', data=body, headers=headers)
        try:
            with urlopen(req, timeout=60) as response:
                reply = json.load(response, parse_float=Decimal)
        except HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
        if reply.get('error'):
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']
    return rpc


@contextmanager
def node(datadir, rate):
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    check(binary, 'bitcoind must be on PATH or set in BITCOIND')
    args = [binary, '-regtest', f'-datadir={datadir}', f'-rpcport={port}', '-listen=0', '-connect=0', '-dnsseed=0', '-server=1', '-persistmempool=0', '-fallbackfee=0.00002000', '-minrelaytxfee=0.00001000', f'-incrementalrelayfee={rate}']
    rpc = rpc_client(datadir, port)
    with tempfile.TemporaryFile() as log, subprocess.Popen(args, stdout=log, stderr=log) as proc:
        try:
            deadline = time.monotonic() + 60
            while True:
                if proc.poll() is not None:
                    log.seek(0)
                    raise RuntimeError(log.read()[-4000:].decode(errors='replace'))
                try:
                    chain = rpc('getblockchaininfo')['chain']
                    break
                except (FileNotFoundError, URLError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            check(chain == 'regtest', 'unexpected chain')
            yield rpc
        finally:
            if proc.poll() is None:
                try:
                    rpc('stop')
                    proc.wait(timeout=30)
                except Exception:
                    proc.kill()
                    proc.wait()


def witness_input(index, target_bytes):
    preimage = hashlib.sha256(f'sitoshi regtest relay fixture {index}'.encode()).digest()
    prefix = b'\xa8\x20' + hashlib.sha256(preimage).digest() + b'\x88'
    for length in range(76, 256):
        script = prefix + bytes([0x4c, length]) + bytes(length) + b'\x75\x51'
        witness = b'\x02' + field(preimage) + field(script)
        if len(witness) == target_bytes:
            program = b'\x00\x20' + hashlib.sha256(script).digest()
            return program.hex(), witness
    raise ValueError(f'unreachable per-input witness size {target_bytes}')


def fund(rpc):
    rpc('createwallet', 'bench')
    miner = rpc('getnewaddress', '', 'bech32m', wallet=True)
    recipient = rpc('getnewaddress', '', 'bech32', wallet=True)
    rpc('generatetoaddress', 101, miner)
    scripts = [bytes.fromhex(rpc('getaddressinfo', addr, wallet=True)['scriptPubKey']) for addr in (recipient, miner)]
    witness_bytes = REFERENCE['signed_bytes'] - REFERENCE['stripped_bytes'] - 2
    width, extra = divmod(witness_bytes, INPUTS)
    commitments = [witness_input(i, width + int(i < extra)) for i in range(INPUTS)]
    addresses = [rpc('decodescript', program)['address'] for program, _ in commitments]
    check(len(set(addresses)) == INPUTS, 'duplicate deposit program')
    parent = rpc('sendmany', '', dict.fromkeys(addresses, 0.01), wallet=True)
    parent_hex = rpc('gettransaction', parent, wallet=True)['hex']
    rpc('generatetoaddress', 1, miner)
    decoded = rpc('decoderawtransaction', parent_hex)
    indexes = {out['scriptPubKey']['hex']: out['n'] for out in decoded['vout']}
    prevouts = []
    for program, witness in commitments:
        index = indexes[program]
        utxo = rpc('gettxout', parent, index)
        check(utxo['confirmations'] >= 1 and sats(utxo['value']) == DEPOSIT, 'unconfirmed or misvalued fixture output')
        prevouts.append((bytes.fromhex(parent)[::-1] + struct.pack('<I', index), witness))
    return prevouts, scripts, miner, parent_hex


def spend(prevouts, scripts, fee):
    inputs = b''.join(outpoint + b'\x00' + struct.pack('<I', 0xfffffffd) for outpoint, _ in prevouts)
    values = (PAYMENT, len(prevouts) * DEPOSIT - PAYMENT - fee)
    outputs = b''.join(struct.pack('<Q', value) + field(script) for value, script in zip(values, scripts))
    body = compact(len(prevouts)) + inputs + b'\x02' + outputs
    version = struct.pack('<I', 2)
    locktime = bytes(4)
    stripped = version + body + locktime
    full = version + b'\x00\x01' + body + b''.join(w for _, w in prevouts) + locktime
    check(len(stripped) == REFERENCE['stripped_bytes'] and len(full) == REFERENCE['signed_bytes'], 'Turn 532 wire dimensions differ')
    return full.hex()


def measure(rpc, fixture, rate, mine):
    prevouts, scripts, miner, _ = fixture
    net = rpc('getnetworkinfo')
    check(net['version'] // 10000 == 28, 'requires Bitcoin Core 28.x')
    check(sats(net['incrementalfee']) == sats(rate), 'incremental relay configuration differs')
    check(rpc('getrawmempool') == [], 'mempool must start empty')
    tip = rpc('getbestblockhash')
    original = spend(prevouts, scripts, ORIGINAL)
    cap_wire = spend(prevouts, scripts, CEILING)
    decoded = rpc('decoderawtransaction', original)
    check((len(decoded['vin']), len(decoded['vout']), decoded['weight'], decoded['size']) == (INPUTS, 2, REFERENCE['weight_wu'], REFERENCE['signed_bytes']), 'Core decoded different dimensions')
    base_id = rpc('sendrawtransaction', original)
    entry = rpc('getmempoolentry', base_id)
    check(sats(entry['fees']['base']) == ORIGINAL and entry['vsize'] == decoded['vsize'], 'unexpected original mempool fee or size')
    probes = {}

    def accepted(fee):
        if fee not in probes:
            wire = spend(prevouts, scripts, fee)
            reply, = rpc('testmempoolaccept', [wire])
            check(isinstance(reply.get('allowed'), bool), 'Core did not evaluate candidate')
            if reply['allowed']:
                check(sats(reply['fees']['base']) == fee and reply['vsize'] == entry['vsize'], 'candidate fee or size mismatch')
            probes[fee] = {'fee_sat': fee, 'allowed': reply['allowed'], 'txid': reply['txid'], 'reason': reply.get('reject-reason')}
        return probes[fee]['allowed']

    lo, hi = ORIGINAL + 1, 6000
    check(not accepted(lo) and accepted(hi), 'boundary is outside search interval')
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if accepted(mid):
            hi = mid
        else:
            lo = mid
    check(not accepted(hi - 1) and accepted(hi), 'one-satoshi boundary mismatch')
    cap_ok = accepted(CEILING)
    check(cap_ok == (hi <= CEILING), 'cap decision inconsistent with boundary')
    check(rpc('getrawmempool') == [base_id], 'dry-run changed the original mempool')
    row = {'core_version': net['version'], 'starting_tip': tip, 'original_txid': base_id, 'original_fee_sat': ORIGINAL, 'vsize': entry['vsize'], 'weight_wu': decoded['weight'], 'incremental_relay_sat_per_kvb': sats(net['incrementalfee']), 'min_relay_sat_per_kvb': sats(net['relayfee']), 'lowest_accepted_fee_sat': hi, 'required_increment_sat': hi - ORIGINAL, 'cap_minus_required_fee_sat': CEILING - hi, 'accepted_at_owner_ceiling': cap_ok, 'cap_txid': probes[CEILING]['txid'], 'probes': [probes[k] for k in sorted(probes)]}
    if mine:
        check(cap_ok, 'owner ceiling cannot relay on mining profile')
        cap_id = rpc('sendrawtransaction', cap_wire)
        check(cap_id == row['cap_txid'] and rpc('getrawmempool') == [cap_id], 'replacement did not displace original')
        block, = rpc('generatetoaddress', 1, miner)
        mined = rpc('getblock', block, 2)
        stats = rpc('getblockstats', mined['height'], ['totalfee', 'txs'])
        check(stats == {'totalfee': CEILING, 'txs': 2}, 'mined fee differs from owner ceiling')
        check(mined['tx'][1]['hex'] == cap_wire, 'mined replacement bytes differ')
        row['mined'] = {'blockhash': block, 'txid': cap_id, 'fee_sat': stats['totalfee']}
    return row


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-r54-relay-') as tmp:
        datadir = Path(tmp)
        with node(datadir, '0.00001500') as rpc:
            fixture = fund(rpc)
            higher = measure(rpc, fixture, '0.00001500', False)
        with node(datadir, '0.00001000') as rpc:
            lower = measure(rpc, fixture, '0.00001000', True)
    for key in ('starting_tip', 'original_txid', 'cap_txid', 'core_version', 'vsize'):
        check(higher[key] == lower[key], f'unpaired comparison: {key}')
    check(lower['accepted_at_owner_ceiling'] and not higher['accepted_at_owner_ceiling'], 'expected a policy-dependent decision at the cap')
    prevouts, scripts, _, funding = fixture
    report = {'schema': 'sitoshi/r54-replacement-relay-headroom/1', 'verify_cmd': VERIFY, 'reference': {'turn': 532, **REFERENCE}, 'owner_ceiling_sat': CEILING, 'funding_hex': funding, 'original_hex': spend(prevouts, scripts, ORIGINAL), 'at_ceiling_hex': spend(prevouts, scripts, CEILING), 'profiles': [lower, higher], 'scope': 'One unconfirmed original without descendants. Standard P2WSH inputs match the frozen sweep dimensions. Core checks relay and mining. Turn 528 separately checks ML-DSA signer authorization.'}
    DEST.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DEST.parent, delete=False, encoding='utf-8') as out:
        json.dump(report, out, sort_keys=True, indent=2)
        out.write('\n')
        staged = Path(out.name)
    try:
        os.replace(staged, DEST)
    finally:
        staged.unlink(missing_ok=True)
    print(json.dumps({'dataset': DEST.relative_to(ROOT).as_posix(), 'sha256': hashlib.sha256(DEST.read_bytes()).hexdigest(), 'weight_wu': lower['weight_wu'], 'lowest_accepted_fee_sat_by_sat_per_kvb': {str(r['incremental_relay_sat_per_kvb']): r['lowest_accepted_fee_sat'] for r in (lower, higher)}, 'mined_fee_sat': lower['mined']['fee_sat']}))


if __name__ == '__main__':
    main()
