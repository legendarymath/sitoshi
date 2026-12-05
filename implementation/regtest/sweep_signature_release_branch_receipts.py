"""Measure which wallet receipt identifies an ML-DSA release across a Core reorg.

Core validates a P2WSH carrier and its witness commitment. liboqs validates
ML-DSA over the stripped spend and its authenticated funding amount/script.
This fixture exercises release identification, independently of R5 encoding.
"""
import base64
import hashlib
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'sweep_signature_release_branch_receipts.json'
ALGORITHM = 'ML-DSA-44'
VALUE = 1_000_000
SIG_BYTES = 2420
CHUNK = 64
DOMAIN = b'Sitoshi/regtest/release-receipt/v1\x00'


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def wire_id(data):
    return sha(sha(data))[::-1].hex()


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    raise ValueError('fixture length exceeds uint16')


def field(data):
    return compact(len(data)) + data


def signature_message(base, program):
    return sha(DOMAIN + VALUE.to_bytes(8, 'little') + field(program) + field(base))


def witness_script(pubkey):
    count = (SIG_BYTES + CHUNK - 1) // CHUNK
    # Commit the fixture key in the funding output and consume the carrier items.
    return b'\x20' + sha(pubkey) + b'\x75' + b'\x6d' * (count // 2) + b'\x75' * (count % 2) + b'\x51'


def attach(base, signature, script):
    require(len(signature) == SIG_BYTES, 'unexpected ML-DSA-44 signature width')
    stack = [signature[i:i + CHUNK] for i in range(0, len(signature), CHUNK)] + [script]
    return base[:4] + b'\x00\x01' + base[4:-4] + compact(len(stack)) + b''.join(map(field, stack)) + base[-4:]


class Core:
    def __init__(self, directory):
        self.directory = directory
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        self.url = f'http://127.0.0.1:{port}'
        binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
        if not binary:
            raise RuntimeError('Set BITCOIND to the RunPod Bitcoin Core executable')
        self.process = subprocess.Popen([binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0', '-fallbackfee=0.00002000', f'-datadir={directory}', f'-rpcport={port}'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    def rpc(self, method, *args, wallet=False):
        cookie = (self.directory / 'regtest' / '.cookie').read_bytes().strip()
        body = json.dumps({'jsonrpc': '1.0', 'id': 'receipt', 'method': method, 'params': list(args)}).encode()
        req = Request(self.url + ('/wallet/receipt' if wallet else '/'), data=body, headers={'Authorization': 'Basic ' + base64.b64encode(cookie).decode(), 'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=90) as response:
                result = json.load(response, parse_float=Decimal)
        except HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode(errors="replace")}') from exc
        if result['error']:
            raise RuntimeError(f'{method}: {result["error"]}')
        return result['result']

    def ready(self):
        deadline = time.monotonic() + 45
        while time.monotonic() < deadline:
            if self.process.poll() is not None:
                break
            try:
                if self.rpc('getblockchaininfo')['chain'] == 'regtest':
                    return
            except (FileNotFoundError, RuntimeError, URLError, OSError):
                time.sleep(0.15)
        log = self.directory / 'regtest' / 'debug.log'
        raise RuntimeError(log.read_text(errors='replace')[-2000:] if log.exists() else 'Core startup failed')

    def close(self):
        if self.process.poll() is None:
            try:
                self.rpc('stop')
            except (OSError, RuntimeError):
                self.process.terminate()
            try:
                self.process.wait(timeout=30)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def mined_receipt(core, miner, tip, funding, vout, base, raw, pubkey, program, fee, verifier):
    txid, wtxid = wire_id(base), wire_id(raw)
    block = core.rpc('generateblock', miner, [raw.hex()])['hash']
    info = core.rpc('getblock', block, 2)
    require(info['previousblockhash'] == tip and len(info['tx']) == 2, 'unexpected branch or extra transaction')
    tx = info['tx'][1]
    require((tx['txid'], tx['hash']) == (txid, wtxid), 'Core IDs differ from signed bytes')
    retrieved = bytes.fromhex(core.rpc('getrawtransaction', txid, False, block))
    require(retrieved == raw, 'block lookup returned a different release')
    inp, = tx['vin']
    require((inp['txid'], inp['vout']) == (funding, vout), 'different funding outpoint')
    stack = [bytes.fromhex(item) for item in inp['txinwitness']]
    sig = b''.join(stack[:-1])
    require(stack[-1] == witness_script(pubkey) and b'\x00\x20' + sha(stack[-1]) == program, 'funding commitment mismatch')
    require(attach(base, sig, stack[-1]) == retrieved, 'unexpected witness framing')
    require(verifier.verify(signature_message(base, program), sig, pubkey), 'mined ML-DSA release failed liboqs verification')
    proof = core.rpc('gettxoutproof', [txid], block)
    require(core.rpc('verifytxoutproof', proof) == [txid], 'active-chain inclusion proof failed')
    paid = core.rpc('getblockstats', block, ['totalfee'])['totalfee']
    require(paid == fee, 'block fee mismatch')
    require(core.rpc('gettxout', funding, vout, False) is None, 'funding output still unspent')
    unspent = core.rpc('gettxout', txid, 0, False)
    require(unspent is not None and unspent['value'] * 100_000_000 == VALUE - fee, 'settled output mismatch')
    require(tx['weight'] == 3 * len(base) + len(raw), 'BIP141 weight mismatch')
    return {'blockhash': block, 'txid': txid, 'wtxid': wtxid, 'weight_wu': tx['weight'], 'block_fee_sat': paid, 'signature_sha256': sha(sig).hex(), 'signed_wire_hex': retrieved.hex(), 'txid_inclusion_proof_hex': proof}


def run(core):
    core.rpc('createwallet', 'receipt')
    miner = core.rpc('getnewaddress', wallet=True)
    dest = core.rpc('getnewaddress', wallet=True)
    core.rpc('generatetoaddress', 101, miner)
    with oqs.Signature(ALGORITHM) as signer, oqs.Signature(ALGORITHM) as verifier:
        pubkey = signer.generate_keypair()
        script = witness_script(pubkey)
        program = b'\x00\x20' + sha(script)
        address = core.rpc('decodescript', program.hex())['address']
        funding = core.rpc('sendtoaddress', address, '0.01000000', wallet=True)
        tip, = core.rpc('generatetoaddress', 1, miner)
        parent = core.rpc('getrawtransaction', funding, True, tip)
        vout, = [o['n'] for o in parent['vout'] if o['scriptPubKey']['hex'] == program.hex() and o['value'] * 100_000_000 == VALUE]

        def spend(fee):
            amount = format(Decimal(VALUE - fee) / 100_000_000, '.8f')
            return bytes.fromhex(core.rpc('createrawtransaction', [{'txid': funding, 'vout': vout, 'sequence': 4294967293}], [{dest: amount}], 0, True))

        original, bump = spend(1000), spend(2000)
        require(original != bump, 'fee bump kept identical stripped bytes')
        preimage = signature_message(original, program)
        bumped_preimage = signature_message(bump, program)
        a, b = signer.sign(preimage), signer.sign(preimage)
        c = signer.sign(bumped_preimage)
        require(a != b, 'installed ML-DSA provider produced identical re-signatures; hedged-release fixture unavailable')
        require(all(verifier.verify(preimage, sig, pubkey) for sig in (a, b)), 'original signature verification failed')
        require(not any(verifier.verify(bumped_preimage, sig, pubkey) for sig in (a, b)), 'original signature accepted for fee bump')
        require(verifier.verify(bumped_preimage, c, pubkey) and not verifier.verify(preimage, c, pubkey), 'bump signature failed amount binding')
        rows = {}
        for name, base, sig, fee in [('original', original, a, 1000), ('resigned', original, b, 1000), ('fee_bump', bump, c, 2000)]:
            raw = attach(base, sig, script)
            row = mined_receipt(core, miner, tip, funding, vout, base, raw, pubkey, program, fee, verifier)
            rows[name] = row
            if name != 'fee_bump':
                core.rpc('invalidateblock', row['blockhash'])
                require(core.rpc('getbestblockhash') == tip, 'rollback did not return to the common funding block')
                restored = core.rpc('gettxout', funding, vout, False)
                require(restored is not None and restored['value'] * 100_000_000 == VALUE, 'rollback did not restore funding')
        first, second, replacement = (rows[k] for k in ('original', 'resigned', 'fee_bump'))
        require(first['txid'] == second['txid'] != replacement['txid'], 'unexpected stripped transaction identities')
        require(len({r['wtxid'] for r in rows.values()}) == 3, 'witness receipts failed to distinguish all releases')
        require(len({r['blockhash'] for r in rows.values()}) == 3, 'expected three distinct blocks')
        require(first['signed_wire_hex'] == attach(original, a, script).hex(), 'cached release failed byte-for-byte replay')
        require(core.rpc('gettxout', first['txid'], 0, False) is None, 'original output survived on bump branch')
        return {'schema': 'sitoshi/sweep-signature-release-branch-receipts/1', 'core_version': core.rpc('getnetworkinfo')['version'], 'algorithm': ALGORITHM, 'public_key_hex': pubkey.hex(), 'funding_txid': funding, 'funding_vout': vout, 'funding_value_sat': VALUE, 'funding_script_hex': program.hex(), 'common_tip': tip, 'original_digest_hex': preimage.hex(), 'fee_bump_digest_hex': bumped_preimage.hex(), 'releases': rows, 'scope': 'Private regtest. Core validates P2WSH and BIP141 witness commitments. liboqs verifies the fixture digest. The signer and digest are independent of the frozen R5 and R8 devices.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-release-branches-') as directory:
        core = Core(Path(directory))
        try:
            core.ready()
            report = run(core)
        finally:
            core.close()
    payload = (json.dumps(report, sort_keys=True, indent=2) + '\n').encode()
    DATA.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATA.parent, delete=False) as out:
        tmp = Path(out.name)
    try:
        tmp.write_bytes(payload)
        os.replace(tmp, DATA)
    finally:
        tmp.unlink(missing_ok=True)
    compact_rows = {k: {field: row[field] for field in ('txid', 'wtxid', 'weight_wu', 'block_fee_sat')} for k, row in report['releases'].items()}
    print(json.dumps({'dataset': str(DATA.relative_to(ROOT)), 'sha256': sha(payload).hex(), 'core_version': report['core_version'], 'releases': compact_rows}, sort_keys=True))


if __name__ == '__main__':
    main()
