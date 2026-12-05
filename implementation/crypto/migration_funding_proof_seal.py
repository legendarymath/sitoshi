'''Survey fixture for timestamping an ML-DSA enrollment approval on Bitcoin regtest.

The registration announces a key identifier. Its ticket parent commits to the
signature bytes. The ML-DSA message names the deposit and the funding input,
which are both known before the parent is signed. No signature signs its own
transaction ID. Openings are supplied out of band. All keys are disposable.
'''
import hashlib
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
from contextlib import ExitStack, contextmanager
from decimal import Decimal

import oqs


ALG = 'ML-DSA-44'
FUND_TAG = b'SFS1'
REG_TAG = b'SFR1'
COIN = 100_000_000
TICKET = 100_000
FEE = 2_000


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def digest(label, payload):
    tag = hashlib.sha256(('Sitoshi/survey/funding-seal/v1/' + label).encode('ascii')).digest()
    return hashlib.sha256(tag + tag + payload).digest()


def outpoint(txid, vout):
    return bytes.fromhex(txid)[::-1] + struct.pack('<I', vout)


def intent(chain, deposit, sponsor, kid):
    return digest('ML-DSA-44/enroll', chain + deposit + sponsor + kid)


def carrier(payload):
    check(1 <= len(payload) <= 75, 'fixture requires one direct push')
    return (b'\x6a' + bytes([len(payload)]) + payload).hex()


def amount(sats):
    return format(Decimal(sats) / COIN, '.8f')


def run_cli(prefix, method, *args):
    params = [a if isinstance(a, str) else json.dumps(a, separators=(',', ':')) for a in args]
    proc = subprocess.run(prefix + [method] + params, capture_output=True, text=True, timeout=45)
    if proc.returncode:
        raise RuntimeError(f'{method}: {proc.stderr.strip()}')
    value = proc.stdout.strip()
    if value.startswith(('{', '[')):
        return json.loads(value, parse_float=Decimal)
    return value


@contextmanager
def regtest():
    daemon = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    cli = os.environ.get('BITCOIN_CLI') or shutil.which('bitcoin-cli')
    check(daemon and cli, 'bitcoind and bitcoin-cli must be on PATH or set via environment')
    with tempfile.TemporaryDirectory(prefix='surveyor-seal-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        common = ['-regtest', '-datadir=' + directory, f'-rpcport={port}']
        prefix = [cli] + common
        proc = subprocess.Popen([daemon] + common + ['-daemon=0', '-listen=0', '-connect=0', '-server=1', '-printtoconsole=0'], stdout=subprocess.DEVNULL)
        try:
            run_cli(prefix + ['-rpcwait', '-rpcwaittimeout=25'], 'getblockcount')
            yield lambda method, *args: run_cli(prefix, method, *args)
        finally:
            if proc.poll() is None:
                try:
                    run_cli(prefix, 'stop')
                    proc.wait(timeout=15)
                finally:
                    if proc.poll() is None:
                        proc.kill()
                        proc.wait()


def sign_tx(rpc, txid, index, outputs):
    raw = rpc('createrawtransaction', [{'txid': txid, 'vout': index}], outputs)
    signed = rpc('signrawtransactionwithwallet', raw)
    check(signed['complete'], 'Bitcoin wallet could not sign fixture input')
    return signed['hex'], rpc('decoderawtransaction', signed['hex'])


def mine(rpc, address):
    block_hash, = rpc('generatetoaddress', 1, address)
    return rpc('getblock', block_hash, 2)


def fund(rpc, coin, recipient, sats, change_address, data=None):
    balance = int(coin['amount'] * COIN)
    outputs = [{recipient: amount(sats)}, {change_address: amount(balance - sats - FEE)}]
    if data is not None:
        outputs.append({'data': data.hex()})
    return sign_tx(rpc, coin['txid'], coin['vout'], outputs)


def read_claim(tx, parents, deposit, ticket_script, public_key):
    # The caller supplies transactions from blocks validated by this Core node.
    # Restrict the parser to our one-input registration and funding profile.
    if len(tx['vin']) != 1 or len(tx['vout']) != 2:
        return None
    vin = tx['vin'][0]
    parent = parents.get(vin.get('txid'))
    if parent is None or vin.get('vout') != 0 or len(parent['vin']) != 1 or len(parent['vout']) != 3:
        return None
    if parent['vout'][0]['scriptPubKey']['hex'] != ticket_script:
        return None
    witness = vin.get('txinwitness', [])
    if len(witness) != 2 or witness[1] != public_key or not witness[0].endswith('01'):
        return None
    reg_script = tx['vout'][1]['scriptPubKey']['hex']
    fund_script = parent['vout'][2]['scriptPubKey']['hex']
    kid = bytes.fromhex(reg_script)[-32:]
    seal = bytes.fromhex(fund_script)[-32:]
    if len(kid) != 32 or reg_script != carrier(REG_TAG + deposit + kid):
        return None
    if len(seal) != 32 or fund_script != carrier(FUND_TAG + seal):
        return None
    anchor = parent['vin'][0]
    return kid, seal, outpoint(anchor['txid'], anchor['vout'])


def opens(verifier, claim, chain, deposit, pk, signature):
    kid, seal, anchor = claim
    return (digest('ML-DSA-44/key', pk) == kid
            and digest('ML-DSA-44/signature', signature) == seal
            and verifier.verify(intent(chain, deposit, anchor, kid), signature, pk))


def exercise(rpc, keys, verifier):
    rpc('createwallet', 'surveyor')
    miner = rpc('getnewaddress', '', 'bech32')
    ticket = rpc('getnewaddress', '', 'bech32')
    ticket_info = rpc('getaddressinfo', ticket)
    pub = ticket_info['pubkey']
    h160 = hashlib.new('ripemd160', hashlib.sha256(bytes.fromhex(pub)).digest()).hexdigest()
    ticket_script = '0014' + h160
    check(ticket_info['scriptPubKey'] == ticket_script, 'unexpected ticket script')
    desc = rpc('getdescriptorinfo', f'pkh({pub})')['descriptor']
    legacy, = rpc('deriveaddresses', desc)
    rpc('generatetoaddress', 110, miner)
    coins = rpc('listunspent', 101, 9999999, [miner])
    check(len(coins) >= 6, 'need six separately spendable sponsor coins')
    raw, dep = fund(rpc, coins[0], legacy, 1_000_000, miner)
    check(dep['vout'][0]['scriptPubKey']['hex'] == '76a914' + h160 + '88ac', 'unexpected deposit script')
    depid = rpc('sendrawtransaction', raw)
    deposit = outpoint(depid, 0)
    mine(rpc, miner)
    chain = bytes.fromhex(rpc('getblockhash', 0))[::-1]
    print('Deposit confirmed. Building paired signed funding transactions.', flush=True)

    scenarios = [('first', 0), ('second', 1), ('repeat_first', 0), ('unbacked', 2), ('late', 3)]
    rows = []
    for coin, (name, key_index) in zip(coins[1:6], scenarios):
        signer, pk = keys[key_index]
        kid = digest('ML-DSA-44/key', pk)
        message = intent(chain, deposit, outpoint(coin['txid'], coin['vout']), kid)
        sig = None if name == 'unbacked' else signer.sign(message)
        seal = bytes(32) if sig is None else digest('ML-DSA-44/signature', sig)
        _, base = fund(rpc, coin, ticket, TICKET, miner)
        raw, sealed = fund(rpc, coin, ticket, TICKET, miner, FUND_TAG + seal)
        check(base['vout'] == sealed['vout'][:2], 'funding pair changed a payment')
        sizes = {k: [base[k], sealed[k]] for k in ('size', 'weight', 'vsize')}
        funding_id = rpc('sendrawtransaction', raw)
        rows.append(dict(name=name, key_index=key_index, kid=kid, msg=message, sig=sig, parent=funding_id, funding_sizes=sizes))
    parents_block = mine(rpc, miner)
    parents = {tx['txid']: tx for tx in parents_block['tx']}
    check(all(r['parent'] in parents for r in rows), 'funding block missing a ticket')

    def register(row):
        payload = REG_TAG + deposit + row['kid']
        outputs = [{miner: amount(TICKET - FEE)}, {'data': payload.hex()}]
        raw, _ = sign_tx(rpc, row['parent'], 0, outputs)
        row['registration'] = rpc('sendrawtransaction', raw)

    for row in rows[:-1]:
        register(row)
    timely_block = mine(rpc, miner)
    cutoff = timely_block['height']
    register(rows[-1])
    late_block = mine(rpc, miner)
    claims = {}
    for block in (timely_block, late_block):
        for tx in block['tx']:
            claim = read_claim(tx, parents, deposit, ticket_script, pub)
            if claim is not None:
                claims[tx['txid']] = (block['height'], tx['vsize'], claim)
    check(set(claims) == {r['registration'] for r in rows}, 'confirmed scanner missed or added a claim')
    timely_ids = {claim[0] for height, _, claim in claims.values() if height <= cutoff}
    check(timely_ids == {r['kid'] for r in rows[:-1]}, 'announced key set mismatch')
    # Only now produce the valid signature for the placeholder funding seal.
    rows[3]['sig'] = keys[2][0].sign(rows[3]['msg'])
    backed_ids = set()
    observations = []
    for row in rows:
        height, rvsize, claim = claims[row['registration']]
        pk = keys[row['key_index']][1]
        signature = row['sig']
        check(verifier.verify(row['msg'], signature, pk), 'local signature invalid')
        valid = opens(verifier, claim, chain, deposit, pk, signature)
        check(valid == (row['name'] != 'unbacked'), 'unexpected seal opening')
        timely = parents_block['height'] <= height <= cutoff
        check(timely == (row['name'] != 'late'), 'cutoff classification failed')
        if valid and timely:
            backed_ids.add(claim[0])
        observations.append(dict(case=row['name'], funding_sizes_baseline_then_sealed=row['funding_sizes'], registration_vbytes=rvsize, opening_pubkey_plus_signature_bytes=len(pk) + len(signature), opens=valid, timely=timely))
    check(backed_ids == {rows[0]['kid'], rows[1]['kid']}, 'unique timely backed keys mismatch')
    first = claims[rows[0]['registration']][2]
    check(not opens(verifier, first, chain, deposit, keys[0][1], rows[2]['sig']), 'repeat signature substituted')
    altered = bytes([deposit[0] ^ 1]) + deposit[1:]
    check(not opens(verifier, first, chain, altered, keys[0][1], rows[0]['sig']), 'deposit binding missing')
    check(bool(rpc('gettxout', depid, 0)), 'deposit was spent')
    print(json.dumps(dict(bitcoin_core=rpc('getnetworkinfo')['subversion'], liboqs=oqs.oqs_version() if callable(getattr(oqs, 'oqs_version', None)) else 'unreported', cutoff_inclusive=cutoff, funding_height=parents_block['height'], timely_announced_keys=len(timely_ids), timely_keys_with_valid_openings=len(backed_ids), deposit_unspent=True, rows=observations, scope='Inclusion height on one validated regtest chain. A matching opening relies on SHA-256 binding and ML-DSA verification. No identity adjudication, migration enforcement, or hardware timing. Funding sizes are signed transaction bytes, WU and vbytes. Opening size excludes transport framing.'), indent=2))


def main():
    with ExitStack() as resources:
        keys = []
        for _ in range(4):
            signer = resources.enter_context(oqs.Signature(ALG))
            keys.append((signer, signer.generate_keypair()))
        verifier = resources.enter_context(oqs.Signature(ALG))
        print('ML-DSA signers ready. Starting isolated regtest.', flush=True)
        exercise(resources.enter_context(regtest()), keys, verifier)
    print('PASS confirmed enrollment scan, paired funding sizes, signature openings and cutoff controls')


if __name__ == '__main__':
    main()
