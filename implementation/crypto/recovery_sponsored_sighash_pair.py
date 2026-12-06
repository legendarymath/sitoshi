import hashlib
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
from decimal import Decimal
from pathlib import Path


# All keys in this file are public test fixtures for a private regtest chain.
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
COIN = 100_000_000
SEQ = 0xfffffffd


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    prefix = sha(tag.encode('ascii'))
    return sha(prefix + prefix + data)


def word(n):
    return n.to_bytes(32, 'big')


def u32(n):
    return struct.pack('<I', n)


def u64(n):
    return struct.pack('<Q', n)


def small(n):
    if not 0 <= n < 253:
        raise ValueError('fixture requires one-byte CompactSize')
    return bytes([n])


def vector(data):
    return small(len(data)) + data


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    xx, yy = b
    if x == xx and (y + yy) % P == 0:
        return None
    if a == b:
        slope = 3 * x * x * pow(2 * y, -1, P) % P
    else:
        slope = (yy - y) * pow(xx - x, -1, P) % P
    rx = (slope * slope - x - xx) % P
    return rx, (slope * (x - rx) - y) % P


def point(scalar):
    if not 0 < scalar < N:
        raise ValueError('invalid fixture scalar')
    acc = None
    base = G
    while scalar:
        if scalar & 1:
            acc = add(acc, base)
        base = add(base, base)
        scalar >>= 1
    return acc


def fixture_key(label):
    scalar = int.from_bytes(sha(label.encode('ascii')), 'big') % N
    x, y = point(scalar)
    return (N - scalar if y & 1 else scalar), word(x)


def sign_fixture(d, x, message):
    aux = tagged('BIP0340/aux', bytes(32))
    masked = bytes(a ^ b for a, b in zip(word(d), aux))
    k = int.from_bytes(tagged('BIP0340/nonce', masked + x + message), 'big') % N
    rx, ry = point(k)
    if ry & 1:
        k = N - k
    e = int.from_bytes(tagged('BIP0340/challenge', word(rx) + x + message), 'big')
    return word(rx) + word((k + e * d) % N)


def recovery_leaf():
    secret = sha(b'Sitoshi regtest recovery preimage')
    d, x = fixture_key('Sitoshi regtest recovery signer')
    inner_d, inner_x = fixture_key('Sitoshi regtest internal key')
    # SHA256 <digest> EQUALVERIFY <xonly key> CHECKSIG
    script = b'\xa8\x20' + sha(secret) + b'\x88\x20' + x + b'\xac'
    leaf = tagged('TapLeaf', b'\xc0' + vector(script))
    tweak = int.from_bytes(tagged('TapTweak', inner_x + leaf), 'big')
    if tweak >= N:
        raise ValueError('invalid Taproot tweak')
    qx, qy = point((inner_d + tweak) % N)
    spk = b'\x51\x20' + word(qx)
    control = bytes([0xc0 | (qy & 1)]) + inner_x
    return d, x, secret, script, leaf, spk, control


def outpoint(txid, index):
    return bytes.fromhex(txid)[::-1] + u32(index)


def output(value, spk):
    return u64(value) + vector(spk)


def owner_digest(prev, amount, spk, committed_output, leaf):
    # Epoch, SINGLE|ANYONECANPAY, version, locktime, script path without annex.
    header = b'\x00\x83' + u32(2) + u32(0) + b'\x02'
    current_input = prev + u64(amount) + vector(spk) + u32(SEQ)
    extension = leaf + b'\x00' + u32(0xffffffff)
    return tagged('TapSighash', header + current_input + sha(committed_output) + extension)


def transaction(inputs, outputs, witnesses=None):
    marker = b'\x00\x01' if witnesses is not None else b''
    body = small(len(inputs)) + b''.join(p + b'\x00' + u32(SEQ) for p in inputs)
    body += small(len(outputs)) + b''.join(outputs)
    if witnesses is not None:
        if len(witnesses) != len(inputs):
            raise ValueError('witness count')
        body += b''.join(small(len(w)) + b''.join(vector(v) for v in w) for w in witnesses)
    return (u32(2) + marker + body + u32(0)).hex()


def check(ok, detail):
    if not ok:
        raise RuntimeError(str(detail))


def sat(value):
    exact = Decimal(str(value)) * COIN
    check(exact == exact.to_integral_value(), 'nonintegral satoshi amount')
    return int(exact)


def exercise(rpc):
    rpc('createwallet', 'surveyor')

    def wallet(*args):
        return rpc(*args, wallet=True)

    def address():
        return wallet('getnewaddress', '', 'bech32')

    def script_for(addr):
        return bytes.fromhex(wallet('getaddressinfo', addr)['scriptPubKey'])

    mine = address()
    rpc('generatetoaddress', '101', mine)
    d, x, preimage, script, leaf, spk, control = recovery_leaf()
    funding_addr = rpc('decodescript', spk.hex())['address']
    sponsor_addrs = [address(), address()]
    sponsor_amounts = [1_000_000, 2_000_000]
    funding = {funding_addr: 1, sponsor_addrs[0]: 0.01, sponsor_addrs[1]: 0.02}
    txid = wallet('sendmany', '', json.dumps(funding))
    funded = rpc('decoderawtransaction', wallet('gettransaction', txid)['hex'])
    rpc('generatetoaddress', '1', mine)

    def coin(script_pubkey, amount):
        matches = [v for v in funded['vout'] if v['scriptPubKey']['hex'] == script_pubkey.hex() and sat(v['value']) == amount]
        check(len(matches) == 1, 'funding coin missing or ambiguous')
        return outpoint(txid, matches[0]['n'])

    owner_coin = coin(spk, COIN)
    recipient = script_for(address())
    other_recipient = script_for(address())
    change = script_for(address())
    committed = output(COIN, recipient)
    digest = owner_digest(owner_coin, COIN, spk, committed, leaf)
    owner_witness = [sign_fixture(d, x, digest) + b'\x83', preimage, script, control]
    frozen = [v.hex() for v in owner_witness]
    positives, negatives = [], []
    mine_case = None

    for donor, (addr, balance) in enumerate(zip(sponsor_addrs, sponsor_amounts)):
        donor_coin = coin(script_for(addr), balance)
        for fee in (2_000, 7_000):
            for owner_index in (0, 1):
                inputs = [donor_coin, donor_coin]
                inputs[owner_index] = owner_coin
                for case in ('valid', 'less_one_sat', 'different_recipient', 'move_input_only'):
                    protected = committed
                    if case == 'less_one_sat':
                        protected = output(COIN - 1, recipient)
                    if case == 'different_recipient':
                        protected = output(COIN, other_recipient)
                    protected_index = 1 - owner_index if case == 'move_input_only' else owner_index
                    outputs = [output(balance - fee, change)] * 2
                    outputs[protected_index] = protected
                    # Reauthorize sponsor ALL for every control so a stale sponsor signature cannot explain rejection.
                    unsigned = transaction(inputs, outputs)
                    signed = wallet('signrawtransactionwithwallet', unsigned, '[]', 'ALL')
                    partial = rpc('decoderawtransaction', signed['hex'])
                    sponsor_witness = [bytes.fromhex(v) for v in partial['vin'][1 - owner_index]['txinwitness']]
                    check(len(sponsor_witness) == 2 and sponsor_witness[0][-1] == 1, 'expected sponsor P2WPKH ALL')
                    witnesses = [sponsor_witness, sponsor_witness]
                    witnesses[owner_index] = owner_witness
                    raw = transaction(inputs, outputs, witnesses)
                    decoded = rpc('decoderawtransaction', raw)
                    check(decoded['vin'][owner_index]['txinwitness'] == frozen, 'owner witness changed')
                    verdict = rpc('testmempoolaccept', json.dumps([raw]))[0]
                    row = dict(donor=donor, fee_target_sat=fee, owner_index=owner_index, case=case)
                    if case == 'valid':
                        check(verdict['allowed'], verdict)
                        paid = decoded['vout'][owner_index]
                        check(paid['scriptPubKey']['hex'] == recipient.hex() and sat(paid['value']) == COIN, paid)
                        check(sat(verdict['fees']['base']) == fee, verdict)
                        check(sat(decoded['vout'][1-owner_index]['value']) == balance - fee, 'sponsor change')
                        positives.append(dict(row, weight_WU=decoded['weight'], vsize=decoded['vsize'], recipient_sat=COIN))
                        mine_case = (raw, owner_index)
                    else:
                        reason = ' '.join(str(verdict.get(k, '')) for k in ('reject-reason', 'reject-details'))
                        check(verdict.get('allowed') is False and 'schnorr' in reason.lower(), verdict)
                        negatives.append(dict(row, rejection=reason.strip()))
    check(len(positives) == 8 and len(negatives) == 24, 'incomplete panel')
    raw, owner_index = mine_case
    mined_txid = rpc('sendrawtransaction', raw)
    block = rpc('generatetoaddress', '1', mine)[0]
    check(mined_txid in rpc('getblock', block)['tx'], 'transaction absent from mined block')
    received = rpc('gettxout', mined_txid, str(owner_index))
    check(sat(received['value']) == COIN and received['scriptPubKey']['hex'] == recipient.hex(), received)
    return dict(status='PASS', core=rpc('getnetworkinfo')['subversion'], chain=rpc('getblockchaininfo')['chain'], owner_witness_sha256=sha(b''.join(vector(v) for v in owner_witness)).hex(), accepted=positives, rejected=negatives, confirmed_recipient_sat=sat(received['value']), scope='Deployed BIP342 script-path authorization with a test Schnorr key. The signer fixes its prevout, sequence, version, locktime and paired payment. Fee sponsors sign ALL. This does not exercise OP_CAT, P2MR, a PQ signature or a fee-market inclusion guarantee.')


def main():
    daemon = shutil.which(os.environ.get('BITCOIND', 'bitcoind'))
    cli = shutil.which(os.environ.get('BITCOIN_CLI', 'bitcoin-cli'))
    check(daemon and cli, 'bitcoind and bitcoin-cli required')
    with tempfile.TemporaryDirectory(prefix='sitoshi-sighash-pair-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        common = ['-regtest', '-datadir=' + datadir, '-rpcport=' + str(port)]
        log = Path(datadir) / 'console.log'
        with log.open('wb') as stream:
            # The fresh chain has no fee estimates for the wallet's funding transaction.
            node = subprocess.Popen(
                [daemon, *common, '-server=1', '-listen=0', '-networkactive=0',
                 '-printtoconsole=1', '-fallbackfee=0.00010000'],
                stdout=stream, stderr=subprocess.STDOUT,
            )

            def rpc(*args, wallet=False):
                wallet_flags = ['-rpcwallet=surveyor'] if wallet else []
                result = subprocess.run([cli, *common, *wallet_flags, *args], text=True, capture_output=True, timeout=90)
                check(result.returncode == 0, result.stderr.strip())
                data = result.stdout.strip()
                return json.loads(data, parse_float=Decimal) if data.startswith(('[', '{')) else data
            try:
                rpc('-rpcwait', '-rpcwaittimeout=45', 'getblockchaininfo')
                report = exercise(rpc)
                check(report['chain'] == 'regtest', 'unexpected chain')
                print(json.dumps(report, sort_keys=True))
            finally:
                if node.poll() is None:
                    try:
                        rpc('stop')
                    finally:
                        try:
                            node.wait(timeout=20)
                        except subprocess.TimeoutExpired:
                            node.kill()
                            node.wait()


if __name__ == '__main__':
    main()
