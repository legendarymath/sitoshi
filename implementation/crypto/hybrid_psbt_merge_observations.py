"""Measure detached PQ approvals on a disposable, single-input Taproot PSBT.

The PQ public key is enrolled out of band. Each profile has its own input-map
proprietary key. Its value is the raw pure-mode signature over the 32-byte
BIP341 SIGHASH_DEFAULT digest. This fixture does not specify a consensus rule.
"""
import base64
import hashlib
import io
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
import time
import traceback
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

import oqs


P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
PROFILES = [('ML-DSA-44', 1, 1312, 2420), ('SLH_DSA_PURE_SHA2_128S', 2, 32, 7856)]
SAT = Decimal(100000000)


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    prefix = sha(tag.encode('ascii'))
    return sha(prefix + prefix + data)


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    slope = (3*x*x * pow(2*y, -1, P) if a == b else (v-y) * pow(u-x, -1, P)) % P
    z = (slope*slope - x - u) % P
    return z, (slope*(x-z) - y) % P


def mul(k, point):
    acc = None
    while k:
        if k & 1:
            acc = add(acc, point)
        point = add(point, point)
        k >>= 1
    return acc


def schnorr_ok(key, msg, sig):
    if len(key) != 32 or len(sig) != 64:
        return False
    x = int.from_bytes(key, 'big')
    r = int.from_bytes(sig[:32], 'big')
    s = int.from_bytes(sig[32:], 'big')
    if x >= P or r >= P or s >= N:
        return False
    y2 = (x**3 + 7) % P
    y = pow(y2, (P+1)//4, P)
    if y*y % P != y2:
        return False
    pub = (x, P-y if y & 1 else y)
    e = int.from_bytes(tagged('BIP0340/challenge', sig[:32] + key + msg), 'big') % N
    point = add(mul(s, G), mul((-e) % N, pub))
    return point is not None and point[0] == r and point[1] % 2 == 0


def compact(n):
    if n < 253:
        return bytes([n])
    for marker, width in [(253, 2), (254, 4), (255, 8)]:
        if n < 1 << (width*8):
            return bytes([marker]) + n.to_bytes(width, 'little')
    raise ValueError('CompactSize overflow')


def varbytes(data):
    return compact(len(data)) + data


def take(stream, count):
    data = stream.read(count)
    check(len(data) == count, 'truncated PSBT')
    return data


def read_size(stream):
    marker = take(stream, 1)[0]
    if marker < 253:
        return marker
    raw = take(stream, {253: 2, 254: 4, 255: 8}[marker])
    n = int.from_bytes(raw, 'little')
    check(compact(n) == bytes([marker]) + raw, 'noncanonical CompactSize')
    return n


def maps(blob):
    stream = io.BytesIO(base64.b64decode(blob, validate=True))
    check(take(stream, 5) == b'psbt\xff', 'PSBT magic')
    decoded = []
    for _ in range(3):  # global, one input, one output
        fields = {}
        while (size := read_size(stream)):
            k = take(stream, size)
            check(k not in fields, 'duplicate PSBT key')
            fields[k] = take(stream, read_size(stream))
        decoded.append(fields)
    check(not stream.read(1), 'unexpected PSBT maps')
    return decoded


def with_approval(blob, key, value):
    decoded = maps(blob)
    check(key not in decoded[1], 'approval already present')
    decoded[1][key] = value
    data = bytearray(b'psbt\xff')
    for fields in decoded:
        for k, v in fields.items():
            data.extend(varbytes(k) + varbytes(v))
        data.append(0)
    return base64.b64encode(data).decode('ascii')


def size_bytes(blob):
    return len(base64.b64decode(blob, validate=True))


def sats(value):
    exact = Decimal(value) * SAT
    check(exact == exact.to_integral_value(), 'fractional satoshi')
    return int(exact)


def tap_digest(tx, coin, prev):
    check(len(tx['vin']) == len(tx['vout']) == 1, 'fixture needs one input and one output')
    vin, out = tx['vin'][0], tx['vout'][0]
    check((vin['txid'], vin['vout']) == (coin['txid'], coin['vout']), 'unexpected prevout')
    outpoint = bytes.fromhex(vin['txid'])[::-1] + struct.pack('<I', vin['vout'])
    prev_script = bytes.fromhex(prev['scriptPubKey']['hex'])
    output = struct.pack('<Q', sats(out['value'])) + varbytes(bytes.fromhex(out['scriptPubKey']['hex']))
    # Epoch, default hash type, version, locktime, the five single-SHA256
    # aggregates, key-path/no-annex spend type, input index zero.
    message = (b'\x00\x00' + struct.pack('<iI', tx['version'], tx['locktime'])
               + sha(outpoint) + sha(struct.pack('<Q', sats(prev['value'])))
               + sha(varbytes(prev_script)) + sha(struct.pack('<I', vin['sequence']))
               + sha(output) + b'\x00' + struct.pack('<I', 0))
    return tagged('TapSighash', message)


class RpcError(Exception):
    def __init__(self, details):
        super().__init__(str(details))
        self.details = details


def run_fixture(rpc):
    rpc('createwallet', 'surveyor')
    def wallet(method, *args):
        return rpc(method, *args, wallet=True)

    build = rpc('getnetworkinfo')['subversion']
    mine_to = wallet('getnewaddress', '', 'bech32m')
    rpc('generatetoaddress', 101, mine_to)
    coin = next(c for c in wallet('listunspent', 101) if c['address'] == mine_to)
    prev = rpc('gettxout', coin['txid'], coin['vout'])
    spk = bytes.fromhex(prev['scriptPubKey']['hex'])
    check(len(spk) == 34 and spk[:2] == b'\x51\x20', 'funding output is not P2TR')
    dest = wallet('getnewaddress', '', 'bech32m')
    inputs = [{'txid': coin['txid'], 'vout': coin['vout']}]
    amount = sats(prev['value']) - 2000

    def base_for(output_sat):
        btc = format(Decimal(output_sat) / SAT, '.8f')
        unsigned = rpc('createpsbt', inputs, [{dest: btc}])
        return wallet('walletprocesspsbt', unsigned, False, 'DEFAULT', True, False)['psbt']

    base = base_for(amount)
    changed = base_for(amount-1)
    def digest(blob):
        return tap_digest(rpc('decodepsbt', blob)['tx'], coin, prev)

    msg, changed_msg = digest(base), digest(changed)
    check(msg != changed_msg, 'payment mutation left digest unchanged')
    signed = wallet('walletprocesspsbt', base, True, 'DEFAULT', True, False)['psbt']
    sig = maps(signed)[1][b'\x13']  # PSBT_IN_TAP_KEY_SIG
    check(schnorr_ok(spk[2:], msg, sig), 'BIP340 verification of Core signature failed')
    check(not schnorr_ok(spk[2:], changed_msg, sig), 'BIP340 accepted changed payment')
    control = rpc('finalizepsbt', signed)
    check(control['complete'], 'classical reference did not finalize')
    raw = control['hex']
    witness = rpc('decoderawtransaction', raw)['vin'][0]['txinwitness']
    check(witness == [sig.hex()], 'unexpected classical witness')
    admission = rpc('testmempoolaccept', [raw])[0]
    check(admission['allowed'], 'classical control rejected: ' + str(admission))
    for order in ([signed, base], [base, signed]):
        check(rpc('finalizepsbt', rpc('combinepsbt', order)).get('hex') == raw,
              'Core merge control without PQ field failed')
    print('PASS funded Schnorr, digest mutation and both classical merge controls on', build, flush=True)

    rows = []
    for alg, profile_id, pk_size, sig_size in PROFILES:
        print('Starting profile', alg, flush=True)
        field = b'\xfc' + varbytes(b'sitoshi') + b'\x01' + bytes([profile_id])
        with oqs.Signature(alg) as signer, oqs.Signature(alg) as second, oqs.Signature(alg) as verifier:
            pk, other_pk = signer.generate_keypair(), second.generate_keypair()
            approval, other_approval = signer.sign(msg), second.sign(msg)
            check(pk != other_pk and (len(pk), len(approval)) == (pk_size, sig_size), 'profile or enrollment mismatch')
            def approved(blob, enrolled_pk, payment_digest):
                value = maps(blob)[1].get(field)
                return value is not None and len(value) == sig_size and bool(verifier.verify(payment_digest, value, enrolled_pk))

            carrier = with_approval(base, field, approval)
            wrong_signer = with_approval(base, field, other_approval)
            changed_payment = with_approval(changed, field, approval)
            check(approved(carrier, pk, msg), 'valid detached approval rejected')
            check(not approved(signed, pk, msg), 'missing approval accepted')
            check(approved(wrong_signer, other_pk, msg) and not approved(wrong_signer, pk, msg), 'enrollment control failed')
            check(not approved(changed_payment, pk, changed_msg), 'PQ approval accepted changed payment')
            field_delta = size_bytes(carrier) - size_bytes(base)
            check(field_delta == len(varbytes(field)) + len(varbytes(approval)), 'incorrect binary PSBT accounting')
            for label, order in [('classical_first', [signed, carrier]), ('pq_first', [carrier, signed])]:
                row = {'profile': alg, 'order': label, 'enrolled_public_key_B': len(pk),
                       'raw_signature_B': len(approval), 'carrier_added_binary_B': field_delta,
                       'pq_wallet_controls_passed': True}
                try:
                    merged = rpc('combinepsbt', order)
                except RpcError as err:
                    if err.details.get('code') not in (-8, -22, -25):
                        raise
                    row.update(merge='rpc_rejection', rpc_error=err.details, wallet_has_both_approvals=False)
                else:
                    observed = maps(merged)[1].get(field)
                    state = 'missing' if observed is None else ('identical' if observed == approval else 'changed')
                    bound_digest = digest(merged)
                    check(bound_digest == msg, 'combinepsbt changed the transaction digest')
                    pq_ok = approved(merged, pk, bound_digest)
                    if state == 'identical':
                        check(pq_ok, 'retained field no longer verifies')
                    schnorr = maps(merged)[1].get(b'\x13', b'')
                    final = rpc('finalizepsbt', merged)
                    row.update(merge='returned_psbt', approval_field=state,
                               merged_minus_classical_binary_B=size_bytes(merged)-size_bytes(signed),
                               wallet_has_both_approvals=pq_ok and schnorr_ok(spk[2:], bound_digest, schnorr),
                               finalized=final['complete'])
                    if final['complete']:
                        final_raw = final['hex']
                        items = rpc('decoderawtransaction', final_raw)['vin'][0]['txinwitness']
                        row.update(final_matches_classical=(final_raw == raw), witness_item_sizes_B=[len(bytes.fromhex(i)) for i in items],
                                   final_transaction_delta_B=(len(final_raw)-len(raw))//2)
                print(json.dumps(row, sort_keys=True), flush=True)
                rows.append(row)
    check(len(rows) == 2*len(PROFILES), 'missing observation')
    print(json.dumps({'bitcoin_core': build, 'liboqs': str(oqs.oqs_version()) if callable(getattr(oqs, 'oqs_version', None)) else 'unreported',
                      'classical_only_mempool_allowed': admission['allowed'], 'sighash': msg.hex(),
                      'both_approvals_by_order': [r['wallet_has_both_approvals'] for r in rows],
                      'scope': 'One key-path PSBTv0 transaction, one independently enrolled public key per profile, host signing only.'}), flush=True)
    print('PASS transport measurement and independent wallet controls', flush=True)


def main():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        paths = sorted(Path('/opt').glob('bitcoin*/bin/bitcoind'))
        check(bool(paths), 'bitcoind unavailable; set BITCOIND')
        binary = str(paths[0])
    with tempfile.TemporaryDirectory(prefix='surveyor-psbt-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = [binary, '-regtest', '-server', '-networkactive=0', '-listen=0', '-discover=0',
                '-printtoconsole=0', '-fallbackfee=0.0001', '-datadir='+tmp, '-rpcport='+str(port)]
        proc = subprocess.Popen(args)
        cookie = Path(tmp, 'regtest', '.cookie')
        def rpc(method, *params, wallet=False):
            url = 'http://127.0.0.1:' + str(port) + ('/wallet/surveyor' if wallet else '/')
            payload = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode()
            auth = base64.b64encode(cookie.read_bytes().strip()).decode('ascii')
            req = Request(url, payload, {'Content-Type': 'application/json', 'Authorization': 'Basic '+auth})
            try:
                with urlopen(req, timeout=60) as res:
                    body = res.read()
            except HTTPError as err:
                body = err.read()
                if not body:
                    raise
            result = json.loads(body, parse_float=Decimal)
            if result.get('error'):
                raise RpcError(result['error'])
            return result['result']
        try:
            deadline = time.monotonic()+40
            while True:
                check(proc.poll() is None, 'disposable node exited during startup')
                try:
                    rpc('getblockchaininfo')
                    break
                except (FileNotFoundError, URLError, RpcError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            run_fixture(rpc)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


if __name__ == '__main__':
    try:
        main()
    except Exception:
        traceback.print_exc(file=__import__('sys').stdout)
        raise SystemExit(1)
