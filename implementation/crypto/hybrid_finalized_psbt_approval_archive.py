"""Measure off-chain PQ approval retention across Bitcoin Core PSBT finalization.

Turn 121 measured hybrid approval through PSBT merge. This experiment starts
with an already Schnorr-signed PSBT, so every profile has exactly the same
Bitcoin signature, outputs and payment bytes. Each PQ signer approves the
exact extracted transaction. Its public key and detached signature go in one
BIP174 proprietary global field for this fixture. Core finalizes each copy.
An auditor then reopens the finalized PSBT and checks the retained approval
against a separately enrolled key. All byte counts use binary serialization.

The council's existing dispositions set the scope of this comparison.
* BIP360/P2MR provides a script-tree commitment. Turn 735 recovered a branch
  from 385 backup bytes in its fixture. The wallet still needs the material
  that satisfies the script. This experiment spends an ordinary P2TR coin.
* ML-DSA-44 and SLH-DSA-SHA2-128s are the adopted software profiles. Preserve
  the algorithm and pure signing mode with the key. Turn 717 found equal-size
  SLH signatures with incompatible signing modes. Their lattice and hash-based
  security assumptions are distinct.
* Falcon-padded-512 is the liboqs research profile. Software key restoration
  passed in Turn 738. Physical signing latency, stack and leakage evidence on
  the identified firmware remain outstanding. A host run cannot settle them.
* XMSS/LMS require durable one-time-key usage state across wallet restores.
  WOTS+ signature-element costs omit the tree path and spending program.
* The rejected two-input HORS STARK measured 578,212 proof bytes. The catalog's
  45,000-byte estimate is stale. That result concerns the tested construction.
* CR-R4 migration depends on timely enrollment, maturity, funding and relay.
  Frozen Hourglass R22 gives conditional confirmation advice for exposed keys.
  Neither establishes a new approval for an already exposed signing key.
* OP_CAT vault designs need a concrete hash-signature script and operand layout.
  Splitting a witness into elements does not by itself establish verification.
* Hybrid PSBT approval is a wallet policy. The separate SIT-BIP-0002 verifier
  and the adopted 0102/0103 sweep rules have their own spending semantics.

The proprietary field below is an experiment identifier, not a proposed wire
standard. The fixture tests archival verification after Schnorr signing. It
makes no claim about multisigner negotiation, device RAM or on-chain PQ safety.
"""

import base64
import hashlib
import json
import shutil
import socket
import subprocess
import tempfile
from decimal import Decimal
from pathlib import Path

import oqs


PREFIX = b'sitoshi.archive-test'
DOMAIN = b'Sitoshi/hybrid-finalized-PSBT/archive-test/v1\x00'
VERIFY = 'python3 implementation/crypto/hybrid_finalized_psbt_approval_archive.py'
PROFILES = (
    (1, 'ML-DSA-44', ('MLDSA44',), 1312, 2420),
    (2, 'Falcon-padded-512', ('FALCONPADDED512',), 897, 666),
    (3, 'SLH-DSA-SHA2-128s', ('SLHDSASHA2128S', 'SLHDSAPURESHA2128S'), 32, 7856),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([marker]) + n.to_bytes(width, 'little')
    raise ValueError('CompactSize overflow')


def read_size(data, pos):
    require(pos < len(data), 'truncated CompactSize')
    marker = data[pos]
    width = {253: 2, 254: 4, 255: 8}.get(marker, 0)
    end = pos + 1 + width
    require(end <= len(data), 'truncated size payload')
    size = int.from_bytes(data[pos + 1:end], 'little') if width else marker
    require(data[pos:end] == compact(size), 'noncanonical CompactSize')
    return size, end


def global_map(data):
    require(data.startswith(b'psbt\xff'), 'invalid PSBT magic')
    fields = {}
    pos = 5
    while True:
        start = pos
        length, pos = read_size(data, pos)
        if length == 0:
            return fields, start
        require(pos + length <= len(data), 'truncated PSBT key')
        key = data[pos:pos + length]
        pos += length
        length, pos = read_size(data, pos)
        require(key not in fields and pos + length <= len(data), 'invalid global field')
        fields[key] = data[pos:pos + length]
        pos += length


def b64(data):
    return base64.b64encode(data).decode('ascii')


def unb64(data):
    return base64.b64decode(data, validate=True)


def digest(profile_id, tx):
    return hashlib.sha256(DOMAIN + bytes([profile_id]) + tx).digest()


def provider_for(aliases):
    names = oqs.get_enabled_sig_mechanisms()
    matches = [name for name in names if ''.join(c for c in name.upper() if c.isalnum()) in aliases]
    require(bool(matches), f'missing exact provider for {aliases}. Enabled signatures: {names}')
    return matches[0]


def run_fixture(rpc):
    rpc('createwallet', 'surveyor')
    address = rpc('getnewaddress', '', 'bech32m', wallet=True)
    rpc('generatetoaddress', '102', address)
    coin = json.loads(rpc('listunspent', '101', wallet=True), parse_float=Decimal)[0]
    destination = rpc('getnewaddress', '', 'bech32m', wallet=True)
    amount = Decimal(str(coin['amount'])) - Decimal('0.00001000')
    inputs = [{'txid': coin['txid'], 'vout': coin['vout']}]
    unsigned = rpc('createpsbt', json.dumps(inputs), json.dumps([{destination: format(amount, '.8f')}]))
    processed = json.loads(rpc('walletprocesspsbt', unsigned, 'true', 'DEFAULT', 'true', 'false', wallet=True))
    signed = unb64(processed['psbt'])
    fields, end = global_map(signed)

    def finalize(data, extract):
        result = json.loads(rpc('finalizepsbt', b64(data), 'true' if extract else 'false'))
        require(result['complete'], 'Core could not finalize the fixture')
        return bytes.fromhex(result['hex']) if extract else unb64(result['psbt'])

    baseline = finalize(signed, False)
    tx = finalize(baseline, True)
    decoded = json.loads(rpc('decoderawtransaction', tx.hex()))
    witness = decoded['vin'][0]['txinwitness']
    require(len(decoded['vin']) == 1 and len(witness) == 1 and len(bytes.fromhex(witness[0])) == 64,
            'expected one Schnorr key-path signature using the default sighash')
    admission = json.loads(rpc('testmempoolaccept', json.dumps([tx.hex()])), parse_float=Decimal)[0]
    require(admission['allowed'] and admission['fees']['base'] == Decimal('0.00001000'),
            'baseline payment did not pass the expected Core fee and admission checks')
    rows = []
    for number, profile, aliases, pk_size, sig_size in PROFILES:
        name = provider_for(aliases)
        key = b'\xfc' + compact(len(PREFIX)) + PREFIX + compact(number)
        require(key not in fields, 'fixture field already exists')
        with oqs.Signature(name) as signer:
            enrolled = bytes(signer.generate_keypair())
            signature = bytes(signer.sign(digest(number, tx)))
        require((len(enrolled), len(signature)) == (pk_size, sig_size), 'unexpected provider widths')
        value = enrolled + signature
        field = compact(len(key)) + key + compact(len(value)) + value
        annotated = signed[:end] + field + signed[end:]
        archived = finalize(annotated, False)
        reopened, _ = global_map(archived)
        require(reopened.get(key) == value, f'{profile} approval changed during finalization')
        extracted = finalize(archived, True)
        require(extracted == tx, 'PQ annotation changed the extracted Bitcoin payment')
        retained = reopened[key]
        require(retained[:pk_size] == enrolled, 'archived key differs from independent enrollment')
        with oqs.Signature(name) as verifier:
            require(verifier.verify(digest(number, extracted), retained[pk_size:], enrolled), 'approval failed')
            other_locktime = extracted[:-1] + bytes([extracted[-1] ^ 1])
            require(not verifier.verify(digest(number, other_locktime), retained[pk_size:], enrolled),
                    'approval accepted a changed transaction locktime')
        delta = len(archived) - len(baseline)
        require(delta == len(field), 'unexplained change in finalized binary PSBT length')
        rows.append({'profile': profile, 'provider': name, 'public_key_bytes': len(enrolled),
                     'signature_bytes': len(signature), 'finalized_psbt_extra_bytes': delta,
                     'field_framing_bytes': delta - len(value), 'extracted_tx_extra_bytes': len(extracted) - len(tx),
                     'archived_approval_verified': True, 'changed_locktime_rejected': True})
    return {'result': 'PASS', 'core': json.loads(rpc('getnetworkinfo'))['subversion'],
            'txid': decoded['txid'], 'vsize': decoded['vsize'], 'raw_tx_bytes': len(tx),
            'baseline_finalized_psbt_bytes': len(baseline), 'fee_sat': 1000, 'profiles': rows,
            'scope': 'One confirmed regtest coin. The enrolled public key is independently trusted. Each profile approves the same already signed payment.',
            'verify_cmd': VERIFY}


def main():
    daemon = shutil.which('bitcoind')
    cli = shutil.which('bitcoin-cli')
    require(daemon and cli, 'Bitcoin Core binaries must be on PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-approval-') as temp:
        with socket.socket() as reservation:
            reservation.bind(('127.0.0.1', 0))
            port = reservation.getsockname()[1]
        common = ['-regtest', f'-datadir={Path(temp)}', f'-rpcport={port}']
        node = subprocess.Popen([daemon, *common, '-listen=0', '-discover=0', '-dnsseed=0', '-printtoconsole=0'])

        def rpc(method, *args, wallet=False):
            opts = ['-rpcwallet=surveyor'] if wallet else []
            return subprocess.check_output([cli, *common, '-rpcwait', '-rpcwaittimeout=30', *opts, method, *args],
                                           text=True, timeout=90).strip()

        try:
            rpc('getblockchaininfo')
            report = run_fixture(rpc)
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()
        print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
