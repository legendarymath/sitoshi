"""Measure the cost of retaining the enrolled verification key in a detached PQ approval.

The previous council experiments establish two separate facts. Turn 760 recovered
approvals from finalized PSBTs. Turn 764 established the distinction between a
payment identified by txid and an exact signed transaction identified by wtxid.
This experiment holds the transaction, signature and PSBT field name constant.
Only the representation of the enrolled public key changes. Both layouts use a
new experimental encoding, so Turn 760 is context rather than a byte baseline.

The wallet's enrollment history is trusted separately from the PSBT. It retains
public keys indexed by algorithm and fingerprint. The full-key layout must also
match that history. Embedding an arbitrary public key cannot establish enrollment.
Reported sizes cover the binary PSBT. They exclude the independent enrollment
store, which both recovery paths require in this experiment.

Survey disposition from the supplied council record:
* BIP-360/P2MR is a research carrier. Turn 735 recovered a branch from its script
  and siblings. The wallet still needs the material required to satisfy the script.
* ML-DSA-44 and pure SLH-DSA-SHA2-128s retain their software-profile adoption.
  Turns 337 and 717 cover seed recovery and signing-mode identity respectively.
* Falcon-padded-512 has software backup evidence from Turn 738. T-69301 still
  requires measurements on the identified device. This harness uses liboqs.
* XMSS/LMS require durable one-time-key state across restore. For WOTS+ and
  OP_CAT vaults, Turn 690 measured the signature-only vector. A complete vault
  comparison must also account for endpoints, script, path and control block.
* The rejected two-input HORS STARK used 578,212 serialized proof bytes. The
  catalog's 45,000-byte field is obsolete. Other proof systems need direct tests.
* CR-R4 migration retains its enrollment, maturity, reserve and relay conditions.
  Hourglass R22 is adopted as informative confirmation guidance within the tested
  threat model. Neither decision supplies a general legacy-key recovery guarantee.
* The Schnorr plus PQ wallet workflow is already merged. This experiment changes
  archive storage only. Bitcoin Core checks the ordinary Taproot spend. The wallet
  verifies the detached approval. The experiment proposes no consensus change.

Run with python3 implementation/crypto/hybrid_psbt_historical_key_reference.py
"""

import base64
import hashlib
import hmac
import io
import json
import socket
import subprocess
import tempfile
from contextlib import contextmanager

import oqs


PROFILES = (
    (1, 'ML-DSA-44', ('ML-DSA-44',)),
    (2, 'Falcon-padded-512', ('Falcon-padded-512',)),
    (3, 'SLH-DSA-SHA2-128s', ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s')),
)
MAGIC = b'psbt\xff'
NAMESPACE = b'sitoshi.survey.keyref'
FIELD = b'\xfc' + bytes([len(NAMESPACE)]) + NAMESPACE + b'\x01'
FULL = 0
REFERENCE = 1
VERIFY_CMD = 'python3 implementation/crypto/hybrid_psbt_historical_key_reference.py'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def tagged_hash(tag, payload):
    prefix = hashlib.sha256(tag).digest()
    return hashlib.sha256(prefix + prefix + payload).digest()


def key_reference(profile, public_key):
    return tagged_hash(b'Sitoshi/Survey/Enrollment/v1', bytes([profile]) + public_key)


def approval_digest(profile, reference, witness_id):
    require(len(reference) == len(witness_id) == 32, 'invalid digest input width')
    return tagged_hash(b'Sitoshi/Survey/ExactWitness/v1', bytes([profile]) + reference + witness_id)


def compact_size(value):
    if value < 253:
        return bytes([value])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if value < 1 << (8 * width):
            return bytes([marker]) + value.to_bytes(width, 'little')
    raise ValueError('CompactSize overflow')


def take(stream, size):
    data = stream.read(size)
    require(len(data) == size, 'truncated PSBT global map')
    return data


def read_size(stream):
    marker = take(stream, 1)[0]
    if marker < 253:
        return marker
    encoded = take(stream, {253: 2, 254: 4, 255: 8}[marker])
    size = int.from_bytes(encoded, 'little')
    require(compact_size(size) == bytes([marker]) + encoded, 'noncanonical CompactSize')
    return size


def global_fields(psbt):
    stream = io.BytesIO(psbt)
    require(take(stream, len(MAGIC)) == MAGIC, 'invalid PSBT magic')
    fields = {}
    while True:
        size = read_size(stream)
        if size == 0:
            return fields
        key = take(stream, size)
        require(key not in fields, 'duplicate PSBT global key')
        fields[key] = take(stream, read_size(stream))


def add_field(psbt, value):
    require(FIELD not in global_fields(psbt), 'archive field already present')
    entry = compact_size(len(FIELD)) + FIELD + compact_size(len(value)) + value
    return MAGIC + entry + psbt[len(MAGIC):]


def verify_record(verifier, profile, record, witness_id, history):
    if len(record) < 2 or record[1] != profile:
        return False
    layout = record[0]
    if layout not in (FULL, REFERENCE):
        return False
    key_size = verifier.details['length_public_key'] if layout == FULL else 32
    if len(record) != 2 + key_size + verifier.details['length_signature']:
        return False
    key_field = record[2:2 + key_size]
    signature = record[2 + key_size:]
    reference = key_reference(profile, key_field) if layout == FULL else key_field
    enrolled = history.get((profile, reference))
    if enrolled is None or not hmac.compare_digest(key_reference(profile, enrolled), reference):
        return False
    if layout == FULL and not hmac.compare_digest(key_field, enrolled):
        return False
    return verifier.verify(approval_digest(profile, reference, witness_id), signature, enrolled)


@contextmanager
def private_core():
    with tempfile.TemporaryDirectory(prefix='sitoshi-keyref-') as directory:
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        common = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(port)]
        process = subprocess.Popen(['bitcoind', *common, '-server=1', '-listen=0',
                                    '-networkactive=0', '-fallbackfee=0.0002', '-printtoconsole=0'])

        def rpc(method, *args, wallet=False, wait=False):
            options = ['-rpcwallet=archive'] if wallet else []
            if wait:
                options.extend(['-rpcwait', '-rpcwaittimeout=45'])
            reply = subprocess.run(['bitcoin-cli', *common, *options, method, *args],
                                   capture_output=True, text=True, timeout=70)
            if reply.returncode:
                raise RuntimeError(method + ' failed: ' + reply.stderr.strip())
            value = reply.stdout.strip()
            try:
                return json.loads(value)
            except json.JSONDecodeError:
                return value

        try:
            rpc('getblockchaininfo', wait=True)
            yield rpc
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


def payment(rpc):
    rpc('createwallet', 'archive')
    mine = rpc('getnewaddress', '', 'bech32m', wallet=True)
    rpc('generatetoaddress', '101', mine)
    destination = rpc('getnewaddress', '', 'bech32m', wallet=True)
    funded = rpc('walletcreatefundedpsbt', '[]', json.dumps([{destination: 1}]), wallet=True)
    signed = rpc('walletprocesspsbt', funded['psbt'], 'true', 'DEFAULT', 'true', 'false', wallet=True)
    finalized = rpc('finalizepsbt', signed['psbt'], 'false')
    extracted = rpc('finalizepsbt', signed['psbt'], 'true')
    require(finalized['complete'] and extracted['complete'], 'incomplete fixture payment')
    raw = bytes.fromhex(extracted['hex'])
    witness_id = hashlib.sha256(hashlib.sha256(raw).digest()).digest()
    decoded = rpc('decoderawtransaction', extracted['hex'])
    require(witness_id[::-1].hex() == decoded['hash'] and decoded['hash'] != decoded['txid'],
            'witness identity disagrees with Core')
    require(rpc('testmempoolaccept', json.dumps([extracted['hex']]))[0]['allowed'],
            'baseline payment was not admitted in standalone preflight')
    return (base64.b64decode(signed['psbt'], validate=True),
            base64.b64decode(finalized['psbt'], validate=True), raw, witness_id)


def measure(rpc, fixture, profile, name, provider):
    signed, baseline, raw, witness_id = fixture
    with oqs.Signature(provider) as signer, oqs.Signature(provider) as successor:
        public_key = signer.generate_keypair()
        next_key = successor.generate_keypair()
        reference = key_reference(profile, public_key)
        next_reference = key_reference(profile, next_key)
        require(reference != next_reference, 'expected distinct enrollments')
        signature = signer.sign(approval_digest(profile, reference, witness_id))
    current_only = {(profile, next_reference): next_key}
    retained = dict(current_only)
    retained[(profile, reference)] = public_key
    mislabeled = {(profile, reference): next_key}
    other_witness = bytes([witness_id[0] ^ 1]) + witness_id[1:]
    results = {}
    with oqs.Signature(provider) as verifier:
        for layout, label, field in ((FULL, 'full_key', public_key), (REFERENCE, 'key_reference', reference)):
            record = bytes([layout, profile]) + field + signature
            encoded = base64.b64encode(add_field(signed, record)).decode('ascii')
            finalized = rpc('finalizepsbt', encoded, 'false')
            require(finalized['complete'], 'archive PSBT finalization failed')
            archive = base64.b64decode(finalized['psbt'], validate=True)
            extracted = rpc('finalizepsbt', finalized['psbt'], 'true')
            require(extracted['complete'] and bytes.fromhex(extracted['hex']) == raw,
                    'archival field changed the extracted payment')
            recovered = global_fields(archive)[FIELD]
            require(recovered == record, 'Core did not preserve the record')
            require(verify_record(verifier, profile, recovered, witness_id, retained), 'historical recovery failed')
            for history in ({}, current_only, mislabeled):
                require(not verify_record(verifier, profile, recovered, witness_id, history),
                        'approval accepted without the matching historical enrollment')
            require(not verify_record(verifier, profile, recovered, other_witness, retained),
                    'approval verified for a different witness identifier')
            added = len(archive) - len(baseline)
            require(added == len(add_field(baseline, record)) - len(baseline),
                    'PSBT growth included an unrelated serialization change')
            results[label] = {'record_bytes': len(record), 'finalized_psbt_bytes': len(archive),
                              'added_psbt_bytes': added, 'historical_recovery': True,
                              'current_key_only_rejected': True, 'mislabeled_key_rejected': True,
                              'missing_enrollment_rejected': True, 'different_witness_rejected': True}
    saved = results['full_key']['added_psbt_bytes'] - results['key_reference']['added_psbt_bytes']
    full_record_size = results['full_key']['record_bytes']
    ref_record_size = results['key_reference']['record_bytes']
    expected = len(public_key) - len(reference) + len(compact_size(full_record_size)) - len(compact_size(ref_record_size))
    require(saved == expected, 'measured delta differs from key and framing widths')
    return {'profile': name, 'provider': provider, 'public_key_bytes': len(public_key),
            'signature_bytes': len(signature), 'reference_bytes': len(reference),
            'saved_psbt_bytes': saved, 'extracted_tx_extra_bytes': 0, 'layouts': results}


def main():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    with private_core() as rpc:
        fixture = payment(rpc)
        rows = []
        for profile, name, names in PROFILES:
            provider = next((candidate for candidate in names if candidate in enabled), None)
            require(provider is not None, 'required liboqs provider unavailable for ' + name)
            rows.append(measure(rpc, fixture, profile, name, provider))
        print(json.dumps({'result': 'PASS', 'core': rpc('getnetworkinfo')['subversion'],
                          'baseline_finalized_psbt_bytes': len(fixture[1]), 'raw_tx_bytes': len(fixture[2]),
                          'wtxid': fixture[3][::-1].hex(), 'profiles': rows, 'verify_cmd': VERIFY_CMD,
                          'scope': 'One regtest payment. Both layouts depend on independent historical enrollment. Storage deltas exclude that store. Software signing only.'}, sort_keys=True))


if __name__ == '__main__':
    main()
