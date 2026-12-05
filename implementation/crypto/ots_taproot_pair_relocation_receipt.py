"""Measure relocation of an already signed SINGLE|ANYONECANPAY pair on a private regtest."""
import hashlib
import itertools
import json
import socket
import subprocess
import tempfile
from dataclasses import dataclass
from decimal import Decimal
from pathlib import Path


COIN = 100_000_000
SEQUENCE = 0xfffffffd
SPONSOR_FEE = 2_000


def little(value, length):
    return value.to_bytes(length, 'little')


def count(value):
    # Every vector and byte string serialized by this fixture fits the one-byte form.
    if not 0 <= value < 253:
        raise ValueError('fixture exceeds single-byte CompactSize range')
    return bytes([value])


def varbytes(data):
    return count(len(data)) + data


@dataclass(frozen=True)
class Pair:
    outpoint: bytes
    value: int
    payment: int
    recipient: bytes

    def output(self):
        return little(self.payment, 8) + varbytes(self.recipient)


def transaction(pairs, signatures=None, outputs=None, locktime=0):
    if outputs is None:
        outputs = [p.output() for p in pairs]
    body = count(len(pairs)) + b''.join(p.outpoint + b'\x00' + little(SEQUENCE, 4) for p in pairs)
    body += count(len(outputs)) + b''.join(outputs)
    version = little(2, 4)
    if signatures is None:
        return version + body + little(locktime, 4)
    if len(signatures) != len(pairs):
        raise ValueError('one witness required per input')
    witnesses = b''.join(b'\x01' + varbytes(sig) for sig in signatures)
    return version + b'\x00\x01' + body + witnesses + little(locktime, 4)


def run(datadir, port):
    flags = ['-regtest', f'-datadir={datadir}', f'-rpcport={port}']

    def rpc(method, *args, wallet=False, wait=False):
        cmd = ['bitcoin-cli', *flags]
        if wait:
            cmd.extend(['-rpcwait', '-rpcwaittimeout=30'])
        if wallet:
            cmd.append('-rpcwallet=relocation')
        cmd += [method, *[str(a) for a in args]]
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=45)
        if proc.returncode:
            raise RuntimeError(f'{method}: {proc.stderr.strip()}')
        result = proc.stdout.strip()
        try:
            return json.loads(result)
        except json.JSONDecodeError:
            return result

    def address():
        return rpc('getnewaddress', '', 'bech32m', wallet=True)

    def new_coin(owner=False):
        source = address()
        block_hash = rpc('generatetoaddress', 1, source)[0]
        coinbase = rpc('getblock', block_hash, 2)['tx'][0]
        utxo = next(o for o in coinbase['vout'] if o['scriptPubKey'].get('address') == source)
        value = int(Decimal(str(utxo['value'])) * COIN)
        outpoint = bytes.fromhex(coinbase['txid'])[::-1] + little(utxo['n'], 4)
        recipient = bytes.fromhex(rpc('getaddressinfo', address(), wallet=True)['scriptPubKey'])
        assert recipient[:2] == bytes.fromhex('5120') and len(recipient) == 34
        return Pair(outpoint, value, value if owner else value - SPONSOR_FEE, recipient)

    def sign(pairs):
        reply = rpc('signrawtransactionwithwallet', transaction(pairs).hex(), '[]', 'SINGLE|ANYONECANPAY', wallet=True)
        assert reply['complete'], reply.get('errors')
        decoded = rpc('decoderawtransaction', reply['hex'])
        witnesses = [v['txinwitness'] for v in decoded['vin']]
        assert all(len(w) == 1 for w in witnesses)
        signatures = [bytes.fromhex(w[0]) for w in witnesses]
        assert all(len(sig) == 65 and sig[-1] == 0x83 for sig in signatures)
        assert transaction(pairs, signatures).hex() == reply['hex']
        return signatures

    def assess(pairs, signatures, outputs=None, locktime=0, expect_valid=True):
        raw = transaction(pairs, signatures, outputs, locktime)
        row = rpc('testmempoolaccept', json.dumps([raw.hex()]))[0]
        if not expect_valid:
            assert row.get('allowed') is False, row
            reason = ' '.join(str(row.get(k, '')) for k in ('reject-reason', 'reject-details'))
            assert any(s in reason.lower() for s in ('script', 'schnorr', 'signature')), row
            return reason.strip()
        assert row.get('allowed') is True, row
        stripped = len(transaction(pairs, outputs=outputs, locktime=locktime))
        weight = 3 * stripped + len(raw)
        assert row['vsize'] == (weight + 3) // 4
        fee = sum(p.value - p.payment for p in pairs)
        assert Decimal(str(row['fees']['base'])) * COIN == fee
        return {'inputs': len(pairs), 'weight_wu': weight, 'vsize': row['vsize'], 'fee_sat': fee}

    with open(Path(datadir) / 'daemon.log', 'w') as log:
        node = subprocess.Popen(['bitcoind', *flags, '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0', '-acceptnonstdtxn=0', '-persistmempool=0'], stdout=log, stderr=subprocess.STDOUT)
        try:
            assert rpc('getblockchaininfo', wait=True)['chain'] == 'regtest'
            version = rpc('getnetworkinfo')['subversion']
            rpc('createwallet', 'relocation')
            originals = [new_coin() for _ in range(3)] + [new_coin(owner=True)]
            replacement = new_coin()
            rpc('generatetoaddress', 100, address())
            owner = originals[-1]
            assert owner.payment == owner.value
            assert len({p.outpoint for p in [*originals, replacement]}) == 5
            original_sigs = sign(originals)
            owner_sig = original_sigs[-1]
            baseline = assess(originals, original_sigs)
            # The second wallet signing call sees only the replacement sponsor's outpoint.
            replacement_sig = sign([replacement])[0]
            receipts = {}
            for n in range(1, len(originals)):
                for sponsors in itertools.permutations(range(3), n):
                    for slot in range(n + 1):
                        order = [*sponsors[:slot], 3, *sponsors[slot:]]
                        sigs = [original_sigs[i] for i in order]
                        assert sigs[slot] == owner_sig
                        assess([originals[i] for i in order], sigs)
                        receipts[slot] = receipts.get(slot, 0) + 1
            rebuilt = [owner, replacement]
            sigs = [owner_sig, replacement_sig]
            fresh_first = assess(rebuilt, sigs)
            fresh_last = assess(rebuilt[::-1], sigs[::-1])
            assert fresh_first == fresh_last and fresh_first['fee_sat'] == SPONSOR_FEE
            # Both controls keep the sponsor's payment intact. The changed transactions
            # still balance and pay relay fees, so require a signature/script rejection.
            changed_amount = little(owner.payment - 1, 8) + varbytes(owner.recipient)
            changed_recipient = little(owner.payment, 8) + varbytes(originals[0].recipient)
            assert changed_recipient != owner.output()
            controls = {name: assess(rebuilt, sigs, [changed, replacement.output()], expect_valid=False)
                        for name, changed in [('paired_amount', changed_amount), ('paired_recipient', changed_recipient)]}
            controls['locktime'] = assess(rebuilt, sigs, locktime=1, expect_valid=False)
            assert rpc('getrawmempool') == []
            return {'status': 'PASS', 'core': version, 'path': 'P2TR key path', 'hash_type': '0x83',
                    'original_owner_slot': 3, 'owner_signature_sha256': hashlib.sha256(owner_sig).hexdigest(),
                    'original': baseline, 'accepted_original_pair_orders_by_owner_slot': receipts,
                    'replacement_sponsor_owner_slot_0': fresh_first, 'replacement_sponsor_owner_slot_1': fresh_last,
                    'original_cosigner_inputs_retained_in_replacement': 0, 'filler_pairs_in_replacement': 0,
                    'owner_input_sat': owner.value, 'owner_paired_output_sat': owner.payment,
                    'negative_controls': controls}
        finally:
            if node.poll() is None:
                try:
                    rpc('stop')
                    node.wait(timeout=15)
                except (RuntimeError, subprocess.TimeoutExpired):
                    node.terminate()
                    node.wait(timeout=15)


if __name__ == '__main__':
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        rpc_port = sock.getsockname()[1]
    with tempfile.TemporaryDirectory(prefix='sitoshi-ots-relocation-') as tmp:
        print(json.dumps(run(tmp, rpc_port), sort_keys=True))
