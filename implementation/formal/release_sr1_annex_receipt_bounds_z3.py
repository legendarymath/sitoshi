"""Reconcile the T1093 producer receipt with the T1101 Bitcoin Core carriage receipt.

The historical sizes and digests below are transcribed from the two RunPod
receipts. Fresh Core decodes test the wire accounting. They use synthetic
witness bytes and make no cryptographic or historical transaction claim.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
V07 = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
V07_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
PRODUCER_BYTES = 3069318
PRODUCER_SHA = '77ba1bfdf2f9a017b0dcb4d3e9632e7b015d36ec6f47af8d251409a49e35ce6b'
REPLAY_SHA = 'b589125141f4354dab0a1550cb37ef1e4822e3d4ab771be0bbf733fbc8056422'
ORDINARY = (162, 444)
CARRIAGE = (3068910, 3069192)
MARKER = '// release-sr1-annex-receipt-bounds-v1'


def check(value, message):
    if not value:
        raise ValueError(message)


def stripped_size(row):
    size, weight = row
    base, remainder = divmod(weight - size, 3)
    check(remainder == 0 and 0 < base <= size, 'invalid BIP-141 size/weight pair')
    return base


def formal_bounds():
    base = stripped_size(CARRIAGE)
    check(base == stripped_size(ORDINARY) == 94, 'historical stripped-size mismatch')
    check(PRODUCER_SHA != REPLAY_SHA, 'the two receipts identify the same bytes')
    proof, extra, sig = z3.Ints('proof extra sig')
    annex = 1 + extra + proof
    prefix = z3.If(annex < 253, 1, z3.If(annex <= 65535, 3, z3.If(annex <= 4294967295, 5, 9)))
    # Marker/flag, two-item count, signature length prefix, signature,
    # annex length prefix, annex. The annex includes its 0x50 marker.
    size = base + 2 + 1 + 1 + sig + prefix + annex
    common = [proof >= 0, extra >= 0, z3.Or(sig == 64, sig == 65), size == CARRIAGE[0], 3 * base + size == CARRIAGE[1]]
    cap = CARRIAGE[0] - base - (2 + 1 + 1 + 64 + 5 + 1)
    results = {}

    def query(label, expected, *conditions):
        solver = z3.Solver()
        solver.add(*common, *conditions)
        result = solver.check()
        check(result == expected, f'{label}: {result}')
        results[label] = str(result)

    query('non_five_byte_annex_length', z3.unsat, prefix != 5)
    query('more_than_cap_with_any_extra_framing', z3.unsat, proof > cap)
    query('cap_with_default_sighash_and_no_extra_framing', z3.sat, proof == cap, sig == 64, extra == 0)
    query('cap_with_explicit_sighash', z3.unsat, proof == cap, sig == 65)
    query('one_less_with_explicit_sighash', z3.sat, proof == cap - 1, sig == 65, extra == 0)
    query('turn_1093_producer_length_fits', z3.unsat, proof == PRODUCER_BYTES)
    check(cap == 3068742 and PRODUCER_BYTES - cap == 576, 'unexpected receipt geometry')
    return cap, results


def compact(n):
    for maximum, tag, width in ((252, b'', 1), (65535, b'\xfd', 2), (4294967295, b'\xfe', 4)):
        if n <= maximum:
            return tag + n.to_bytes(width, 'little')
    return b'\xff' + n.to_bytes(8, 'little')


def item(raw):
    return compact(len(raw)) + raw


def fixture(sig_len, payload_len):
    version = (2).to_bytes(4, 'little')
    txin = b'\x11' * 32 + bytes(4) + b'\x00' + b'\xff' * 4
    script = b'\x51\x20' + b'\x22' * 32
    txout = (1000).to_bytes(8, 'little') + item(script)
    body = b'\x01' + txin + b'\x01' + txout
    sig = b'\x33' * 64 + (b'\x01' if sig_len == 65 else b'')
    witness = b'\x01' + item(sig) if payload_len is None else b'\x02' + item(sig) + item(b'\x50' + bytes(payload_len))
    return version + b'\x00\x01' + body + witness + bytes(4)


def core_checks(cap):
    cases = [(64, None), (64, 251), (64, 252), (64, 65534), (64, 65535), (64, cap), (65, cap - 1), (64, PRODUCER_BYTES)]
    rows = []
    with tempfile.TemporaryDirectory(prefix='sr1-wire-core-') as folder:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        opts = ['-regtest', f'-datadir={folder}', f'-rpcport={port}']
        cli = ['bitcoin-cli', *opts]
        node = subprocess.Popen(['bitcoind', *opts, '-server=1', '-listen=0', '-networkactive=0', '-printtoconsole=0'], stdout=subprocess.DEVNULL)
        try:
            subprocess.run([*cli, '-rpcwait', '-rpcwaittimeout=30', 'getblockchaininfo'], check=True, capture_output=True, timeout=40)
            for sig_len, payload in cases:
                raw = fixture(sig_len, payload)
                reply = subprocess.run([*cli, '-stdin', 'decoderawtransaction'], input=raw.hex() + '\n', text=True, capture_output=True, check=True, timeout=60)
                tx = json.loads(reply.stdout)
                witness = tx['vin'][0]['txinwitness']
                check(len(witness) == (1 if payload is None else 2), 'Core witness item count')
                check(len(bytes.fromhex(witness[0])) == sig_len, 'Core signature field length')
                if payload is not None:
                    check(witness[1].startswith('50') and len(witness[1]) == 2 * (payload + 1), 'Core annex field length')
                check(tx['size'] == len(raw) and stripped_size((tx['size'], tx['weight'])) == 94, 'Core size or weight mismatch')
                check(tx['vsize'] == (tx['weight'] + 3) // 4, 'Core vsize mismatch')
                rows.append({'sig_bytes': sig_len, 'synthetic_payload_bytes': payload, 'size': tx['size'], 'weight': tx['weight'], 'txid': tx['txid'], 'wtxid': tx['hash']})
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()
    check(len({r['txid'] for r in rows}) == 1 and len({r['wtxid'] for r in rows}) == len(rows), 'witness identity controls')
    sizes = {(r['sig_bytes'], r['synthetic_payload_bytes']): (r['size'], r['weight']) for r in rows}
    check(sizes[(64, None)] == ORDINARY, 'ordinary structural replay')
    check(sizes[(64, cap)] == sizes[(65, cap - 1)] == CARRIAGE, 'annex structural replay')
    check(sizes[(64, PRODUCER_BYTES)] == (3069486, 3069768), 'larger producer control')
    for lower, upper in ((251, 252), (65534, 65535)):
        check(sizes[(64, upper)][0] - sizes[(64, lower)][0] == 3, 'CompactSize transition')
    return rows


def replay_original():
    script = Path(__file__).with_name('release_ots_key_reference_scope_z3.py')
    run = subprocess.run([sys.executable, str(script)], cwd=ROOT, capture_output=True, text=True, check=True, timeout=120)
    for line in reversed(run.stdout.splitlines()):
        try:
            row = json.loads(line)
        except ValueError:
            continue
        if isinstance(row, dict) and row.get('inputs') == 16 and row.get('distinct_fixture_digests') == 16 and row.get('admitted_key_counts_for_distinct_digests') == [16]:
            return {'script': script.name, 'inputs': 16, 'admitted_key_counts': [16]}
    raise ValueError('Turn 1102 historical key-reference receipt fields did not reproduce')


def archive(cap):
    section = f'''{MARKER}
== Which seed proof did Bitcoin Core carry?

Turn 1093 measured a 3,069,318-byte SR-1 master-HMAC opening and a median verification time of 298.068285 ms across five fresh verifier processes on one pinned core. Its proof digest begins `77ba1bfd`. Turn 1101 used a fresh producer run. The receiving Bitcoin Core node returned an annex proof whose digest begins `b5891251`. Schnorr authorized that payment. Default relay rejected it with `tx-size`, and the receiving node accepted the mined block.

The ordinary and annex transactions in Turn 1101 had the same transaction ID. Their serialized sizes were 162 and 3,068,910 bytes and their weights were 444 and 3,069,192 WU. Both pairs imply a stripped size of 94 bytes under BIP-141. For a two-item key-path witness, a 64-byte signature and the required annex framing leave at most {cap:,} bytes for the embedded proof. A 65-byte signature or further framing reduces that allowance. The difference from the Turn 1093 proof is at least {PRODUCER_BYTES - cap} bytes. The exact Turn 1101 proof length requires its producer receipt or payload. Bitcoin Core decode controls reproduce the wire sizes with synthetic witnesses. Seed-based spend eligibility and quantum soundness remain open.
'''
    original = DRAFT.read_bytes()
    addition = section.encode('utf-8')
    if MARKER.encode() in original:
        check(addition in original, 'conflicting archival section')
        return hashlib.sha256(original).hexdigest()
    candidate = original.rstrip(b'\r\n') + b'\n\n' + addition
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
        source = Path(out.name)
    try:
        source.write_bytes(candidate)
        with tempfile.TemporaryDirectory(prefix='sr1-wire-typst-') as directory:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(Path(directory) / 'check.pdf')], cwd=ROOT, check=True, timeout=120)
        shutil.copymode(DRAFT, source)
        check(DRAFT.read_bytes() == original, 'archival source changed during compile')
        os.replace(source, DRAFT)
    finally:
        source.unlink(missing_ok=True)
    return hashlib.sha256(candidate).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    check(hashlib.sha256(V07.read_bytes()).hexdigest() == V07_SHA, 'public v0.7 digest mismatch')
    cap, proofs = formal_bounds()
    decodes = core_checks(cap)
    historical = replay_original()
    result = {'status': 'PASS', 'z3_version': z3.get_version_string(), 'core_version': subprocess.check_output(['bitcoind', '--version'], text=True).splitlines()[0], 'turn_1093_proof_sha256': PRODUCER_SHA, 'turn_1101_replayed_proof_sha256': REPLAY_SHA, 'historical_stripped_bytes': 94, 'max_embedded_proof_bytes': cap, 'minimum_difference_from_turn_1093': PRODUCER_BYTES - cap, 'formal_checks': proofs, 'fresh_core_synthetic_decodes': decodes, 'historical_formal_replay': historical, 'public_v07_sha256': V07_SHA}
    if args.archive:
        result['archival_typst_sha256'] = archive(cap)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
