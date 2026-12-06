"""Check the public Merkle data needed after signer loss. Run with --archive to record a passing replay."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import socket
import struct
import subprocess
import sys
import tempfile
from decimal import Decimal

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798, 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
INTERNAL = bytes.fromhex('50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0')
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
MARK = '// release-0413-recovery-leaf-backup-v1'


def digest(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    prefix = digest(tag.encode('ascii'))
    return digest(prefix + prefix + data)


def short_item(data):
    if len(data) >= 253:
        raise ValueError('fixture requires a one-byte CompactSize')
    return bytes([len(data)]) + data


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
    s = (slope*slope-x-u) % P
    return s, (slope*(x-s)-y) % P


def tweak_point(tweak):
    x = int.from_bytes(INTERNAL, 'big')
    y = pow((x**3+7) % P, (P+1)//4, P)
    assert y*y % P == (x**3+7) % P and tweak < N
    point = (x, y if y % 2 == 0 else P-y)
    base = G
    while tweak:
        if tweak & 1:
            point = add(point, base)
        base = add(base, base)
        tweak >>= 1
    assert point is not None
    return point


def leaf(script):
    return tagged('TapLeaf', b'\xc0' + short_item(script))


def reopen(script, sibling):
    assert len(sibling) == 32
    branch = tagged('TapBranch', b''.join(sorted([leaf(script), sibling])))
    x, y = tweak_point(int.from_bytes(tagged('TapTweak', INTERNAL + branch), 'big'))
    return b'\x51\x20' + x.to_bytes(32, 'big'), bytes([0xc0 | (y & 1)]) + INTERNAL + sibling


def recovery_material(index):
    # Public, deterministic test vectors only. The fixture isolates the BIP341 opening.
    preimage = digest(b'recovery fixture/' + bytes([index]))
    return preimage, b'\xa8\x20' + digest(preimage) + b'\x87'


def spend(outpoint, sats, witness):
    txid, index = outpoint
    vin = bytes.fromhex(txid)[::-1] + struct.pack('<I', index) + b'\x00' + b'\xff'*4
    script_pubkey = b'\x00\x14' + digest(b'fixture destination')[:20]
    vout = struct.pack('<Q', sats-1000) + short_item(script_pubkey)
    stack = bytes([len(witness)]) + b''.join(short_item(item) for item in witness)
    return (struct.pack('<I', 2) + b'\x00\x01\x01' + vin + b'\x01' + vout + stack + bytes(4)).hex()


def core_panel(tmp):
    with socket.socket() as listener:
        listener.bind(('127.0.0.1', 0))
        port = listener.getsockname()[1]
    options = ['-regtest', '-datadir=' + str(tmp), '-rpcport=' + str(port)]
    node = subprocess.Popen(['bitcoind', *options, '-server=1', '-listen=0', '-dnsseed=0', '-discover=0', '-printtoconsole=0'], stdout=subprocess.DEVNULL)

    def rpc(*args):
        return subprocess.check_output(['bitcoin-cli', *options, '-rpcwait', '-rpcwaittimeout=30', *map(str, args)], text=True, timeout=90).strip()

    try:
        core_version = json.loads(rpc('getnetworkinfo'))['subversion']
        records = []
        for index in range(4):
            _, recovery_script = recovery_material(index)
            sibling = leaf(b'\x6a\x20' + digest(b'opaque sibling fixture/' + bytes([index])))
            output, _ = reopen(recovery_script, sibling)
            address = json.loads(rpc('decodescript', output.hex()))['address']
            blockhash = json.loads(rpc('generatetoaddress', 1, address))[0]
            cb = json.loads(rpc('getblock', blockhash, 2), parse_float=Decimal)['tx'][0]
            dest, = [v for v in cb['vout'] if v['scriptPubKey']['hex'] == output.hex()]
            records.append((index, sibling.hex(), cb['txid'], dest['n'], int(dest['value']*100000000)))
        rpc('generatetoaddress', 101, address)
        # Exercise restoration through a serialized watch-only record. Locator and value are chain metadata.
        backup = json.dumps(records)
        del records, sibling, recovery_script, output
        restored = json.loads(backup)
        counts = dict(accepted=0, changed_sibling_rejected=0, changed_parity_rejected=0, wrong_preimage_rejected=0)
        for index, saved, txid, n, sats in restored:
            preimage, script = recovery_material(index)
            output, control = reopen(script, bytes.fromhex(saved))
            utxo = json.loads(rpc('gettxout', txid, n))
            assert output.hex() == utxo['scriptPubKey']['hex'] and len(control) == 65
            other = bytes.fromhex(restored[(index+1) % len(restored)][1])
            _, other_control = reopen(script, other)
            cases = [ ('accepted', preimage, control, True), ('changed_sibling_rejected', preimage, other_control, False), ('changed_parity_rejected', preimage, bytes([control[0]^1])+control[1:], False), ('wrong_preimage_rejected', digest(preimage), control, False)]
            for label, opening, path, expected in cases:
                raw = spend((txid, n), sats, [opening, script, path])
                verdict, = json.loads(rpc('testmempoolaccept', json.dumps([raw])))
                assert verdict.get('allowed') is expected, (label, verdict)
                counts[label] += 1
        assert all(n == 4 for n in counts.values())
        return {'core': core_version, 'panel': counts, 'sibling_B': 32, 'control_block_B': 65}
    finally:
        if node.poll() is None:
            try:
                rpc('stop')
                node.wait(timeout=20)
            except (OSError, subprocess.SubprocessError):
                node.terminate()
                node.wait(timeout=20)


def ordering():
    # Bits denote independently durable, validated records indexed by the funding plan.
    width = 4
    saved, funded, batch = z3.BitVecs('saved funded batch', width)
    invariant = funded & ~saved == 0
    covered = batch & ~saved == 0
    checks = {}

    def check(name, expected, *constraints):
        solver = z3.Solver()
        solver.add(*constraints)
        result = solver.check()
        assert result == expected, (name, result)
        checks[name] = str(result)

    check('empty_start', z3.unsat, funded == 0, saved == 0, z3.Not(invariant))
    check('persist_exact_records', z3.unsat, invariant, funded & ~(saved | batch) != 0)
    check('release_covered_batch', z3.unsat, invariant, covered, (funded | batch) & ~saved != 0)
    volatile_before, volatile_after = z3.BitVecs('volatile_before volatile_after', width)
    check('loss_of_all_signer_state', z3.unsat, invariant, volatile_before != 0, volatile_after == 0, funded & ~(saved | volatile_after) != 0)
    check('whole_batch_can_fund', z3.sat, funded == 0, saved == 15, batch == 15, covered)
    check('one_receipt_for_partial_batch', z3.sat, invariant, funded == 0, saved == 1, batch == 3, batch & saved != 0, (funded | batch) & ~saved != 0)
    return checks


def check_public():
    releases = ROOT / 'specs/releases'
    manifest = (releases/'SHA256SUMS.txt').read_text(encoding='utf-8-sig')
    rows = {}
    for line in manifest.splitlines():
        sha = re.search(r'\b[0-9a-fA-F]{64}\b', line)
        pdf = re.search(r'Sitoshi-PQ-BTC-v\d+\.\d+\.pdf', line)
        if sha and pdf:
            name = pdf.group()
            assert name not in rows
            rows[name] = sha.group().lower()
    expected = {p.name for p in releases.glob('Sitoshi-PQ-BTC-v*.pdf')}
    assert expected == set(rows) and rows.get('Sitoshi-PQ-BTC-v0.7.pdf') == V07
    for name, sha in rows.items():
        assert digest((releases/name).read_bytes()).hex() == sha, name
    return len(rows)


def archive(tmp, core):
    original = DRAFT.read_bytes()
    if MARK.encode() in original:
        return 'entry already present'
    section = f'''\n{MARK}
== Restoring the second leaf after signer loss

SIT-BIP-0413 R8.4 gives each one-time output a stateless recovery leaf. A replacement wallet needs the script and its opening in the funded tree. For a two-leaf tree with a known internal key and a reproducible recovery script, an independently retained 32-byte sibling hash sufficed to reconstruct the 65-byte control block, including its parity bit. The 32 bytes count only the sibling. The wallet also needs a way to associate the record with the output, restore the recovery credentials, and identify the script.

Bitcoin Core {core.strip('/')} accepted all four reconstructed spends on regtest. It rejected four substitutions of a different sibling, four parity changes and four incorrect preimages. The fixture used a hash-preimage recovery script to exercise Bitcoin Core's deployed Taproot rules. PQ authorization and recovery-key availability require separate evidence.

A four-output Z3 model preserved recovery coverage when the wallet checked every requested output against independently durable, validated backup records before releasing the funding batch. A receipt covering only the first of two outputs left the second uncovered. The result assumes the saved records survive signer loss. Independent Red-Team review of R8.4 remains open.
'''
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        candidate = Path(f.name)
    try:
        candidate.write_bytes(original + section.encode('utf-8'))
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(tmp/'private-proof.pdf')], check=True, timeout=180)
        if DRAFT.read_bytes() != original:
            raise RuntimeError('archival draft changed during private compile')
        os.chmod(candidate, DRAFT.stat().st_mode)
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'entry added after private compile'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    r84 = ROOT/'specs/drafts/sit_bip_0413_r8_4_rollback_witness_epoch_recovery.py'
    replay = subprocess.run([sys.executable, str(r84)], cwd=ROOT, text=True, stdout=subprocess.PIPE, check=True, timeout=120)
    passed = [line for line in replay.stdout.splitlines() if line.startswith('PASS: R8.4')]
    assert len(passed) == 1 and '2477 states' in passed[0], replay.stdout[-2000:]
    results = {'R84_replay': passed[0], 'z3_checks': ordering(), 'public_pdfs_verified': check_public()}
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        data = tmp/'node'
        data.mkdir()
        results.update(core_panel(data))
        if args.archive:
            results['draft'] = archive(tmp, results['core'])
    results['status'] = 'PASS'
    print(json.dumps(results, sort_keys=True))


if __name__ == '__main__':
    main()
