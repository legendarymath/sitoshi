from __future__ import annotations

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
RETENTION = ROOT / 'implementation/formal/release_confirmation_depth_retention_z3.py'
RETENTION_SHA = '2bac76382f6dc0953d80317c9a5d7eded9092056a1053b5520f823caa1ca9b7f'
VERIFY = 'python3 implementation/formal/release_hd_taptweak_root_modes_z3.py'
FIELD = 2**256 - 2**32 - 977
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798, 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
BIP86_INTERNAL = bytes.fromhex('cc8a4bc64d897bddc5fbc2f670f7a8ba0b386779106cf1223c6fc5d7cd6fc115')
BIP86_SCRIPT = '5120a60869f0dbcf1dc659c9cecbaf8050135ea9e8cdc487053f1dc6880949dc684c'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def tagged(tag, payload):
    prefix = hashlib.sha256(tag.encode('ascii')).digest() * 2
    return hashlib.sha256(prefix + payload).digest()


def add(left, right):
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    u, v = right
    if x == u and (y + v) % FIELD == 0:
        return None
    numerator, denominator = (3*x*x, 2*y) if left == right else (v-y, u-x)
    slope = numerator * pow(denominator, -1, FIELD) % FIELD
    result_x = (slope*slope - x - u) % FIELD
    return result_x, (slope * (x - result_x) - y) % FIELD


def public_multiple(scalar):
    point, result = G, None
    while scalar:
        if scalar & 1:
            result = add(result, point)
        point = add(point, point)
        scalar >>= 1
    return result


def output_script(key, root):
    require(len(key) == 32 and (root is None or len(root) == 32), 'invalid tweak input width')
    x = int.from_bytes(key, 'big')
    require(x < FIELD, 'noncanonical internal key')
    rhs = (x**3 + 7) % FIELD
    y = pow(rhs, (FIELD + 1)//4, FIELD)
    require(y*y % FIELD == rhs, 'internal key has no curve point')
    even_point = (x, FIELD-y if y & 1 else y)
    message = key if root is None else key + root
    tweak = int.from_bytes(tagged('TapTweak', message), 'big')
    require(tweak < ORDER, 'invalid tweak scalar')
    point = add(even_point, public_multiple(tweak))
    require(point is not None, 'invalid tweaked point')
    return '5120' + point[0].to_bytes(32, 'big').hex()


def pk_leaf(key):
    script = bytes([32]) + key + bytes([0xac])
    return tagged('TapLeaf', bytes([0xc0, len(script)]) + script)


def framing_proof():
    # A SHA-256 compression block is 64 bytes. Padding adds 0x80,
    # zero bytes, then the original 64-bit bit length. The two tag
    # digests occupy the first complete block in both modes.
    has_tree = z3.Bool('has_tree')
    total = 64 + 32 + z3.If(has_tree, 32, 0)
    blocks = (total + 9 + 63) / 64
    cases = {
        'unexpected_blocks_after_tag': blocks - 1 != z3.If(has_tree, 2, 1),
        'unexpected_sha_length_field': total * 8 != z3.If(has_tree, 1024, 768),
    }
    results = {}
    for name, discrepancy in cases.items():
        solver = z3.Solver()
        solver.add(discrepancy)
        result = solver.check()
        require(result == z3.unsat, name + ' returned ' + str(result))
        results[name] = str(result)
    return results


def compare_with_core(rpc):
    generator_key = G[0].to_bytes(32, 'big')
    leaves = [pk_leaf(key) for key in (BIP86_INTERNAL, generator_key)]
    branch = tagged('TapBranch', b''.join(sorted(leaves)))
    leaf_a = 'pk(' + BIP86_INTERNAL.hex() + ')'
    leaf_b = 'pk(' + generator_key.hex() + ')'
    forms = [('key_only', '', None), ('one_leaf', ',' + leaf_a, leaves[0]),
             ('two_leaves', ',{' + leaf_a + ',' + leaf_b + '}', branch),
             ('two_leaves_reversed', ',{' + leaf_b + ',' + leaf_a + '}', branch)]
    rows = []
    for key in (BIP86_INTERNAL, generator_key):
        scripts = {}
        for mode, suffix, merkle_root in forms:
            descriptor = 'tr(' + key.hex() + suffix + ')'
            info = json.loads(rpc('getdescriptorinfo', descriptor))
            addresses = json.loads(rpc('deriveaddresses', info['descriptor']))
            require(len(addresses) == 1, 'expected one fixture address')
            core_script = json.loads(rpc('validateaddress', addresses[0]))['scriptPubKey']
            require(output_script(key, merkle_root) == core_script, mode + ' differs from Core')
            scripts[mode] = core_script
        require(scripts['two_leaves'] == scripts['two_leaves_reversed'], 'branch ordering mismatch')
        zero_script = output_script(key, bytes(32))
        require(len({scripts['key_only'], scripts['one_leaf'], scripts['two_leaves'], zero_script}) == 4, 'fixture failed to distinguish the three tree modes and zero digest')
        if key == BIP86_INTERNAL:
            require(scripts['key_only'] == BIP86_SCRIPT, 'published BIP86 receiving script mismatch')
        rows.append({'internal_key': key.hex(), 'core_scripts': scripts, 'synthetic_zero_digest_script': zero_script})
    return rows


def core_replay():
    with tempfile.TemporaryDirectory(prefix='sitoshi-tweak-modes-') as data:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        flags = ['-regtest', '-datadir=' + data, '-rpcport=' + str(port)]
        cli = ['bitcoin-cli', *flags, '-rpcconnect=127.0.0.1']
        with tempfile.TemporaryFile() as log:
            node = subprocess.Popen(['bitcoind', *flags, '-server=1', '-listen=0', '-discover=0', '-dnsseed=0'], stdout=log, stderr=log)
            try:
                def rpc(*args):
                    return subprocess.check_output([*cli, *args], text=True, timeout=35).strip()
                rpc('-rpcwait', '-rpcwaittimeout=25', 'getblockchaininfo')
                version = json.loads(rpc('getnetworkinfo'))['subversion']
                return version, compare_with_core(rpc)
            finally:
                if node.poll() is None:
                    node.terminate()
                try:
                    node.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()


def stage(note):
    marker = b'// release-editor: hd-taptweak-root-modes-v1'
    old = DRAFT.read_bytes()
    section = marker + b'\n' + note.encode('utf-8') + b'\n'
    if marker in old:
        require(old.count(marker) == 1 and section in old, 'existing archival section differs')
        candidate = old
    else:
        candidate = old.rstrip(b'\r\n') + b'\n\n' + section
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        staged = Path(handle.name)
    try:
        staged.write_bytes(candidate)
        with tempfile.TemporaryDirectory(prefix='sitoshi-draft-check-') as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(tmp) / 'preview.pdf')], cwd=ROOT, check=True, timeout=90)
        require(DRAFT.read_bytes() == old, 'draft changed during verification')
        if candidate == old:
            return 'already present'
        shutil.copymode(DRAFT, staged)
        os.replace(staged, DRAFT)
        return 'staged'
    finally:
        staged.unlink(missing_ok=True)


def main():
    formal = framing_proof()
    version, rows = core_replay()
    require(hashlib.sha256(RETENTION.read_bytes()).hexdigest() == RETENTION_SHA, 'wallet-retention source changed')
    subprocess.run([sys.executable, str(RETENTION)], cwd=ROOT, check=True, timeout=45)
    count = sum(len(row['core_scripts']) for row in rows)
    note = f'''== HD recovery for key-only and script-tree Taproot outputs

The recovery verifier needs an explicit choice of tweak input. For a BIP86 key-only output, hash the 32-byte x-only internal key under the TapTweak tag. For a script-tree output, append the 32-byte Merkle root to that key before hashing. A missing tree record leaves the wallet with an unknown root. It can test the key-only candidate by comparing the reconstructed script with the funded output.

The release check matched {count} descriptor evaluations in Bitcoin Core across {len(rows)} internal keys. It reproduced the BIP86 receiving script from Turn 821, checked a single-leaf tree, and obtained the same output after reversing two sibling leaves. Supplying 32 zero bytes produced a different output from the key-only form for each internal key. The zero digest was a synthetic encoding control. With the tagged-hash prefix already processed, SHA-256 needs one further compression block for the key-only form and two for the tree form. The Z3 checks cover framing and padding. Core supplied the independent output scripts.

Turn 822 verified a root opening for a funded script-tree output against a 166-byte public statement. A holder of the fixture descriptor could also reconstruct that root. Turn 820 measured 3,307,784 bytes for the packed master-chain-code proof. Turn 824 measured 691,059 bytes of additional witness payload capacity in its block fixture. The outstanding ownership-proof step is to bind the same private derivation to the internal key and then to the exact funded script under the applicable tweak rule.

=== Detached wallet approval at Turn 823

AS-5 permits approver hash types 0x00, 0x01 and 0x81. Its issuance and matching decisions agreed with AS-2r on eight variants of each of 24 payments. It refused all 96 tested SINGLE cases. The council ledger at Turn 824 still recorded the Red-Team veto and two approvals for v0.7.'''
    draft_status = stage(note)
    print(json.dumps({'result': 'PASS', 'bitcoin_core': version, 'descriptor_matches': count, 'fixtures': rows, 'z3': formal, 'wallet_retention_replay': 'PASS', 'draft': draft_status, 'scope': 'Public descriptor and SHA-256 framing tests. The funded tree receipt is from Turn 822. This run measures no proof-generation time and establishes no seed ownership.', 'verify_cmd': VERIFY}, sort_keys=True))


if __name__ == '__main__':
    main()
