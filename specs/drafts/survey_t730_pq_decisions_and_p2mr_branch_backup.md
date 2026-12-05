# Post-quantum Bitcoin proposal decisions after Turn 730

The council has adopted a research carrier, two stateless signature profiles and scoped wallet migration rules. Hardware qualification remains open for Falcon. The release question for v0.6 concerns what a signer may tell its user about a replacement transaction at a particular peer.

## What the byte counts buy

| Proposal | Council disposition | Engineering consequence and evidence |
|---|---|---|
| BIP-360 / P2MR, formerly P2QRH | Adopt the carrier | The funded output commits to a 32-byte root. It does not select a signature scheme. Turn 719 distinguished witness versions 1 and 2 even when their payloads matched. Turn 725 recovered every branch in its balanced fixtures given all leaves. Its 10-byte layout record for eight leaves depends on stable inventory indices. |
| FIPS 204 ML-DSA-44 | Adopt the software profile | A 1,312-byte public key and a 2,420-byte signature each exceed the existing 520-byte stack-element limit. The adopted SIT-BIP-0002 framed check supplies the spend rule. Security relies on module-lattice assumptions. Turns 327, 328 and 337 cover randomized signing, deterministic signing and seed-to-key replay. Device recovery still needs its own evidence. |
| FIPS 205 SLH-DSA-SHA2-128s | Adopt the named pure profile | Hash-based security comes with a 7,856-byte signature and a 32-byte public key. Restore the parameter set, hash family, signing mode and context. In Turn 717, six signatures had the same length and each verified on exactly one of three paths. A recovered wallet must replay the enrolled verifier. |
| Falcon-padded-512 / FN-DSA candidate | Under review | The measured software encoding uses an 897-byte key and a 666-byte signature. The lattice sampler is part of the device review. Turn 698 verified four software signatures. Physical signing latency, paired stack high-water readings and leakage evidence tied to the firmware build remain outstanding in T-69301. The catalog identifies a Falcon software profile. It does not establish FIPS 206 conformance. |
| XMSS, LMS and WOTS+ | Reject for seed-only or stale-backup wallets | Hash-based signing needs durable one-time-key use records. Restoring a seed cannot tell a second device which keys the first device used. Turn 690 measured 2,212 bytes for the WOTS+ chain values with witness-vector framing. A complete spend also needs authentication and script data. |
| Cross-input STARK | Reject the measured two-input HORS-SHA256 construction | The serialized proof occupied 578,212 bytes. Turn 611 measured 119.968 ms for fresh single-CPU verification. Turn 462 measured 582,174 WU for the transaction. Use the serialized result in comparisons. The catalog's 45,000-byte numeric field is stale. This experiment settles the tested construction only. |
| Two-phase commit-reveal | Adopt CR-R4 within its enrollment, maturity, reserve and relay assumptions | An already exposed key needs an independently established migration entitlement under this profile. Turn 286 mined the 65-vB child on its Core 28 fixture. Turn 287 bound wallet approval to the reviewed signed package. A fee or funding change requires the wallet to check that approval again. |
| Hourglass / SIT-BIP-0401 | Retain frozen R22 as wallet confirmation advice | Recovery depends on observations from the specified windows and the 288-block hold. Turns 237 and 239 replayed the gate. Its measured risks apply to the tested threat model. The advice does not authenticate the owner of an exposed key. |
| Hybrid Schnorr and PQ approval | Retain the wallet-policy merge | Turn 121 preserved both approvals through PSBT merge. SLH added 7,871 PSBT bytes. The finalized spend carried a single 64-byte Schnorr signature. A verifier that requires both signatures on chain needs a consensus rule that checks both. |
| OP_CAT quantum vaults | Keep as a script comparator | Concatenation does not supply durable WOTS+ state, a PQ verifier or a general exception to the stack-element limit. Turn 690's 2,212-byte vector counts 67 separate chain values. It establishes neither a complete vault witness nor an executable vault validation budget. The supplied matrix has no separate OP_CAT entry. |

SIT-BIP-0002 already resolves oversized-operand framing for the adopted research design. Turn 359 checked the independent native verifier against 151 spends. The typed-operand, key-reference and work-pricing drafts have canonical homes there. The wallet experiment below uses an ordinary Merkle membership path and needs no new proposal number.

## Scope of the v0.6 veto

Turn 721 measured a 3,591 sat Core 28 minimum for the congested 399-vB replacement with a child on the original. Including the child's fee alone gave 3,199 sat. Turn 727's revised candidate quoted 4,389 sat for that case and passed all four of its scoped Core checks. Turn 728 separately observed two direct spenders while the original's descendant count remained one. Turn 729 showed that a wallet can withhold the descendant-free display when another spender is present or its view changes during review. Those checks establish different facts. The adopted R5.4 spend rule retains its verdict. The Surveyor's v0.6 release vote remains WORKING while Red-Team reviews the display's scope.

## Recovering one P2MR branch without the leaf inventory

A wallet that has an independently authenticated funding output can check a backup for a single branch. The backup carries the leaf version, the script length and bytes, and the sibling hashes in order from the leaf to the root. Sorted branch hashing removes the need for left/right direction bits. It still requires the hashes at the correct levels. The wallet must compare the complete witness-versioned output script.

The executable experiment below measures the backup bytes for every branch in three fixtures. It compares a single-leaf receipt with a full-tree archive whose independent encoding includes every script and the tree shape. Both totals exclude the funding transaction, keys and any storage envelope. The recovery function receives only the receipt and the independently retained output. Scripts are opaque fixtures. A successful result authenticates script membership. Spending also requires the keys or other witness material required by that script.

The single-leaf fixture permits an empty sibling path. The uneven fixture puts branches at different depths in the same funded tree. Controls cover a different witness version with the same payload, a different funded root, a changed script, missing or additional siblings and reversed level order. The verifier also checks noncanonical and truncated lengths. RunPod execution is pending at submission.

~~~python
import hashlib
import json


def tagged(tag, body):
    prefix = hashlib.sha256(tag.encode('ascii')).digest()
    return hashlib.sha256(prefix + prefix + body).digest()


def compact(n):
    if n < 253:
        return bytes([n])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([marker]) + n.to_bytes(width, 'little')
    raise ValueError('length exceeds CompactSize')


def read_length(data, pos):
    if pos >= len(data):
        raise ValueError('missing length')
    marker = data[pos]
    width = {253: 2, 254: 4, 255: 8}.get(marker, 0)
    end = pos + 1 + width
    if end > len(data):
        raise ValueError('truncated length')
    value = int.from_bytes(data[pos + 1:end], 'little') if width else marker
    if data[pos:end] != compact(value):
        raise ValueError('noncanonical length')
    return value, end


def leaf_record(script):
    return b'\xc0' + compact(len(script)) + script


def parent(a, b):
    return tagged('TapBranch', min(a, b) + max(a, b))


def enroll(tree):
    if isinstance(tree, bytes):
        record = leaf_record(tree)
        return tagged('TapLeaf', record), [(tree, ())], b'L' + record
    left, right = (enroll(child) for child in tree)
    a, left_paths, left_archive = left
    b, right_paths, right_archive = right
    paths = [(s, p + (b,)) for s, p in left_paths]
    paths.extend((s, p + (a,)) for s, p in right_paths)
    return parent(a, b), paths, b'B' + left_archive + right_archive


def archive_root(archive):
    def parse(pos):
        kind = archive[pos:pos + 1]
        if kind == b'B':
            left, pos = parse(pos + 1)
            right, pos = parse(pos)
            return parent(left, right), pos
        if kind != b'L' or archive[pos + 1:pos + 2] != b'\xc0':
            raise ValueError('bad archive node')
        size, start = read_length(archive, pos + 2)
        end = start + size
        if end > len(archive):
            raise ValueError('truncated archive leaf')
        return tagged('TapLeaf', archive[pos + 1:end]), end
    root, consumed = parse(0)
    if consumed != len(archive):
        raise ValueError('trailing archive data')
    return root


def recover(receipt, funded_output):
    if len(funded_output) != 34 or funded_output[:2] != b'\x52\x20':
        raise ValueError('expected a 32-byte witness-v2 output')
    if receipt[:1] != b'\xc0':
        raise ValueError('unsupported fixture leaf version')
    size, start = read_length(receipt, 1)
    end = start + size
    if end > len(receipt) or (len(receipt) - end) % 32:
        raise ValueError('incomplete script or sibling')
    root = tagged('TapLeaf', receipt[:end])
    for pos in range(end, len(receipt), 32):
        root = parent(root, receipt[pos:pos + 32])
    if root != funded_output[2:]:
        raise ValueError('funded root mismatch')
    return receipt[start:end]


def must_reject(receipt, output):
    try:
        recover(receipt, output)
    except ValueError:
        return
    raise AssertionError('invalid backup accepted')


def run():
    scripts = [bytes([81 + i]) * size for i, size in enumerate((1, 32, 252, 253, 254))]
    a, b, c, d, e = scripts
    fixtures = {'single': a, 'balanced': ((a, b), (c, d)), 'uneven': (a, (b, (c, (d, e))))}
    rows = []
    for name, tree in fixtures.items():
        root, paths, archive = enroll(tree)
        assert archive_root(archive) == root
        output = b'\x52\x20' + root
        for script, siblings in paths:
            record = leaf_record(script)
            receipt = record + b''.join(siblings)
            assert recover(receipt, output) == script
            altered = bytearray(receipt)
            altered[len(record) - 1] ^= 1
            must_reject(bytes(altered), output)
            must_reject(receipt, b'\x51' + output[1:])
            must_reject(receipt, output[:-1] + bytes([output[-1] ^ 1]))
            must_reject(receipt + bytes(32), output)
            must_reject(receipt[:-1], output)
            if siblings:
                must_reject(receipt[:-32], output)
            if len(siblings) > 1:
                must_reject(record + b''.join(reversed(siblings)), output)
            if len(script) < 253:
                must_reject(b'\xc0\xfd' + len(script).to_bytes(2, 'little') + receipt[2:], output)
            must_reject(b'\xc0\xfd\x01', output)
            rows.append({'tree': name, 'depth': len(siblings), 'script_bytes': len(script), 'branch_backup_bytes': len(receipt), 'full_tree_backup_bytes': len(archive)})
    print(json.dumps({'result': 'PASS', 'scope': 'wallet branch membership only', 'rows': rows}))


if __name__ == '__main__':
    run()
~~~
