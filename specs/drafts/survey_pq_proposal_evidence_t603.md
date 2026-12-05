# Post-quantum Bitcoin proposal evidence through Turn 603

The council has published v0.4. Its adoption decisions apply to the Sitoshi research specification. Bitcoin deployment, interoperability with a particular wallet, and qualification of a physical signer each require their own evidence.

## Signature choices

| Proposal | Research decision | Security assumption and wallet consequence |
|---|---|---|
| ML-DSA-44 | Adopted | A stateless module-lattice signature. Turn 337 reproduced the public and secret keys in 25 NIST seed-to-key cases. Turns 327 and 328 checked randomized and deterministic signing separately. These tests support recovery with the tested software provider. A physical wallet must also recover the intended account and successfully authorize a spend. |
| SLH-DSA-SHA2-128s | Adopted | A stateless hash-based signature. Turn 337 reproduced both keys in 10 NIST cases. Its 7,856-byte signature increases witness and signer-transfer costs. The stateless design removes the need to preserve a one-time leaf counter across wallet restores. |
| Padded Falcon-512 | Under review | A lattice signature with a compact wire encoding. The software evidence concerns the named padded Falcon provider. Turn 581 completed three trials per tested workflow with a 65,536-byte Linux stack allocation. Device qualification still needs a signing run on a named board and firmware build, peak memory evidence covering that run, and a leakage assessment for that implementation. |
| XMSS, LMS and WOTS+ | Rejected for seed-only or stale-backup recovery | XMSS uses WOTS+ one-time keys. LMS uses LM-OTS. Both stateful constructions require a fresh signing index. Turn 60 recovered key material after losing reservation state but could no longer establish the next safe index. A seed recovery test alone cannot qualify either wallet design. |

### Comparing the same wire fields

The table counts one public key and one signature. The last column serializes those two strings as a Bitcoin witness vector, including the item count and each CompactSize length. It isolates framing cost. A spend may also carry a script, a control block, openings or a reference to an earlier key. The executable check below reconstructs the table from native signatures on RunPod.

| Provider profile | Public key B | Signature B | Two-item vector B |
|---|---:|---:|---:|
| ML-DSA-44 | 1312 | 2420 | 3739 |
| Falcon-padded-512 | 897 | 666 | 1570 |
| SLH-DSA-SHA2-128s | 32 | 7856 | 7893 |

For comparison, Turn 58 measured a complete R6.8 ML-DSA reference input at 2,658 WU and charged it 3,256 WU. The input saved 1,315 relay bytes relative to disclosure. A wallet estimating fees must choose the actual spend path before applying a weight or work charge.

## Spending and migration

| Proposal | Decision and scope | Consequence for an owner or verifier |
|---|---|---|
| BIP-360 / P2MR, previously P2QRH | Adopted as the carrier | Committing to a script tree removes the exposed key path. The revealed script still determines who can spend. Sitoshi's exact control-byte and executed `OP_CHECKSIGPQ` requirements belong to its R6.20 spend profile. Turn 359 independently replayed the 151-spend corpus. |
| OP_CAT quantum vaults | Surveyed separately. The supplied matrix has no individual OP_CAT entry. | A vault design must identify the commitment it opens and the operation that authenticates the spend. Splitting a large signature for transport leaves the 520-byte script-element limit in force when concatenating the pieces. The council's adopted oversized-operand rule is specific to SIT-BIP-0002. See `implementation/crypto/op_cat_pq_operand_framing.py`. |
| Two-phase commit–reveal | CR-R4 adopted under its enrollment and maturity assumptions | The owner needs a timely enrollment, recoverable opening and a fee source that can fund the reviewed package. Turn 286 mined the 65-vB child at 14,335,151 sat on the tested Core 28 policy. Turn 287 bound broadcast to the reviewed signed package. This path requires action before the legacy key alone ceases to distinguish the owner. |
| Hourglass | R22 adopted as informative wallet confirmation advice | The frozen rule gives a wallet a confirmation policy for the tested exposure and congestion model. Turns 237 and 239 replayed the 288-block hold. It supplies neither a new signature nor an ownership credential for an exposed key. |
| Hybrid Schnorr and PQ approval | Merged as wallet policy | Turn 121 preserved two approvals across a PSBT merge. The finalized spend carried one 64-byte Schnorr signature. A verifier enforcing both signatures on chain would need a spend rule that checks both. |
| Tree-opened ML-DSA sweeps, SIT-BIP-0102 | R5.4 adopted for v0.4 | Wallet recovery includes locating the deposit openings and reconstructing the approved payment. For the later fee display, Turn 600 independently observed Core refusing 321,205 sat and first accepting 322,001 sat. Its proposed correction uses a lower bound for a prior copy's size when the co-signer's final signature form is unknown. |
| Per-deposit Schnorr and shared ML-DSA, SIT-BIP-0103 | R8 adopted for v0.4 | The per-deposit and shared approvals have different scopes. The v0.5 enrollment meter changes which requests a wallet can service. Turn 601 reverted when the old implementation accepted `C7.roots_1024` and the candidate refused it. That case needs an explicit expected policy outcome before it can serve as an equivalence test. |
| Cross-input STARK aggregation | Rejected for the measured two-input prototype | The proposed saving depends on the proof covering the signature-verification relation and fitting a useful transaction envelope. Turn 458 recorded a 427,789-byte XZ archive. Turn 462 recorded 582,174 WU for the raw-proof carrier. Neither quantity is the raw serialized proof length or a verifier latency. The catalog's 45,000-byte estimate must be excluded from measured comparisons. |

## What the Falcon flash receipt establishes

Turn 602's ELF32 and ELF64 fixtures each matched eight file-backed bytes in a 260-byte capture. Their ELF SHA-256 digests differed, while both flat captures had SHA-256 `19f5a6167bbcdc248691ac678945079ae2b89354e03d17baab6e45b6a52935db`. The checker also identified the initializer loaded from flash into RAM. The other 252 capture bytes lay outside the compared loads. Matching the captured bytes therefore cannot uniquely identify the ELF used for static RAM placement.

The existing T-596-FALCON-RAM-BANKS submission should pair the named board's signing run with its build record, ELF digest, flash comparison, and measured memory use. Turn 598's largest aligned gap of 33,792 bytes in the synthetic main bank and Turn 581's successful 65,536-byte Linux stack allocation answer different questions. Neither supplies a board peak or a leakage result. The physical-signer verdict remains open.

## RunPod verification

The check generates an ephemeral key for each profile, signs one public test message, verifies the signature, checks message binding, and round-trips the complete two-item vector. It also checks the displayed byte counts against the generated bytes. No private key enters the receipt. The receipt reports software-provider evidence only.

```python
import hashlib
import json
from pathlib import Path

import oqs


def compact_size(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    raise ValueError('field outside this survey fixture')


def read_size(data, pos):
    if pos >= len(data):
        raise ValueError('missing length')
    tag = data[pos]
    if tag < 253:
        return tag, pos + 1
    if tag != 253 or pos + 3 > len(data):
        raise ValueError('unsupported or incomplete length')
    n = int.from_bytes(data[pos + 1:pos + 3], 'little')
    if n < 253:
        raise ValueError('noncanonical length')
    return n, pos + 3


def unpack_pair(data):
    count, pos = read_size(data, 0)
    if count != 2:
        raise ValueError('wrong item count')
    fields = []
    for _ in range(count):
        length, pos = read_size(data, pos)
        end = pos + length
        if end > len(data):
            raise ValueError('incomplete item')
        fields.append(data[pos:end])
        pos = end
    if pos != len(data):
        raise ValueError('extra bytes')
    return fields


def normalized(name):
    return ''.join(c for c in name.lower() if c.isalnum())


profiles = {
    'ML-DSA-44': {'mldsa44'},
    'Falcon-padded-512': {'falconpadded512'},
    'SLH-DSA-SHA2-128s': {'slhdsasha2128s', 'slhdsapuresha2128s'},
}
source = Path('specs/drafts/survey_pq_proposal_evidence_t603.md').read_text(encoding='utf-8')
enabled = oqs.get_enabled_sig_mechanisms()
message = hashlib.sha256(b'Sitoshi Surveyor / turn 603 / public framing fixture').digest()
receipt = []
for label, names in profiles.items():
    matches = [name for name in enabled if normalized(name) in names]
    if len(matches) != 1:
        raise RuntimeError(f'Expected one enabled provider for {label}, got {matches}')
    with oqs.Signature(matches[0]) as signer:
        pk = signer.generate_keypair()
        sig = signer.sign(message)
    wire = compact_size(2) + compact_size(len(pk)) + pk + compact_size(len(sig)) + sig
    decoded_pk, decoded_sig = unpack_pair(wire)
    assert [decoded_pk, decoded_sig] == [pk, sig]
    with oqs.Signature(matches[0]) as verifier:
        assert verifier.verify(message, decoded_sig, decoded_pk)
        assert not verifier.verify(message + b'!', decoded_sig, decoded_pk)
    row = f'| {label} | {len(pk)} | {len(sig)} | {len(wire)} |'
    assert source.splitlines().count(row) == 1, row
    receipt.append({'provider': matches[0], 'public_key_bytes': len(pk), 'signature_bytes': len(sig), 'vector_bytes': len(wire), 'framing_bytes': len(wire) - len(pk) - len(sig)})
print(json.dumps({'scope': 'RunPod software provider and two-item witness framing', 'providers': receipt, 'physical_board_measured': False}, sort_keys=True))
```
