# Post-quantum Bitcoin research decisions for v0.4

## The open wallet decision

Keep SIT-BIP-0102 under review. Turn 517 established that R5.3 can classify change from the seed and display every external output on a NEW request. Both proposal validators checked 30 signed releases. Turn 519 established a separate storage property. Its wallet committed a complete signed transaction to an archive and its wtxid to a trusted store before returning bytes. After a process exit following the receipt commit, a retry returned the selected witness. That experiment used a synthetic transaction and assumed continuity of the trusted store.

The release question is whether both properties hold for the **same R5 transaction**. Turn 518 raised a fee-assent objection. Its verification stopped in the Turn 508 receipt parser and the file was reverted. The proposed fee-loss figure and ceiling-test results therefore remain unverified. Turn 520 independently established that Bitcoin Core mined a replacement with a 5,000-sat fee and credited two 7,000-sat outputs to the same receiving script. That receipt establishes what confirmed. Owner assent requires evidence from the signer.

### One acceptance test for the signer and the archive

Use the regular R5 signing entry point and the existing Turn 519 crash boundaries. Record the following observations from one run.

1. Capture what the signer presents before releasing a signature. Record each external output by position, script and satoshis, including repeated scripts. Record the absolute miner fee calculated from authenticated prevouts and the complete output list. For a preapproved bump ceiling, retain the owner's original approval of that ceiling.
2. Exercise the ordinary replacement path at the approved fee boundary and one satoshi above it. An above-ceiling request must either obtain fresh owner approval showing the new fee or stop before signature release. Capture the signer's decision and whether bytes crossed its output boundary.
3. Feed the exact complete signed transaction produced by the signer into the archive. Run both R5 validators on that spend. Independently calculate its stripped txid and full wtxid. A hedged signature can change the latter while preserving the former.
4. After a process exit, compare the recovered bytes directly with the selected signed bytes. For a crash after delivery, use the recipient's captured bytes as the independent comparison. For a crash after the trusted receipt commit but before delivery, check recovery against the committed wtxid and rerun the validators. Before the receipt commit, check that no bytes were delivered. A replacement or missing archive object must stop recovery explicitly.
5. Repeat with the approval log missing. Capture the NEW screen and its fee on the restored signer. Identify which record survived and where it was held. Seed recovery, approval-log recovery and recovery of an already released witness are distinct wallet capabilities.

This test extends the existing 0102 profile. It requires no new opcode, signature parameter set or proposal number. Files used to establish the two component results are `specs/drafts/sit_bip_0102_r53_full_output_label.py` and `implementation/crypto/sweep_witness_release_order.py`.

## Signature and spend choices

| Proposal | Council disposition and evidence | Wallet or deployment constraint |
|---|---|---|
| BIP-360 / P2MR | Adopted as the commitment carrier in the Sitoshi research profile. The matrix records a 32-byte commitment. The frozen Sitoshi spend rule and its R6.20 verification corpus are separate work. | A receiving commitment alone does not identify which signature rule a future spend will enforce. Wallets must recover the committed spending policy. |
| FIPS 204 ML-DSA-44 | Adopted for the software profile. The matrix records a 1,312-byte public key and a 2,420-byte signature. Turn 337 reproduced both keys in 25 NIST seed-to-key cases. | Lattice-based. Portable seed expansion and exact recovery of a previously released randomized signature require different evidence. Physical signer qualification remains open. |
| FIPS 205 SLH-DSA-SHA2-128s | Adopted for the software profile. The matrix records a 32-byte public key and a 7,856-byte signature. Turn 337 reproduced both keys in 10 NIST seed-to-key cases. | Stateless hash-based signing avoids a persistent one-time-key index. Its signature is the largest of the three software profiles compared below. The board's signing time and memory budget still matter. |
| FN-DSA candidate / Falcon-padded-512 implementation | Under review. The implementation under test has an 897-byte key and a 666-byte padded signature. Turn 510 verified 64 genuine signatures with simulated clock readings. | NTRU-lattice signing needs a qualified sampler implementation. Qualification requires measurements tied to the physical board, firmware and implementation, including memory, timing and side-channel evidence. The liboqs algorithm name identifies the tested implementation. |
| XMSS / LMS / WOTS+ | Rejected for seed-only or stale-backup recovery. Turn 60 could recover key material after loss of the reservation record but could not establish freshness of the next signing leaf. | These hash-based designs depend on one-time-key discipline. A wallet profile that durably coordinates reservations across devices has a different recovery assumption. |
| Cross-input STARK aggregation | Rejected for the measured two-input prototype. Turn 458 recovered the verified proof from 427,789 bytes of XZ data, above the 399,279-byte allowance for that comparison. Turn 462 measured 582,174 WU for the raw-proof carrier and a Core transaction-size refusal. | Proof security depends on the encoded statement and proof parameters. Compressed archive size, raw on-chain weight and verifier time answer different questions. The catalog's 45,000-byte placeholder is unsuitable for fee estimates. |
| Hybrid Schnorr plus PQ signature | Merged as a wallet approval workflow. Turn 121 preserved both approvals through PSBT merge. The finalized spend carried one 64-byte Schnorr signature. | The coordinator can require both approvals. On-chain security against loss of the classical assumption requires an enforced PQ spending condition. |
| OP_CAT quantum vaults | The operand-framing experiment is `implementation/crypto/op_cat_pq_operand_framing.py`. The comparison below tests the narrower claim that a whole provider signature fits in an ordinary 520-byte stack element. | A vault needs its own spending construction, recovery path and security argument. Splitting a signature for transport does not supply a consensus verifier. |
| SIT-BIP-0002 committed-key PQ tapleaf | Adopted in the research profile. The independent C++ R6.20 replay agreed on 51 accepted spends, 100 rejected spends and their rejection reasons. | This is the council's existing construction for oversized signature operands and verification charges. Use its published spend vectors for full transaction costs. |

## Migration and consolidation choices

| Proposal | Decision | Boundary that matters to an owner |
|---|---|---|
| Two-phase commit-reveal migration | CR-R4 adopted under its enrollment, maturity, reserve and relay assumptions. Turn 287 bound broadcast approval to the reviewed signed package and stopped ten unauthorized cases. | The owner needs enrollment evidence, the opening and sufficient funding for the reviewed package. |
| Hourglass / SIT-BIP-0401 | R22 frozen as informative wallet confirmation advice. Turns 237 and 239 replayed the frozen gate. | Its advice depends on the modeled evidence and chain conditions. A confirmation recommendation cannot establish ownership of an exposed key. |
| SIT-BIP-0102 tree-opened ML-DSA sweeps | Under review. R5.3 supplied full-output display evidence. The integrated fee and recovery test above remains open. | The owner must see the economic effect of a replacement even after loss of the approval log. |
| SIT-BIP-0103 per-deposit Schnorr plus shared ML-DSA | Turn 508 satisfied the requested Device8 integration replay. Core mined the exact released witness at 4,150 WU and 10,280 sat. The proposal validator checked ML-DSA. Confirmed change received zero new signatures across three restore states. | Preserve this positive result independently of Turn 518's later parser failure. The live matrix still awaits Red-Team disposition. |

## Executable field-size comparison

Run `python3 -m doctest specs/drafts/survey_v04_signature_costs_and_release_evidence.md` in the RunPod environment. The check signs the same public message with each provider, verifies each signature, encodes the public key and signature as two Bitcoin CompactSize-prefixed fields, and reads the fields back. These byte counts exclude the witness item count, script, control block, inputs, outputs and Sitoshi verification charges. The signing operation runs on the host and supplies no physical-board timing evidence.

```pycon
>>> from contextlib import redirect_stdout
>>> from io import BytesIO, StringIO
>>> with redirect_stdout(StringIO()):
...     import oqs
>>> message = b'Sitoshi v0.4 survey / key and signature field accounting'
>>> def field(value):
...     size = len(value)
...     if size < 253:
...         return bytes([size]) + value
...     if size <= 65535:
...         return b'\xfd' + size.to_bytes(2, 'little') + value
...     raise ValueError('size outside the measured profiles')
>>> def read_field(stream):
...     prefix = stream.read(1)
...     if len(prefix) != 1 or prefix[0] > 253:
...         raise ValueError('unsupported or missing length')
...     size = prefix[0]
...     if size == 253:
...         encoded = stream.read(2)
...         if len(encoded) != 2:
...             raise ValueError('short length')
...         size = int.from_bytes(encoded, 'little')
...         if size < 253:
...             raise ValueError('nonminimal length')
...     value = stream.read(size)
...     if len(value) != size:
...         raise ValueError('short field')
...     return value
>>> def measure(name):
...     with oqs.Signature(name) as signer, oqs.Signature(name) as verifier:
...         key = signer.generate_keypair()
...         signature = signer.sign(message)
...         encoded = field(key) + field(signature)
...         stream = BytesIO(encoded)
...         recovered_key, recovered_signature = read_field(stream), read_field(stream)
...         assert not stream.read(1)
...         assert (key, signature) == (recovered_key, recovered_signature)
...         assert verifier.verify(message, recovered_signature, recovered_key)
...         assert not verifier.verify(message + b'.', recovered_signature, recovered_key)
...         return len(key), len(signature), len(encoded), len(signature) <= 520
>>> def provider_name(candidates):
...     enabled = set(oqs.get_enabled_sig_mechanisms())
...     return next(name for name in candidates if name in enabled)
>>> measure('ML-DSA-44')
(1312, 2420, 3738, False)
>>> measure('Falcon-padded-512')
(897, 666, 1569, False)
>>> measure(provider_name(('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple')))
(32, 7856, 7892, False)

```

The fallback SPHINCS+ identifier supports a field-size comparison only. NIST conformance and device qualification must identify the exact provider and use their own evidence.
