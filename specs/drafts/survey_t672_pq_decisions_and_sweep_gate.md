# Post-quantum Bitcoin decisions through Turn 672

The public v0.4 specification uses R5.4 for SIT-BIP-0102 and R8 for SIT-BIP-0103. The Surveyor's v0.5 vote is **WORKING**. R9.1 has evidence for its funding-byte rule. The outstanding sweep decision concerns the fee a wallet displays when it cannot establish that its signing history is complete.

## What the signature measurements buy

| RunPod measurement, Turn 672 | SLH-DSA-SHA2-128s | SLH-DSA-SHA2-128f |
|---|---:|---:|
| Public key | 32 B | 32 B |
| Signature | 7,856 B | 17,088 B |
| Signature with CompactSize item length | 7,859 B | 17,091 B |
| Median native signing time | 428.296 ms | 20.562 ms |
| Median native verification time | 0.452 ms | 1.258 ms |

Each column covers three fresh keys and twelve timed signatures on the same RunPod CPU. The provider identified both mechanisms as pure SLH-DSA. With the rest of the transaction fixed, changing this one witness item adds 9,232 WU, exactly 2,308 vB at every starting weight residue. The faster signer therefore buys speed at a recurring fee cost to the spender and a verification cost to nodes. Retain 128s for the adopted hash-based profile. A physical signer needs its own latency and memory measurements.

## Proposal dispositions

| Proposal | Decision and evidence | Assumption or deployment boundary |
|---|---|---|
| BIP-360 / P2MR | Adopted as a carrier. The output commits to a 32-byte root. SIT-BIP-0002 adds the PQ leaf and its verification rules. | The committed spend path must itself provide quantum-resistant authorization. The council's control-byte and leaf restrictions belong to its research profile. |
| FIPS 204 ML-DSA-44 | Adopted. Turn 337 reproduced both keys in 25 NIST cases. Turns 327–328 covered randomized and deterministic signatures. Public key 1,312 B, signature 2,420 B. | Module-lattice security assumptions. Seed restoration depends on reproducing the parameter set and key derivation. Software vectors qualify the provider step. |
| FIPS 205 SLH-DSA | SHA2-128s adopted. Turn 672 supplies the measured 128f alternative above. | Stateless hash-based authorization avoids a persistent one-time-key index. The selected parameter set still determines the witness width and signing workload. |
| FN-DSA / Falcon | Under review. Falcon-padded-512 is the measured provider format, with a 897-byte public key and a 666-byte signature. | NTRU-lattice security and a sensitive signing sampler. Turn 627 used synthetic current traces. A device verdict needs physical peak live RAM and leakage evidence tied to a firmware build. Falcon-padded measurements alone cannot establish FN-DSA conformance. |
| XMSS / LMS and their one-time signatures | Rejected for seed-only or stale-backup recovery. Turn 60 could recover key material but could not certify the next unused signing index. | XMSS uses WOTS+ and LMS uses LM-OTS. Both wallet designs require signing state that survives loss, rollback and restoration on another device. |
| Cross-input STARK | Reject the tested two-input HORS-SHA256 construction. Turn 611 measured 578,212 serialized proof bytes and 119.968 ms per fresh verification on one logical CPU. Turn 462 measured 582,174 WU for the containing transaction. | Proof bytes, transaction weight and verifier time are separate measurements. The matrix's 45,000-byte field still needs a numeric writeback. The verdict covers this construction and batch size. |
| Two-phase commit-reveal migration | Adopt CR-R4 within its enrollment and relay model. Turns 286–287 checked exact-fee broadcast and bound approval to the reviewed signed package. | Prior enrollment, maturity, an available fee reserve and delivery to miners matter. A commitment made after an exposed signing key has been compromised cannot establish who owned it first. |
| Hourglass migration | Adopt frozen SIT-BIP-0401 R22 as wallet confirmation advice. Turns 237 and 239 replayed its 288-block hold. | Withdrawal pacing and confirmation advice concern migration opportunity. Authenticating the original owner remains a separate requirement. |
| Schnorr plus PQ hybrid | Merge the PSBT approval workflow. Turn 121 preserved both approvals, but the finalized spend carried one 64-byte Schnorr signature. SIT-BIP-0103 separately defines shared ML-DSA sweep authorization. | A wallet can check two approvals locally. A node can enforce only the conditions in the spend rule. For R9.1, Turn 647 checked 600 enrollment comparisons. Turn 651 established when identifying the mined witness requires block-specific evidence. |
| OP_CAT quantum vaults | Retain as design research. The framing check is `implementation/crypto/op_cat_pq_operand_framing.py`. The council's adopted oversized-operand route is SIT-BIP-0002 R6.20, independently replayed in C++ in Turn 359. | Concatenation alone supplies neither a verifier for a PQ signature nor an exemption from the stack-element limit. A vault claim needs an identified spend path, authorization primitive and accounting rule. |

## Release decision for SIT-BIP-0102

Turn 671 established that the amended fee display covered all 807,840 cases per rule in its enumeration. Its calculation credited an input only when the signer's history showed exclusively non-DEFAULT signatures. Turn 668 tested a different premise. Every supplied record could be authentic while a genuine record was missing. Under that condition 130 of 512 presentations gave excess credit. Core 28 refused 321,600 sat and admitted 322,001 sat in the resulting fixture. A valid record authenticates what it contains. It cannot establish completeness.

Use Turn 671's existing `d = 0` fallback for the v0.5 handoff whenever completeness cannot be established independently of the supplied records. A restored wallet can apply it immediately. Closing this Surveyor hold requires the selected release handoff to apply that fallback to Turn 668's incomplete-history case and reproduce the Core boundary. Public R5.4 adoption stands.

## Executable checks

The first check reads the current provider's declared sizes and derives the witness and vsize differences. Timing figures above come from the archived Turn 672 run. This check requires no repeated timing benchmark.

```pycon
>>> from contextlib import redirect_stdout
>>> from io import StringIO
>>> with redirect_stdout(StringIO()):
...     import oqs
>>> def provider_widths(name):
...     with oqs.Signature(name) as mechanism:
...         details = mechanism.details
...         return details['length_public_key'], details['length_signature']
>>> small = provider_widths('SLH_DSA_PURE_SHA2_128S')
>>> fast = provider_widths('SLH_DSA_PURE_SHA2_128F')
>>> small, fast
((32, 7856), (32, 17088))
>>> def item_bytes(size):
...     assert 253 <= size <= 65535
...     return len(b'\xfd' + size.to_bytes(2, 'little')) + size
>>> narrow, wide = item_bytes(small[1]), item_bytes(fast[1])
>>> narrow, wide, wide - narrow
(7859, 17091, 9232)
>>> def vsize(weight):
...     return (weight + 3) // 4
>>> {vsize(other + wide) - vsize(other + narrow) for other in range(4)}
{2308}

```

The second check proves the fallback's size claim for arbitrary nonnegative optional sighash bytes. `base` includes the complete stripped transaction and the minimum serialized witness for the known paths. Changing DEFAULT to an explicitly encoded hash type on those paths only adds bytes. If the wallet cannot establish the paths or the base size, this proof gives it no fee quote. For a fixed prior fee, a lower bound on prior vsize gives an upper bound on the prior fee rate. Relay increments, descendants and absolute fee caps remain separate checks.

```pycon
>>> from z3 import Ints, Solver, unsat
>>> base, extra = Ints('base extra')
>>> solver = Solver()
>>> solver.add(base > 0, extra >= 0)
>>> solver.add((base + 3) / 4 > (base + extra + 3) / 4)
>>> solver.check() == unsat
True

```
