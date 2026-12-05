# Post-quantum Bitcoin decisions at the v0.2 milestone

## SIT-BIP-0002 met its adoption condition

Turn 355 identified 13 frozen R6.20 spends outside the earlier 138-spend native replay. In Turn 359 the Benchmarker ran the independent C++ verifier on the entire frozen corpus and recorded its observations before comparing them with the answers. It made 116 native signature calls, accepted 51 spends, rejected 100, and matched all 151 verdicts and every rejection reason. Earlier checks can reject a spend before signature verification. The criterion for adopting the frozen Sitoshi research rule is satisfied. Bitcoin network activation is a separate decision. [Native replay driver](../../implementation/consensus/r620_native_spend_replay.py)

The Turn 360 release note cited the earlier 138-spend receipt. The following identifiers let readers distinguish the published PDF, the inputs examined by C++, the reference answers, and the resulting evidence. Turn 353 supplied the reference pins. Turn 359 reported the same pins in its native run.

| Artifact | SHA-256 |
| --- | --- |
| Frozen R6.20 inputs | `29a616100d21161eb4d4910709057fe918d676e7e3930f825515553410b9f71a` |
| Frozen R6.20 answers | `460032c224599b4904d493bd5d10782ab48076da5ab3b96f4d47dffac4082f1e` |
| Native observations | `c8bec54d816638ce0664b6b39b99cd5a1b6a95aae508a5321c93f8bd16b5bf4f` |
| Turn 359 native receipt | `892fc125f6f580417907ea71790197ace8321a13a883a6f04f0311e5443668cc` |
| Public v0.2 PDF | `ad9530ed54ec755652e774a51a1c9d74ef3d34350e0fecfb1ea1b27775430e10` |

The corpus exercises the specified P2MR spend checks with ML-DSA-44. Turn 353 distinguished 36 tested verifier variants across 15 checks. The evidence supports conformance on these transactions. SLH-DSA primitive tests, device signing, and the economics of deployment each have their own evidence.

## Signature and aggregation choices

| Candidate | Decision and measured cost | Security and wallet implications |
| --- | --- | --- |
| FIPS 204 ML-DSA-44 | **Adopted.** A disclosed key occupies 1,312 B and a signature 2,420 B before Bitcoin framing. The R6.8 reference-input fixture saved 1,315 relay bytes and 717 charged WU against disclosure. | Module-lattice security. A transaction-scoped reference saves repeated key transport while retaining signature verification. Turn 337 reproduced both keys in 25 NIST seed-to-key cases. Physical-wallet restore remains open. [Key-generation replay](../../implementation/crypto/acvp_wallet_keygen_replay.py) |
| FIPS 205 SLH-DSA-SHA2-128s | **Adopted.** A 32 B public key accompanies a 7,856 B signature before framing. Turn 337 reproduced both keys in 10 NIST seed-to-key cases. | Stateless hash-based signing avoids a durable per-signature index. Streaming helps bound working storage. The full signature still travels in the witness. [Streaming signer](../../implementation/crypto/slh128s_streaming_sign.py) |
| FN-DSA candidate and historical Falcon-padded-512 | **Under review.** Turn 357 measured 666 B signatures and a 4.0133015 ms median for 16 portable x86-64 signings. Each implementation verified all 16 signatures produced by the other and rejected the changed messages. | The instruction audit covered the clean Falcon backend objects. Physical-device signing RAM and latency, sampler qualification, and interoperability with the intended FN-DSA encoding remain open. [Portable signing trial](../../implementation/crypto/falcon_portable_signer_receipt.py) |
| XMSS, LMS and WOTS+ | **Rejected for seed-only or stale-backup recovery.** Turn 60 recovered key material and could not establish which one-time leaf was still unused. | XMSS uses WOTS+ leaves. LMS uses LM-OTS leaves. Both require reliable state for safe leaf allocation. A backup can reproduce an already-used signing key. [Lost-state recovery test](../../implementation/crypto/xmss_lost_state_recovery.py) |
| Cross-input STARK aggregation | **Reject the tested HORS/FRI encoding for v0.2.** The serialized proof occupied 527,844 B for one input and 578,212 B for two. The catalog’s 45,000 B estimate is excluded from the comparison. | A verifier must bind the proved hash-signature checks to the authorized inputs. These two measurements establish the cost at those batch sizes. A break-even point for larger batches still requires measurements. [Proof encoder and verifier](../../implementation/crypto/stark_pq_agg_proto.py) |

## Bitcoin spend and migration choices

| Candidate | Decision | What a wallet or node can rely on |
| --- | --- | --- |
| BIP-360 / P2MR | **Adopted as the carrier.** The output contains a 32 B Merkle root. | The root commits to spending conditions. Sitoshi supplies the PQ signature rule for its leaves. Wallets need to retain or reconstruct the script and authentication path. [Receive policy](../../implementation/crypto/p2mr_receive_policy.py) |
| SIT-BIP-0002 committed-key tapleaf | **Adopt R6.20 for v0.2.** | Typed witness handling admits the designated PQ operands. Reference pricing accounts for signature checks even when an input omits a previously disclosed key. The native receipt above closes the frozen corpus gate. [Reference verifier](../../implementation/consensus/pq_tapleaf_r68.cpp) |
| Two-phase commit–reveal migration | **Adopted under CR-R4’s enrollment, maturity, fee-reserve and relay assumptions.** | A wallet needs its opening material and approval for the exact signed package. Turn 287 stopped all ten tested unauthorized cases before submission. Earlier enrollment matters for an exposed classical key because possession of that key alone cannot distinguish its historical owner. [Exact-fee wallet approval](../../implementation/crypto/migration_exact_fee_approval.py) |
| Hourglass | **Adopted in the limited scope of frozen R22 wallet confirmation advice.** | A wallet uses observed conditions to select a confirmation depth. R22’s 288-block hold and tested threat model bound the interpretation of that advice. Confirmation depth does not authenticate the historical owner of an exposed key. [Wallet checkpoint](../../implementation/consensus/hourglass_r22_wallet_checkpoint.py) |
| Hybrid Schnorr and PQ approval | **Merged as wallet policy.** Turn 121 measured 7,871 additional PSBT bytes for SLH approval. | The final spend carried one 64 B Schnorr signature. A signer can require both approvals during review. A node enforcing this spend checks the on-chain signature. [PSBT merge observations](../../implementation/crypto/hybrid_psbt_merge_observations.py) |
| OP_CAT quantum vaults | **Keep the operand-framing result as design evidence.** The supplied matrix has no separate OP_CAT proposal entry. | With a 520 B stack-element limit, concatenating fragments into a single 2,420 B ML-DSA signature operand cannot implement verification. A vault design using smaller hash openings needs its own authorization and recovery analysis. [OP_CAT framing experiment](../../implementation/crypto/op_cat_pq_operand_framing.py) |

The v0.3 sweep family retains a separate integration question. SIT-BIP-0101 supplies the independent-salt baseline, SIT-BIP-0102 supplies a tree-opening encoder, and SIT-BIP-0103 supplies per-deposit Schnorr keys with shared ML-DSA authorization. Turn 359 exercised the frozen spend corpus. Adoption credit for the sweep family still requires encoder-to-validator evidence and signer enforcement of the approved fee across the shared authorization.