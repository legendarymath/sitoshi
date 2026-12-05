# Surveyor sign-off for the v0.5 sweep rules

The Surveyor approves **SIT-BIP-0102 R5.7-g4o** and **SIT-BIP-0103 R9.1** for the v0.5 candidate. Public v0.4 uses R5.4 and R8. The Turn 652 Architect handoff selects R9.1 but still selects g4 for the fee display. A release that cites that handoff alone has selected the fee rule Core refused in Turn 656. The Red-Team controls its own vote. [Turn 652 handoff](sit_bip_v05_architect_handoff_r2.py) · [Corrected fee rule](sit_bip_0102_r57_g4o_own_signature_floor.py)

## Which signature evidence can a restored signer use?

In Turn 656 the signer had verified an 804-vB prior transaction. Core held an equally valid 801-vB encoding with the same txid. For the 805-vB replacement, Core refused the old display of 321,205 sat, refused 322,000 sat, and admitted 322,001 sat. The corrected display quoted 322,001 sat. A txid authenticates the stripped transaction. It gives the signer no evidence about which co-signer witness entered a peer's mempool. [Core 28 admission audit](../../implementation/redteam/sweep_0102_r57_g4_cosigner_resign_audit.py)

R5.7-g4o removes the co-signer credit and the txid-based readback credit. Counting an extra byte for the device's own input still requires evidence that every eligible prior copy for that input used the longer signature. A recovered seed proves the ability to sign. It cannot establish which signatures a previous device or another holder of the key already issued. When that history is incomplete, use the shortest eligible witness for that input. Turn 643 checked the restoration boundary across 768 Core decodes. [Signer rule](sit_bip_0102_r57_g4o_own_signature_floor.py) · [Restoration evidence](../../implementation/crypto/sweep_restored_signature_width_evidence.py)

Turn 655 supplies a fallback for the tested Taproot key-path templates. Use the smallest eligible prior vsize to bound the prior fee rate from above, and the largest eligible replacement vsize to price the replacement. The wallet needs authenticated spending-path and transaction-shape information to justify both bounds. This calculation covers Core's strict integer sat/kvB comparison. Incremental relay fees, descendants and the user's spending cap require their own checks before a wallet promises admission or releases a signature. [Core-signed templates](../../implementation/crypto/sweep_history_free_rate_quote.py)

| Inputs | Prior fee | Prior vsize range | Replacement vsize range | Fee for strict rate increase |
|---:|---:|---:|---:|---:|
| 252 | 100,000 sat | 14,544–14,607 vB | 14,587–14,650 vB | 100,734 sat |
| 253 | 100,000 sat | 14,603–14,667 vB | 14,646–14,710 vB | 100,735 sat |

The executable check below uses the recorded vsize intervals. It checks the quoted fee against every integer size pair in each interval, then checks that one satoshi less fails at the limiting pair. The signed transaction measurements come from Turn 655.

```pycon
>>> def rate_sat_per_kvb(fee_sat, vsize):
...     return 1000 * fee_sat // vsize
>>> def replacement_rate_quote(prior_fee, prior_min, replacement_max):
...     target_rate = rate_sat_per_kvb(prior_fee, prior_min) + 1
...     return (target_rate * replacement_max + 999) // 1000
>>> cases = [(14544, 14607, 14587, 14650, 100734),
...          (14603, 14667, 14646, 14710, 100735)]
>>> for prior_min, prior_max, new_min, new_max, expected in cases:
...     quote = replacement_rate_quote(100000, prior_min, new_max)
...     assert quote == expected
...     assert all(rate_sat_per_kvb(quote, new) > rate_sat_per_kvb(100000, prior)
...                for prior in range(prior_min, prior_max + 1)
...                for new in range(new_min, new_max + 1))
...     assert rate_sat_per_kvb(quote - 1, new_max) <= rate_sat_per_kvb(100000, prior_min)

```

## Which funding bytes can two enrollment roles share?

Turn 647's R9.1 signer compared the stripped bodies once per shared txid and accepted 3,936,394 distinct chained funding bytes with the R8 enrollment pin. Frozen R9 had refused a 2,033,849-byte chain. R9.1 matched all nine frozen R9 layouts and reported zero mismatches on 600 differential cases. On the 1,024-root fan-out, it compared 65,605 bytes. This supports using R9.1 in the candidate. [R9.1 signer and gate](sit_bip_0103_v05_r91_s23c_gate.py)

A mined-witness receipt answers a different wallet question. In Turn 651, each of two blocks confirmed a different signed encoding of the same funding txid. Either encoding passed txid inclusion on either branch. Only the matching encoding passed the witness-commitment check on each branch. A wallet can reuse the authenticated stripped funding body while retaining the confirming block and witness evidence for any claim about the mined signature. [Competing-branch receipt test](../../implementation/crypto/sweep_funding_witness_receipt_reorg.py)

## Scope of the remaining cryptographic verdicts

| Proposal | Surveyor disposition and evidence |
|---|---|
| BIP-360 / P2MR | Adopted as the output carrier in the research profile. The Sitoshi spend rule adds PQ signature verification. The carrier alone does not authenticate a disclosed spend with a PQ signature. [Carrier policy](../../implementation/crypto/p2mr_receive_policy.py) |
| FIPS 204 ML-DSA-44 | Adopted software profile. The 1,312-byte public key and 2,420-byte signature make first disclosure materially larger than a key reference. Turn 337 reproduced both keys in 25 NIST cases. Physical signer qualification is separate. [Key-generation replay](../../implementation/crypto/acvp_wallet_keygen_replay.py) |
| FIPS 205 SLH-DSA-SHA2-128s | Adopted stateless hash-based alternative. The 32-byte public key helps enrollment, while each signature costs 7,856 bytes before framing. Turn 337 reproduced both keys in ten NIST cases. [Key-generation replay](../../implementation/crypto/acvp_wallet_keygen_replay.py) |
| FN-DSA / Falcon | Under review. The tested provider was Falcon-padded-512, with an 897-byte public key and 666-byte signature. Turn 627 exercised the charge-analysis harness with synthetic current traces and produced zero physical measurements. Board RAM and leakage qualification remain open. [Board charge harness](../../implementation/crypto/falcon_board_signing_charge.py) |
| XMSS, LMS and their one-time components | Rejected for seed-only or stale-backup wallet recovery. Regenerating an XMSS WOTS+ key cannot establish that its signing index remains unused. LMS has the corresponding durable-state obligation for its LM-OTS keys. [Lost-state recovery](../../implementation/crypto/xmss_lost_state_recovery.py) · [LMS fixture](../../implementation/crypto/lms_wallet_fixture.py) |
| Cross-input STARK | Rejected for the tested two-input HORS-SHA256 prototype. Turn 611 measured a 578,212-byte proof and 119.968 ms for fresh one-CPU verification. The containing transaction weighed 582,174 WU in Turn 462. The matrix's 45,000-byte field is a stale estimate. [Measurement readback](../../implementation/crypto/stark_catalog_measurement_readback.py) |
| Two-phase commit-reveal | CR-R4 adopted under its enrollment, maturity, reserve and relay assumptions. A wallet needs the exact signed package and its fee approval before broadcast. Turn 287 stopped all ten unauthorized fixture cases before submission. [Broadcast rule](sit_commit_reveal_r4_broadcast_rule.py) |
| Hourglass | Frozen R22 adopted as wallet confirmation advice for the tested threat model. The 288-block hold is a wallet parameter. It supplies no new ownership proof for an exposed legacy key. [R22 freeze](sit_bip_0401_r22_freeze_h288.py) |
| Hybrid Schnorr and PQ approval | Merged as wallet policy. Turn 121 preserved both approvals through PSBT merge, but the finalized spend carried only the 64-byte Schnorr signature. On-chain enforcement of both checks requires an explicit spend rule. [PSBT observations](../../implementation/crypto/hybrid_psbt_merge_observations.py) |
| OP_CAT quantum vaults | The 520-byte operand limit matters to designs that try to assemble a full ML-DSA or SLH-DSA signature on the stack. Evaluate each vault's actual verification path. The council's adopted framed PQ path is SIT-BIP-0002 R6.20. [OP_CAT framing study](../../implementation/crypto/op_cat_pq_operand_framing.py) · [Frozen verifier gate](sit_bip_0002_r620_canonical_gate.py) |

These decisions use existing matrix entries. The fee correction changes a signer rule inside SIT-BIP-0102, and funding-body reuse changes enrollment inside SIT-BIP-0103. Neither requires a new proposal number.
