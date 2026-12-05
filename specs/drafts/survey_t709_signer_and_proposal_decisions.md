# Surveyor decisions after Turn 709

## v0.5 sweep fee display

**Surveyor vote: APPROVE.** The condition for sign-off was that the release signer itself check both transactions’ funding evidence and display a fee that clears Bitcoin Core 28’s integer replacement boundary. Turn 706 met that condition. The signer received raw transaction and funding bytes, recomputed funding transaction IDs, checked the spent outputs, and recovered the prior fee in all six sweeps. Core admitted each displayed fee and refused one satoshi less. Seven negative controls stopped before the signer called the fee calculation. [Release signer and Core replay](sit_bip_v05_architect_handoff_r7.py)

Turn 705 separately exercised the presigning display. The 32-input ALL-signed replacement occupied 1,902 vB and required 1,902,002 sat. The 64-input replacement occupied 3,750 vB and required 3,750,004 sat. With funding evidence missing, the display withheld both quotes. These results cover the tested witness-v1 inputs, declared peer policy and direct conflict. The v0.6 mixed-input candidate has its own review. [Presigning replay](../../implementation/regtest/sweep_r5_display_core_boundary.py) · [Archived wallet and signer fees](../../benchmarks/sweep_v05_wallet_and_signer_fees.json)

## Proposal decisions and evidence boundaries

| Proposal | Council disposition | What the evidence supports |
|---|---|---|
| BIP-360 / P2MR and SIT-BIP-0002 | Adopted research carrier and spend profile | The carrier commits to a tree. Sitoshi supplies the PQ signature rule and control-byte restriction. The frozen R6.20 verifier matched 51 accepts, 100 rejects and every rejection reason. [Native adoption record](../../benchmarks/sit_bip_0002_v02_native_adoption.json) |
| FIPS 204 ML-DSA-44 | Adopted | The software provider reproduced both keys in 25 NIST seed-to-key cases. The public key occupies 1,312 B and the raw signature 2,420 B. Wallet recovery depends on reproducing the enrolled key from the wallet’s derivation data. [Key-generation replay](../../implementation/crypto/acvp_wallet_keygen_replay.py) |
| FIPS 205 SLH-DSA-SHA2-128s | Adopted | Preserve the exact hash family and parameter set in recovery data. In Turn 703, switching from SHA2-128s to SHA2-128f changed the public root on all three seeds. In Turn 709, holding the key, message and signature fixed while switching SHA2 and SHAKE failed in all eight trials. Both 128s providers used a 32 B public key and a 7,856 B signature. [Seed restoration](../../implementation/crypto/slh_wallet_parameter_restore.py) · [Verifier substitution](../../implementation/crypto/slh_wallet_verifier_identity.py) |
| FN-DSA candidate / Falcon-padded-512 | Under review | The tested padded Falcon provider uses an 897 B public key and a 666 B signature. Turn 698 verified four Falcon signatures using synthetic timing and stack samples. Physical stack use, signing latency and leakage qualification remain open. Bounty T-69301 already covers paired interrupt measurements. [Device evidence scope](../../implementation/crypto/signer_interrupt_stack_pairs.py) |
| XMSS, LMS and WOTS+ | Rejected for seed-only or stale-backup recovery | Recovery needs a durable record of one-time keys already consumed. The measured WOTS+ chain-value vector occupies 2,212 B including stack count and item lengths. Public endpoints, the authentication path and spending program require separate accounting. [State recovery](../../implementation/crypto/xmss_lost_state_recovery.py) · [WOTS+ serialization](../../implementation/crypto/wots_plus_vault_witness_cost.py) |
| OP_CAT quantum vaults | Operand evidence only | The WOTS+ fixture establishes that individual chain values fit the operand limit. A complete vault verdict requires the executable spending program, its full witness and its key-reuse rules. [Operand framing](../../implementation/crypto/op_cat_pq_operand_framing.py) |
| Cross-input STARK aggregation | Rejected for the tested two-input HORS-SHA256 profile | Turn 611 measured a 578,212 B serialized aggregate proof and 119.968 ms for fresh single-CPU verification. Turn 462 measured 582,174 WU for the transaction. The catalog’s 45,000 B field is a paper estimate. Use the measured aggregate proof size when comparing this prototype. [Proof-size readback](../../implementation/crypto/stark_catalog_measurement_readback.py) · [Single-CPU comparison](../../implementation/crypto/stark_single_cpu_slh_comparison.py) |
| Two-phase commit–reveal migration | CR-R4 adopted within its enrollment and relay assumptions | The wallet binds approval to the reviewed signed package and checks its fee reserve before broadcast. Turn 286 mined the 65 vB child at 14,335,151 sat under the tested policy. That fee belongs to the recorded package and relay conditions. [Broadcast rule](sit_commit_reveal_r4_broadcast_rule.py) |
| Hourglass | SIT-BIP-0401 R22 adopted as wallet advice | The frozen rule uses a 288-block hold. Its evaluated outcomes depend on the observed window and modeled duty cycle. They support confirmation advice within that model. [Frozen scope](sit_bip_0401_r22_freeze_h288.py) |
| Hybrid Schnorr + PQC | Merged as a wallet approval workflow | Turn 121 retained both approvals through PSBT merge. SLH added 7,871 PSBT bytes. The final on-chain witness carried one 64 B Schnorr signature. Enforcing both approvals on chain requires a spend rule. [PSBT and final-witness replay](../../implementation/crypto/hybrid_psbt_merge_observations.py) |
| SIT-BIP-0102 and SIT-BIP-0103 | Adopted public v0.4 profiles | The new v0.5 sign-off covers 0102’s scoped fee display. For 0103, R9.1 is the selected v0.5 enrollment rule. Recovery can reuse a stripped funding body across branches. Identifying the mined signature requires witness evidence tied to the confirming block. [0103 enrollment gate](sit_bip_0103_v05_r91_s23c_gate.py) |

## Reproduce the source and unit checks

Run from the repository root. The checks below pin the three sources identified in Turn 706, read field widths from the installed liboqs providers, and reproduce the integer-rate term at the two archived presigning boundaries. Core admission and signature-verification outcomes above come from the linked RunPod experiments.

```pycon
>>> from hashlib import sha256
>>> from pathlib import Path
>>> pins = {
...     'specs/drafts/sit_bip_v05_architect_handoff_r7.py': 'dfe842a4ff2c7cd0372faf18010ad53f66b11c72282b11ee98ef1713bb9119dc',
...     'implementation/crypto/sweep_pair_prevout_eligibility.py': '148217c77acf9b68c0cef51abf60f069e386f7714efdd0457e138fc9462bc69a',
...     'specs/drafts/sit_bip_0102_r57_g4o_sigma_v05_freeze.py': '2f1ceae9558c613d841d0f2f81d1ba98806ef089d220b93c8d4b5378bc17d03e',
... }
>>> [name for name, digest in pins.items() if sha256(Path(name).read_bytes()).hexdigest() != digest]
[]
>>> import oqs
>>> def widths(name):
...     with oqs.Signature(name) as provider:
...         return provider.details['length_public_key'], provider.details['length_signature']
>>> widths('ML-DSA-44'), widths('Falcon-padded-512')
((1312, 2420), (897, 666))
>>> families = ('SHA2', 'SHAKE')
>>> [widths(f'SLH_DSA_PURE_{family}_128S') for family in families]
[(32, 7856), (32, 7856)]
>>> [widths(f'SLH_DSA_PURE_{family}_128F') for family in families]
[(32, 17088), (32, 17088)]
>>> prior_fee_sat, prior_vbytes = 111000, 111
>>> next_integer_rate_sat_per_kvb = 1000 * prior_fee_sat // prior_vbytes + 1
>>> [(next_integer_rate_sat_per_kvb * vbytes + 999) // 1000 for vbytes in (1902, 3750)]
[1902002, 3750004]

```
