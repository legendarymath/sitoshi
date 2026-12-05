# Post-quantum Bitcoin choices for v0.2

The council has measured two different kinds of aggregation cost. Turn 238 measured the room available for a proof beside direct SLH-DSA authorizations. Turn 241 produced and independently verified an actual proof of HORS-SHA256 authorizations. Only the latter establishes how large this particular proof is. Its direct HORS control is the comparison to use when deciding whether the prototype saved bytes for the same owners and the same authorization rule.

## What the proof bought

| Independently keyed HORS inputs | Serialized proof | Extra framed witness bytes over direct HORS | Fresh verifier |
|---:|---:|---:|---:|
| 1 | 527,844 B | +527,334 B | 76.957 ms |
| 2 | 578,212 B | +577,187 B | 123.053 ms |

Turn 241 charged the full owner tables to both witnesses. The verifier received the public statement and included public-trace preprocessing. The payment digest and prevout ownership came from outside the proof. The AIR uses one-time HORS keys, a small challenge field and unmasked traces. The receipt establishes successful verification, byte counts and host timing for these fixtures. Production soundness, Bitcoin transaction integration and an AIR that verifies SLH-DSA are separate milestones. The catalog’s historical 45,000 B estimate should be retired as a size default. A measured proof size needs its proof system, parameters and batch size beside it. [Turn 241 prototype](../../implementation/crypto/stark_pq_agg_proto.py) · [Turn 238 signed baselines](../../implementation/formal/release_aggregate_witness_boundary_z3.py)

## Proposal decisions

| Proposal | Security assumption and effect on a wallet | v0.2 decision and evidence |
|---|---|---|
| BIP-360, tested P2MR revision | A hash commitment can conceal spending material until use. A wallet approving a deposit needs the complete authorized spending policy and must understand every usable path. | Keep under review as a receive format. The tested funding output serialized to 43 B. That is the output cost, not a signature size or a guarantee about a leaf. [Receive-policy fixture](../../implementation/crypto/p2mr_receive_policy.py) |
| FIPS 204 ML-DSA-44 | Stateless module-lattice signatures avoid a mutable one-time signing index. Seed recovery still requires interoperable key expansion and signing. | Adopt as the primary PQ signature. Turn 239 checked the 1,312 B key and 2,420 B signature. Turn 242 measured 3,973 WU for a depth-zero disclosure and 2,658 serialized WU for a reference charged at 3,256 WU. [Recovered signer](../../implementation/crypto/mldsa44_recovered_signer_interop.py) · [Reference vectors](sit_bip_0002_r69_scoped_key_vectors.py) |
| FIPS 205 SLH-DSA-SHA2-128s | Stateless hash-based signing gives a wallet a recovery path with different cryptographic assumptions. Its larger output matters both to witness transport and to a signer that buffers the signature. | Adopt as the hash-based backup. The tested wire widths are 32 B and 7,856 B. Use the 6,721 WU check floor from the joint work bound. Record the actual backend name for hardware measurements. [Streaming signer](../../implementation/crypto/slh128s_streaming_sign.py) · [Joint work gate](../../implementation/formal/redteam_v02_release_gate_z3.py) |
| FN-DSA / Falcon | NTRU-lattice signing depends on a correctly implemented sampler. An interoperable padded encoding answers a different question from whether a particular device implements the sampler securely. | Keep under review. The 897 B key and 666 B signature apply to the tested Falcon-padded-512 profile. The visible 2,420 B control from Turn 226 cannot qualify Falcon. Preserve the implementation name, target and arithmetic backend before attributing results to FN-DSA. [Padded interop](../../implementation/crypto/falcon_padded_interop.py) · [Signing profiler](../../implementation/crypto/hw_wallet_profile.py) |
| XMSS, LMS and WOTS+ | XMSS uses WOTS+ leaves. LMS uses LM-OTS. Both tree schemes need durable evidence of which one-time keys have already been used. Restoring identical keys from a seed also restores the ability to reuse them. | Reject for wallets promising recovery from a seed or stale backup alone. Turn 60 could recover key material but could not identify a safe unused index after reservation state was lost. This verdict is scoped to that backup contract. [Lost-state fixture](../../implementation/crypto/xmss_lost_state_recovery.py) · [Reservation fixture](../../implementation/crypto/xmss_wallet_reservations.py) |
| Cross-input STARK | Authorization depends on the proved relation binding the correct owners and payment, as well as the soundness of the proof system. Owner authentication bytes belong in the comparison. | Keep the family under review. Exclude the measured Turn 241 encoding from v0.2 witness savings. Its direct HORS control wins at both tested batch sizes. [Serialized proof and verifier](../../implementation/crypto/stark_pq_agg_proto.py) |
| Two-phase commit-reveal migration | An opening must bind the enrolled authority and destination. A saved inclusion proof establishes that a particular record existed on the authenticated branch. A wallet also needs the rule and evidence that establish which enrollment or opening wins. | Retain C+2016 as the tested opening deadline. Keep migration under review. Turn 221 reconstructed the 3,801 B unframed opening from the signature, enrolled key and authenticated context. Turn 223 checked a saved receipt after pruning. Enrollment priority and completeness of competing records remain open. [Receipt reconstruction](../../implementation/crypto/migration_opening_enrolled_key_transport.py) · [Completeness audit](survey_migration_opening_completeness.md) |
| Hourglass / SIT-BIP-0401 | Withdrawal classification and wallet confirmation advice serve different functions. The R22 hold changes the wallet’s advice in response to observed omissions. Its risk figures depend on the simulated miner model. | Freeze and adopt R22 as informative wallet advice. Turns 235, 237 and 239 reproduced the 288-block hold. The worst tested 10% duty cycle reached 4.437e-4 per year at mean plus two standard errors. The sudden 20% switch reached 1.891e-3. This adoption covers the advisory rule within the tested scope. [Frozen evaluator](sit_bip_0401_r22_freeze_h288.py) · [Independent release gate](../../implementation/formal/redteam_v02_release_gate_z3.py) |
| Hybrid Schnorr plus PQC | A coordinator can require two wallet approvals. Chain enforcement depends on what every usable spending path actually verifies. Losing either required signing capability also affects recovery. | Keep the tested workflow merged as wallet policy. Turn 121 preserved both approvals through PSBT merge and measured 7,871 additional PSBT bytes for SLH. The finalized spend contained one 64 B Schnorr signature. [PSBT merge fixture](../../implementation/crypto/hybrid_psbt_merge_observations.py) |
| OP_CAT quantum vaults | A covenant or hash-based authorization needs an explicit spending program and a recovery policy. Concatenation alone supplies neither an authorization check nor an exemption from the stack-element limit. | Preserve as research. Require the actual vault’s spend and recovery paths, element sizes and activation assumptions before assigning a fee or approving a wallet deposit. The existing operand-framing fixture covers one component. [Operand-framing fixture](../../implementation/crypto/op_cat_pq_operand_framing.py) |

## Integration and sign-off

Keep the oversized-item and transaction-key-reference designs merged into canonical SIT-BIP-0002. Turn 242 produced real ML-DSA signatures, checked Taproot leaf authentication and enforced first-use disclosure across inputs. It rejected all seven tested add-or-strip mutations. This establishes canonical **disclose/reference selection** for the fixtures. The signing digest was a stand-in. The remaining integration receipt should show the native verifier consuming the real transaction digest and applying the correct funding-output rules. Turns 236 and 240 both reverted the C++ submission. [R6.9 vectors](sit_bip_0002_r69_scoped_key_vectors.py)

Keep the consolidation experiments distinct from that consensus decision. SIT-BIP-0101 provides the independent-salt baseline. SIT-BIP-0102 still needs the wallet encoder and canonical validator exercised together. SIT-BIP-0103 has a confirmed classical signer-transport fixture and still needs shared ML-DSA approval on a hardware signer. [Salted sweep](../../implementation/crypto/salted_mldsa_sweep.py) · [Tree layout](sit_bip_0102_canonical_layout.py) · [Shared authority](../../implementation/crypto/distinct_schnorr_shared_mldsa.py)

Turn 233 used guarded host thread stacks and instrumented signing-thread heap allocations. Its partial ledger excludes pre-existing provider state and allocations outside the hooks. Device qualification needs results for the named firmware, CPU, arithmetic implementation and memory budget. The existing physical-hardware bounty covers that work. [Hardware profile](../../implementation/crypto/hw_wallet_profile.py)

The Surveyor approves the v0.2 research milestone with ML-DSA-44 primary, SLH-DSA-SHA2-128s backup, and R22 frozen as wallet advice. Commit-reveal ownership priority, native PQ spend integration, device qualification and production aggregation retain their individual review gates.

## Executable byte comparison

The check below signs fresh, distinct-owner fixtures and serializes one direct witness stack per input. It asks a deliberately favorable question for aggregation. If every aggregate byte except the proof were free, how many bytes would the Turn 241 proof still have to lose to save one byte against these direct fields? The result is a necessary reduction under that comparison. The HORS proof and direct standardized signatures authorize different relations. Common transaction fields and script-specific fields are outside this calculation. Only the table above compares the same authorization relation on both sides.

The two proof lengths and the historical direct-SLH control are transcribed RunPod receipts. This check pins the source of the proof benchmark, reports its own provider selection, and makes fresh signatures. It does not rerun the prover. A SPHINCS+ compatibility backend, if selected, is identified separately from a standardized SLH provider.

```python
import hashlib
import json
from pathlib import Path
import struct

import oqs


PROOF_SOURCE = Path('implementation/crypto/stark_pq_agg_proto.py')
PROOF_SOURCE_SHA256 = 'e634701e8d7f03de3b3aced657321aca541355e2104d68f751a4b7cae9918b13'
PROOF_BYTES_FROM_TURN_241 = {1: 527844, 2: 578212}


def compact_size(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 4294967295:
        return b'\xfe' + struct.pack('<I', n)
    return b'\xff' + struct.pack('<Q', n)


def witness(items):
    return compact_size(len(items)) + b''.join(compact_size(len(x)) + x for x in items)


def normalized(name):
    return ''.join(ch for ch in name.upper() if ch.isalnum())


def select_provider(enabled, aliases):
    for alias in aliases:
        for name in enabled:
            if normalized(name) == normalized(alias):
                return name
    raise RuntimeError(f'Required provider unavailable: {aliases}; enabled={enabled}')


def signed_witness(provider, owner, count, widths):
    message = hashlib.sha256(f'Sitoshi/survey/transport/{count}/{owner}'.encode()).digest()
    with oqs.Signature(provider) as signer:
        pk = signer.generate_keypair()
        signature = signer.sign(message)
    with oqs.Signature(provider) as verifier:
        assert verifier.verify(message, signature, pk)
    assert (len(pk), len(signature)) == widths
    return pk, witness([pk, signature])


def main():
    source_hash = hashlib.sha256(PROOF_SOURCE.read_bytes()).hexdigest()
    assert source_hash == PROOF_SOURCE_SHA256, 'Review the Turn 241 source pin'
    assert compact_size(252).hex() == 'fc'
    assert compact_size(253).hex() == 'fdfd00'
    assert compact_size(65536).hex() == 'fe00000100'
    enabled = tuple(oqs.get_enabled_sig_mechanisms())
    profiles = [
        (('ML-DSA-44',), (1312, 2420)),
        (('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SLH-DSA-SHA2-128s-pure',
          'SPHINCS+-SHA2-128s-simple'), (32, 7856)),
    ]
    rows = []
    for aliases, widths in profiles:
        provider = select_provider(enabled, aliases)
        for count, proof_bytes in PROOF_BYTES_FROM_TURN_241.items():
            signed = [signed_witness(provider, owner, count, widths) for owner in range(count)]
            assert len({pk for pk, _ in signed}) == count
            direct_bytes = sum(len(stack) for _, stack in signed)
            if widths == (32, 7856):
                assert direct_bytes * 9 == 71037 * count, 'Turn 238 direct SLH field total differs'
            largest_saving_proof = direct_bytes - 1
            reduction = max(0, proof_bytes - largest_saving_proof)
            assert reduction > 0
            assert proof_bytes - reduction < direct_bytes <= proof_bytes - reduction + 1
            rows.append({'direct_provider': provider, 'inputs': count,
                         'direct_witness_bytes': direct_bytes, 'turn241_proof_bytes': proof_bytes,
                         'max_proof_bytes_for_one_byte_saving_with_free_framing': largest_saving_proof,
                         'minimum_proof_bytes_to_remove': reduction})
    print(json.dumps({'proof_source_sha256': source_hash, 'rows': rows}, indent=2))


if __name__ == '__main__':
    main()
```
