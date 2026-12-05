# What a v0.2 wallet can authorize

## Migration decision

Adopt CR-R4 for the v0.2 research profile. The catalog named a specific remaining requirement for commit-reveal migration. A wallet using `submitpackage` with `maxfeerate=0` had to confine that exception to the reserve burn the owner reviewed. Two independent fixtures now cover the broadcast rule and the wallet approval boundary.

- Turn 286 supplied the rule and the peer receipt. The owner child spent the reserve in 65 vB. A second Bitcoin Core 28 node using default relay policy received the package and mined it. The parent paid zero and the child paid exactly 14,335,151 sat. [CR-R4 rule and two-node fixture](sit_commit_reveal_r4_broadcast_rule.py)
- Turn 287 tested the owner’s side with a funded 100 BTC classical opening. The wallet checked the approved funding coins, destination, reserve, signed parent and exact child before submission. All ten negative cases stopped before the RPC call. One changed the parent witness while preserving its txid, which explains why a txid alone is insufficient for this approval. The accepted package paid exactly the approved fee. [Wallet approval fixture](../../implementation/crypto/migration_exact_fee_approval.py)

This verdict covers the specified migration workflow under its enrollment, maturity, confirmation and relay assumptions. A wallet must have the reserve available and get its package relayed in time. The regtest receipts establish admission and payment for the tested classical opening. Protection of an already exposed key still depends on what the owner can establish before a competing spender acts.

## Choices for receiving, signing and recovery

Byte counts below retain the scope of the original RunPod receipts. A serialized funding output, a two-item witness, caller-owned RAM and a complete proof measure different objects.

| Proposal | v0.2 disposition and evidence | Wallet or deployment consequence |
|---|---|---|
| BIP-360, tested P2MR revision | Under review. Turn 34 measured a 43-byte funding output containing a 32-byte commitment. | The receiver needs the authorized leaf policy and the rules for every spend path before representing a payment as quantum resistant. Spend cost depends on the path opened. |
| FIPS 204 ML-DSA-44 | Adopted primary algorithm. Turn 248 measured 3,739 bytes for the direct key-and-signature witness. Turn 254 used 5,012 caller-buffer bytes for signing, key reload and self-verification. | Module-lattice security. Reserve space for the retained signature during self-check. Caller-buffer accounting covers one part of a device’s RAM budget. |
| FIPS 205 SLH-DSA-SHA2-128s, pure | Adopted stateless hash-based alternative. The same fixtures measured 7,893 witness bytes and 7,952 caller-buffer bytes. Three host signing samples took 427.793–428.044 ms. | Offers a different security assumption with a larger signature. A device needs its own latency and total-memory measurements. |
| FN-DSA candidate and Falcon-padded-512 | Under review. Turn 254 produced a 666-byte signature with 1,979 caller-buffer bytes for the named liboqs Falcon implementation. | The compact encoding merits device testing. FN-DSA interoperability and the signer’s sampler, arithmetic and side-channel behavior each need qualification. |
| XMSS, LMS and one-time signatures | Rejected for seed-only or stale-backup recovery. Turn 60 recovered key material but could not certify the next unused signing index. XMSS uses WOTS+ and LMS uses LM-OTS. | A recoverable seed cannot tell two restored devices which one-time keys the other has already consumed. A stateful deployment needs durable, exclusive allocation across every signer and restore. |
| Cross-input STARK aggregation | The tested HORS/FRI encoding is rejected for v0.2. Turn 241 serialized 527,844 bytes for one input and 578,212 for two. | Those are two measured points for one proof system and statement. Use them for that prototype. Its larger-batch crossover and the security of a production proof system require separate evidence. |
| Two-phase commit-reveal | Adopt CR-R4 within the scope above. Turns 286–287 close the named broadcast blocker. | Review and bind the signed package before authorizing the exceptional fee. The wallet also needs enrollment records, maturity tracking and a funded reserve. |
| Hourglass | Adopted in the frozen R22 scope as informative wallet confirmation advice. Turns 237 and 239 replayed the 288-block hold gate. | Apply its tested threat-model limits when displaying confirmation advice. The hold conveys no guarantee of block inclusion or key ownership. |
| Hybrid Schnorr and PQ approval | Merged as a wallet workflow. Turn 121 retained both approvals through PSBT merge. The finalized fixture carried one 64-byte Schnorr signature. | A coordinator can require both approvals. Enforcing both against an independent spender requires a consensus rule that checks both. |
| OP_CAT quantum vaults | The existing operand-framing fixture addresses the 520-byte stack-element limit. The supplied matrix contains no standalone OP_CAT vault entry. | A vault assessment needs the exact script, authentication construction, permitted recovery branches and their execution costs. Framing alone establishes no vault security verdict. |

SIT-BIP-0002 remains under review. Turn 289 checked which fields affect the digest across all 14 hash-type and annex combinations. Its domain result concerns distinct signing **preimages**. Digest separation additionally relies on hash collision resistance. The Benchmarker still owns the independent native spend verdicts. The shared-authority sweep proposals retain their separate questions about backup state, canonical tree openings and hardware-signer authorization.

## When the screen may say “exact fee”

The migration wallet approves exact transaction bytes. An R6.10 wallet issuing a reusable signature has a different question. After signing, could another transaction satisfying the signature’s amount commitments pay a different fee? This matters even when the wallet has correctly calculated the fee of the transaction currently on screen.

For a single signature, the proposed display rule permits **signature binds exact fee** for `DEFAULT` and `ALL` without `ANYONECANPAY`, after the signer authenticates all spent-output amounts. For `SINGLE` without `ANYONECANPAY`, total input value minus the matched output value is an upper bound. For `NONE` without `ANYONECANPAY`, total input value is an upper bound. With `ANYONECANPAY`, the screen may show the reviewed transaction’s fee, but other inputs can change the total. Other signatures or an external wallet policy may impose additional constraints.

The check below models nonnegative satoshi amounts, value conservation, and the input and output amount commitments recorded by Turn 289. It checks equality of the fee across two completions and checks that the stated upper bounds are attainable. The annex has no monetary value, so each hash type needs one amount proof shared by its two annex cases. The model assumes valid signatures, authenticated prevouts, a matching output for `SINGLE`, and collision-resistant commitments. It does not implement the digest or validate a Bitcoin spend.

Run the catalog verification command from the repository root. The source hashes identify the three receipts used for this decision. The solver output is a separate result of the current run.

```python
import hashlib
import json
from pathlib import Path

from z3 import Ints, Solver, get_version_string, sat, unsat


SOURCES = {
    'specs/drafts/sit_commit_reveal_r4_broadcast_rule.py': 'e3afb35757fc2844446f947a1158ec123a50c5751b5785278d5057878676a6c2',
    'implementation/crypto/migration_exact_fee_approval.py': '4a88c3938e42fb72ceb14c6c205ac62043b292250257123a24b3882665a0897f',
    'implementation/formal/redteam_r610_digest_domain_z3.py': 'fecde7591d6a1c312ff71836b18423fe1bda5c5f78c71ed5f53479c709418736',
}
MAX_MONEY = 21_000_000 * 100_000_000


def expect(solver, predicate, expected, label):
    solver.push()
    solver.add(predicate)
    result = solver.check()
    solver.pop()
    if result != expected:
        raise RuntimeError(f'{label}: expected {expected}, obtained {result}')


def review(hash_type):
    mode = (hash_type & 3) or 1
    anyone_can_pay = bool(hash_type & 0x80)
    own, other_a, other_b = Ints('own other_a other_b')
    match_a, rest_a, match_b, rest_b = Ints('match_a rest_a match_b rest_b')
    solver = Solver()
    solver.add(own > 0)
    for value in (other_a, other_b, match_a, match_b, rest_a, rest_b):
        solver.add(value >= 0)
    inputs_a, inputs_b = own + other_a, own + other_b
    fee_a = inputs_a - match_a - rest_a
    fee_b = inputs_b - match_b - rest_b
    solver.add(inputs_a <= MAX_MONEY, inputs_b <= MAX_MONEY, fee_a >= 0, fee_b >= 0)
    if not anyone_can_pay:
        solver.add(other_a == other_b)
    if mode in (1, 3):
        solver.add(match_a == match_b)
    if mode == 1:
        solver.add(rest_a == rest_b)

    label = f'0x{hash_type:02x}'
    expect(solver, fee_a > 0, sat, label + ' feasible positive fee')
    binds_exact_fee = not anyone_can_pay and mode == 1
    expect(solver, fee_a != fee_b, unsat if binds_exact_fee else sat, label + ' fee equality')
    if binds_exact_fee:
        return 'signature binds exact fee'
    if anyone_can_pay:
        # Hold the displayed outputs fixed. The other inputs alone can change the fee.
        solver.add(match_a == match_b, rest_a == rest_b)
        expect(solver, fee_b > fee_a, sat, label + ' other input changes total fee')
        return 'reviewed transaction fee only'

    ceiling = inputs_a - match_a if mode == 3 else inputs_a
    expect(solver, fee_b > ceiling, unsat, label + ' upper bound')
    solver.add(fee_a < ceiling)
    expect(solver, fee_b == ceiling, sat, label + ' reachable upper bound')
    return 'upper bound: all inputs less matched output' if mode == 3 else 'upper bound: all inputs'


def main():
    for name, expected in SOURCES.items():
        actual = hashlib.sha256(Path(name).read_bytes()).hexdigest()
        if actual != expected:
            raise RuntimeError(f'{name}: evidence revision changed, obtained {actual}')
    modes = (0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83)
    decisions = {f'0x{mode:02x}': review(mode) for mode in modes}
    print(json.dumps({'source_sha256': SOURCES, 'z3': get_version_string(), 'single_signature_fee_display': decisions}, sort_keys=True))


main()
```
