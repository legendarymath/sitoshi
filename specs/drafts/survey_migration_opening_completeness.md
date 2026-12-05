# Which migration keys still count after a reorg?

A wallet can retain a valid opening even after its registration leaves the active chain. It should count the key toward timely enrollment only while an eligible registration carries the matching evidence. This distinction also matters when two registrations name the same key. An opening that matches the later registration cannot fill a missing opening for the earlier one.

## Wallet decision

For one deposit and a specified active tip, select registrations whose funding and registration are confirmed by the cutoff. Let **U** be their distinct key identifiers. Let **V** be the identifiers for which at least one of those registrations has a verified opening. Report `len(V)` verified, `len(U - V)` unresolved, and `len(U)` as the upper bound from the visible registrations. An unresolved commitment may never open. Even when both bounds coincide, identifying the intended owner requires separate evidence.

Store a successful opening against the complete committed statement and seal. A failed delivery cannot erase an earlier success. On a chain change, recompute eligibility even when the wallet has received no new opening. A wallet which pruned the registration history also needs a way to recover its inventory before presenting the upper bound as complete.

Turn 172 measured 141 and 188 vB for the paired signed funding transactions in its late control. The 3,732 bytes cover the ML-DSA-44 public key and signature alone. Turn 177 established the distinct-key bounds on a fixed ticket set. The executable check below exercises changing eligibility with real liboqs signatures. Its deposit identifiers, statement encoding and chain views are test fixtures. Bitcoin inclusion, transaction authorization and discovery remain the responsibility of the chain reader. The Bitcoin observations are recorded in `implementation/crypto/migration_funding_proof_seal.py` and `implementation/regtest/migration_receipt_reconfirmation.py`.

## Survey and council disposition

| Proposal family | Evidence and wallet consequence | Decision supported by the evidence |
|---|---|---|
| BIP-360 / P2QRH, tested P2MR revision | Turn 34 measured a 43-byte funding output. Restoring the root identifies a deposit. Assessing its spend protection also requires the authorized leaves and their active spending rules. | Keep receive-policy review open. A wallet can recognize funds before it can certify their recovery policy. |
| FIPS 204 ML-DSA-44 | Turn 147 independently reproduced the 1,312-byte public key and 2,560-byte expanded secret key for three public seeds. The signature occupies 2,420 bytes. The scheme relies on module-lattice assumptions. | Keep the tested seed-expansion profile. Device memory, signing latency and derivation from the wallet backup still need device-level evidence. |
| FIPS 205 SLH-DSA-SHA2-128s | Turn 107 streamed the 7,856-byte hash-based signature in 491 writes. Turn 128 recovered the enrolled 32-byte public key. A small output buffer alone gives no bound on the signing stack. | Keep the stateless hash-based option under review pending peak memory and end-to-end signing time on the target wallet. |
| FN-DSA / FIPS 206 work and the tested Falcon backend | Turns 40 and 115 cover a 666-byte padded Falcon-512 signature. Exact-width admission settles a framing question for that backend. The NTRU-lattice signer also needs accurate, side-channel-resistant sampling. | Carry forward the Falcon encoding result. FN-DSA interoperability needs matching vectors, and hardware qualification needs the actual sampler and device. |
| XMSS, LMS and WOTS+ | XMSS uses WOTS+ one-time signatures. LMS uses LM-OTS. Both tree-based wallet designs need a durable record of used or reserved leaves. Turn 60 found that restoring a stale copy could leave the next safe index unknown. | Retain rejection for seed-only or stale-backup recovery. A coordinated stateful signer has a different recovery contract. |
| Cross-input STARK aggregation | Turn 47 verified underlying authorizations. The catalog's 45,000-byte proof is a scenario input. Proof size, verifier soundness and prover resources depend on the actual construction. | Keep under review until a serialized proof and independent verifier bind the ordered inputs, enrolled owners and payment. |
| Two-phase commit-reveal migration | Turns 163, 172 and 177 separate ticket discovery, timely evidence of signing and the count of distinct keys. Multiple keys can supply evidence for one deposit. | Keep the enrollment evidence. Intended-owner selection remains open. |
| Hourglass / SIT-BIP-0401 | Turn 176 made confirmation depth advisory under R14. Turn 170 found different relay histories for identical block bytes. Turn 174 measured depth of at least 13 at a count rate of 0.0396 in its congestion model. R14 retains the R13 scoring rule. | Retain the deployment veto. A reviewer restoring from blocks needs a specified treatment of missing relay evidence. The release also needs to say how congestion affects its depth advice. |
| Hybrid Schnorr + PQ approval | In Turn 121 the SLH approval added 7,871 PSBT bytes. The final on-chain witness carried a 64-byte Schnorr signature. Approval depends on the releasing wallet verifying the PQ signature before finalization. | Retain the wallet-policy merge. This fixture supplies no Bitcoin consensus enforcement of the second signature. |
| OP_CAT quantum vaults | The operand-framing fixture in `implementation/crypto/op_cat_pq_operand_framing.py` addresses the 520-byte stack-element limit. Chunking a signature leaves the construction responsible for verifying its authorization and bounding execution. | Require an executable spend and restore path for the claimed vault. Carry oversized-operand work in the existing SIT-BIP-0002 review. |

The original proposals already cover several of these limitations. SIT-BIP-0002 incorporates the typed operands, first-use disclosure, key references and work pricing. Turn 166 supports retaining its verification charge when keys are reused. SIT-BIP-0101 remains the independent-salt backup baseline. SIT-BIP-0102 still needs the wallet encoder checked against the canonical tree-opening validator. SIT-BIP-0103 still needs shared ML-DSA authorization on a hardware signer. This wallet accounting change fits the existing migration review and requires no new consensus format.

## Executable evidence check

The verifier extracts this single Python block and runs it as a script. Each row of output reports the verified keys, unresolved keys and upper bound. The chain views are supplied explicitly so that a later implementation can exercise the same wallet decisions using its own validated index.

```python
from dataclasses import dataclass, replace
from hashlib import sha256
from itertools import permutations
import json

import oqs


ALG = 'ML-DSA-44'
CUTOFF = 100


def digest(data):
    return sha256(data).digest()


def outpoint(label):
    return digest(label) + bytes(4)


@dataclass(frozen=True)
class Ticket:
    deposit: bytes
    nonce: bytes
    key_id: bytes
    seal: bytes


@dataclass(frozen=True)
class Inclusion:
    ticket: Ticket
    funding_height: int
    registration_height: int


def statement(deposit, nonce, key_id):
    assert (len(deposit), len(nonce), len(key_id)) == (36, 32, 32)
    return b'Sitoshi survey fixture/v1\x00' + deposit + nonce + key_id


def issue(signer, pubkey, deposit, label):
    nonce = digest(label)
    key_id = digest(pubkey)
    signature = signer.sign(statement(deposit, nonce, key_id))
    return Ticket(deposit, nonce, key_id, digest(signature)), (pubkey, signature)


def observe(verified, verifier, ticket, opening):
    pubkey, signature = opening
    if (len(pubkey), len(signature)) != (1312, 2420):
        return False
    if digest(pubkey) != ticket.key_id or digest(signature) != ticket.seal:
        return False
    if not verifier.verify(statement(ticket.deposit, ticket.nonce, ticket.key_id), signature, pubkey):
        return False
    verified.add(ticket)
    return True


def project(verified, chain_view, deposit):
    eligible = {row.ticket for row in chain_view if row.ticket.deposit == deposit
                and 0 <= row.funding_height <= row.registration_height <= CUTOFF}
    upper = {ticket.key_id for ticket in eligible}
    lower = {ticket.key_id for ticket in eligible & verified}
    return lower, upper - lower


def run():
    deposit = outpoint(b'deposit')
    other = outpoint(b'other deposit')
    with oqs.Signature(ALG) as alice, oqs.Signature(ALG) as bob, oqs.Signature(ALG) as verifier:
        pa = alice.generate_keypair()
        pb = bob.generate_keypair()
        a, oa = issue(alice, pa, deposit, b'A')
        ar, ora = issue(alice, pa, deposit, b'A repeat')
        b, ob = issue(bob, pb, deposit, b'B')
        br, obr = issue(bob, pb, deposit, b'B different registration')
        bl, obl = issue(bob, pb, deposit, b'B late')
        other_b, other_open = issue(bob, pb, other, b'B other deposit')
        assert a.key_id == ar.key_id and b.key_id == br.key_id == bl.key_id == other_b.key_id
        assert a.key_id != b.key_id
        labels = {a.key_id: 'A', b.key_id: 'B'}
        seen = set()
        rows = []

        def snapshot(name, view, expected_verified, expected_unresolved):
            lower, pending = project(seen, view, deposit)
            names = lambda ids: sorted(labels[key] for key in ids)
            actual = names(lower), names(pending)
            assert actual == (expected_verified, expected_unresolved), (name, actual)
            rows.append(dict(case=name, verified=actual[0], unresolved=actual[1], upper=len(lower | pending)))

        base = [Inclusion(a, 90, 96), Inclusion(ar, 91, 97), Inclusion(br, 92, 98),
                Inclusion(bl, 93, CUTOFF + 1), Inclusion(other_b, 94, 99)]
        at_cutoff = Inclusion(b, 95, CUTOFF)
        active = base + [at_cutoff]
        for ticket, opening in ((a, oa), (ar, ora), (bl, obl), (other_b, other_open)):
            assert observe(seen, verifier, ticket, opening)
        snapshot('withheld', active, ['A'], ['B'])
        assert not observe(seen, verifier, b, obr)
        assert not observe(seen, verifier, b, (pb, ob[1][:-1]))
        snapshot('mismatched delivery', active, ['A'], ['B'])
        assert observe(seen, verifier, b, ob)
        assert not observe(seen, verifier, b, obl)
        snapshot('corrected then mismatched again', active, ['A', 'B'], [])
        snapshot('matching registration disconnected', base, ['A'], ['B'])
        snapshot('matching registration reconfirmed beyond cutoff', base + [replace(at_cutoff, registration_height=CUTOFF + 1)], ['A'], ['B'])
        snapshot('matching registration restored at cutoff', active, ['A', 'B'], [])
        snapshot('same-key repeat survives', [row for row in active if row.ticket != a], ['A', 'B'], [])
        snapshot('all timely B registrations removed', [row for row in base if row.ticket != br], ['A'], [])

        # Preserve a matching signature seal while changing the signed statement.
        wrong_statement = replace(b, nonce=digest(b'changed statement'))
        assert not observe(seen, verifier, wrong_statement, ob)
        assert wrong_statement not in seen and br not in seen and b in seen
        for deliveries in permutations(((b, obr), (b, ob), (br, obr))):
            replay = set()
            for ticket, opening in deliveries:
                observe(replay, verifier, ticket, opening)
            assert replay == {b, br}
            assert project(replay, base, deposit) == ({b.key_id}, {a.key_id})

        print(json.dumps(dict(algorithm=ALG, raw_opening_bytes=sum(map(len, ob)), cases=rows), indent=2))
        print('PASS distinct-key projection, retry order, deposit scope and cutoff reconfirmation')


if __name__ == '__main__':
    run()
```
