"""Does an ordered migration transcript identify a pre-compromise owner?

The fixture starts after two parties have identical legacy authorization power.
Legacy authorization is modeled as an eligibility predicate satisfied by both.
Each party independently generates a real PQ key and approves its own opening.
The original-owner label belongs to the test oracle alone. Swapping that label
preserves the entire public history, including all signatures and chain order.

The comparison fixture gives the verifier an authenticated key commitment in
coin state before compromise and requires every migration to satisfy it. This
assumption models previously enrolled coins. The fixture does not provide a way
to insert that commitment retrospectively into an existing Bitcoin output.

The encodings and heights below are local test fixtures. No Bitcoin wire format,
activation rule, hardware performance or outcome for hidden legacy keys is implied.
"""

from dataclasses import dataclass, replace
from hashlib import sha256
from itertools import permutations
import json
import secrets

import oqs
import z3


COIN = sha256(b'Sitoshi registration fixture coin').digest() + bytes(4)
OTHER_COIN = sha256(b'Sitoshi independent fixture coin').digest() + bytes(4)
DELAY = 2
ORDERS = tuple(permutations(range(2)))


def digest(domain, *fields):
    h = sha256()
    for field in (domain, *fields):
        h.update(len(field).to_bytes(4, 'big'))
        h.update(field)
    return h.digest()


@dataclass(frozen=True)
class Opening:
    public_key: bytes
    destination: bytes
    salt: bytes
    signature: bytes

    def commitment(self, coin, profile):
        return digest(b'Sitoshi/test/registration/v1', coin, profile.encode('ascii'),
                      self.public_key, self.destination, self.salt)

    def key_anchor(self, coin, profile):
        return digest(b'Sitoshi/test/enrolled-key/v1', coin, profile.encode('ascii'),
                      self.public_key)


def approval_message(commitment):
    return digest(b'Sitoshi/test/migration-approval/v1', commitment)


def make_opening(profile, party):
    destination = b'\x51\x20' + sha256(bytes([party])).digest()
    with oqs.Signature(profile) as signer:
        opening = Opening(bytes(signer.generate_keypair()), destination,
                          secrets.token_bytes(32), b'')
        message = approval_message(opening.commitment(COIN, profile))
        return replace(opening, signature=bytes(signer.sign(message)))


def accepts(verifier, profile, coin, published, committed_at, revealed_at,
            opening, prior_anchor=None):
    if revealed_at < committed_at + DELAY:
        return False
    if prior_anchor is not None and opening.key_anchor(coin, profile) != prior_anchor:
        return False
    if opening.commitment(coin, profile) != published:
        return False
    return bool(verifier.verify(approval_message(published), opening.signature,
                                opening.public_key))


def negative_controls(verifier, profile, openings):
    first, second = openings
    published = first.commitment(COIN, profile)
    changed = replace(first, destination=second.destination)
    changed_publication = changed.commitment(COIN, profile)
    moved_publication = first.commitment(OTHER_COIN, profile)
    cases = {
        'early_reveal': (COIN, published, 10, 10 + DELAY - 1, first),
        'destination_changed_after_commit': (COIN, published, 10, 20, changed),
        'new_commitment_with_old_approval': (COIN, changed_publication, 10, 20, changed),
        'other_coin_with_old_approval': (OTHER_COIN, moved_publication, 10, 20, first),
        'other_claimants_signature': (COIN, published, 10, 20,
                                      replace(first, signature=second.signature)),
        'other_claimants_prior_anchor': (COIN, published, 10, 20, first,
                                         second.key_anchor(COIN, profile)),
    }
    outcomes = {name: accepts(verifier, profile, *args) for name, args in cases.items()}
    assert not any(outcomes.values()), outcomes
    assert accepts(verifier, profile, COIN, published, 10, 10 + DELAY, first)
    return outcomes


def profile_receipt(profile):
    openings = tuple(make_opening(profile, i) for i in range(2))
    commits = tuple(o.commitment(COIN, profile) for o in openings)
    anchors = tuple(o.key_anchor(COIN, profile) for o in openings)
    assert len(set(anchors)) == len(set(commits)) == 2
    correct = {'first_commit': 0, 'first_reveal': 0, 'prior_enrollment': 0}
    worlds = 0
    with oqs.Signature(profile) as verifier:
        controls = negative_controls(verifier, profile, openings)
        for commit_order in ORDERS:
            for reveal_order in ORDERS:
                committed = {party: 10 + j for j, party in enumerate(commit_order)}
                revealed = {party: 20 + j for j, party in enumerate(reveal_order)}

                def eligible(prior_anchor=None):
                    return {i for i, o in enumerate(openings)
                            if accepts(verifier, profile, COIN, commits[i], committed[i],
                                       revealed[i], o, prior_anchor)}

                public_candidates = eligible()
                assert public_candidates == {0, 1}
                first_commit = min(public_candidates, key=committed.__getitem__)
                first_reveal = min(public_candidates, key=revealed.__getitem__)
                for owner in range(2):
                    worlds += 1
                    correct['first_commit'] += int(first_commit == owner)
                    correct['first_reveal'] += int(first_reveal == owner)
                    anchored = eligible(anchors[owner])
                    assert anchored == {owner}
                    correct['prior_enrollment'] += int(anchored == {owner})
    assert correct == {'first_commit': 4, 'first_reveal': 4, 'prior_enrollment': 8}
    return {'profile': profile, 'owner_order_cases': worlds, 'correct_selections': correct,
            'negative_control_accepted': controls, 'public_key_B': len(openings[0].public_key),
            'raw_signature_B': len(openings[0].signature), 'key_anchor_B': len(anchors[0])}


def indistinguishability_bound():
    # For any selector on one fixed public history these probabilities are the
    # same across both owner assignments. Remaining probability means abstain.
    pick_a, pick_b = z3.Reals('pick_a pick_b')
    half = z3.RealVal('1/2')
    solver = z3.Solver()
    solver.add(pick_a >= 0, pick_b >= 0, pick_a + pick_b <= 1)
    solver.push()
    solver.add(pick_a > half, pick_b > half)
    strict = solver.check()
    solver.pop()
    solver.add(pick_a == half, pick_b == half)
    tie = solver.check()
    assert strict == z3.unsat and tie == z3.sat
    return {'better_than_half_in_both_owner_assignments': str(strict),
            'fair_choice_attains_half_in_both': str(tie)}


def resolve_profiles():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    slh_names = ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SLH-DSA-PURE-SHA2-128s')
    slh = next((name for name in slh_names if name in enabled), None)
    if 'ML-DSA-44' not in enabled or slh is None:
        raise RuntimeError('Required pure ML-DSA-44 and SLH-DSA-SHA2-128s backends unavailable')
    return ('ML-DSA-44', slh)


if __name__ == '__main__':
    receipt = {'liboqs': oqs.oqs_version(), 'z3': z3.get_version_string(),
               'selector_bound': indistinguishability_bound(),
               'profiles': [profile_receipt(p) for p in resolve_profiles()],
               'scope': 'Identical legacy authority at registration. Prior enrollment is authenticated coin state. Fresh random keys and salts; invariant results.'}
    print(json.dumps(receipt, indent=2, sort_keys=True))
    print('PASS registration ordering, prior enrollment, PQ controls and selector bound')
