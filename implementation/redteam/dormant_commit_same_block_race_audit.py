# Red-Team audit: can a CRQC attacker tie a dormant wallet's CR-F1 commitment?
# CR-F1 (specs/drafts/sit_commit_reveal_v02_freeze.py): an opaque commitment opens
# when its depth d satisfies 144 <= d <= 2016. Nothing orders two commitments that
# mature at the same height, so conflicting openings at that height are decided by fee.
# This file measures when an attacker who learns the protected public key can get its
# own commitment into the owner's block: on the Turn 834 funding cases, and on the BIP84
# test wallet with reused and cross-encoding deposits. Offline model; no funds at risk.
import functools
import hashlib
import importlib.util
import json
import math
import random
import time
from fractions import Fraction
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
T836 = ROOT / 'implementation' / 'redteam' / 'dormant_hash160_preimage_exposure_audit.py'
T834 = ROOT / 'implementation' / 'formal' / 'release_dormant_commit_fee_key_scope_z3.py'
T833 = ROOT / 'implementation' / 'regtest' / 'dormant_sponsored_commit_restore.py'
CRF = ROOT / 'specs' / 'drafts' / 'sit_commit_reveal_v02_freeze.py'
VERIFY = 'python3 implementation/redteam/dormant_commit_same_block_race_audit.py'
MATURE_MIN, MATURE_MAX = 144, 2016
BLOCK_S = 600.0
SEED = 837
TRIALS = 200000
LATENCIES_S = (10, 60, 600, 3600)
DELAYS = (0, 1, 6)
VALUE = 100 * 10**8
DUST = 546


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def sha_file(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


@functools.lru_cache(maxsize=None)
def r_min(v):
    # CR-F3 reserve at phi = 0.99, recomputed exactly as in the frozen draft.
    phi = Fraction(99, 100)
    return math.ceil(Fraction(2060 * v) / (144 * (1 - phi) * 997940)) + 65


def opens(hc, h):
    return MATURE_MIN <= h - hc <= MATURE_MAX


def resolve(hc_owner, hc_attacker, delay, value):
    # The owner's opening confirms delay blocks after it first becomes valid.
    h_owner = hc_owner + MATURE_MIN + delay
    if not opens(hc_owner, h_owner):
        return 'attacker_owner_expired' if hc_attacker is not None else 'unspent_owner_expired'
    if hc_attacker is None:
        return 'owner'
    h_att = hc_attacker + MATURE_MIN
    if h_owner < h_att:
        return 'owner'
    if h_att < h_owner:
        return 'attacker_first'
    # Same height: two valid conflicting openings; the miner keeps the higher fee.
    owner_fee, attacker_fee = r_min(value), value - DUST
    require(attacker_fee > owner_fee, 'reserve outbids a full-value attacker bid')
    return 'same_block_auction'


def gap_sample(rng, latency):
    # The owner's key-revealing commitment enters the mempool at t=0 and confirms in the
    # next block. The attacker broadcasts its commitment at t=latency and confirms in the
    # first block after that. Returns attacker height minus owner height.
    t, gap = rng.expovariate(1.0 / BLOCK_S), 0
    while t <= latency:
        gap += 1
        t += rng.expovariate(1.0 / BLOCK_S)
    return gap


def poisson_cdf(k, lam):
    return sum(math.exp(-lam) * lam ** i / math.factorial(i) for i in range(k + 1))


def same_key_race():
    rng = random.Random(SEED)
    rows = {}
    for latency in LATENCIES_S:
        lam = latency / BLOCK_S
        gaps = [gap_sample(rng, latency) for _ in range(TRIALS)]
        row = {'lambda_blocks': round(lam, 6), 'same_block_closed_form': round(math.exp(-lam), 5)}
        for delay in DELAYS:
            counts = {}
            for g in gaps:
                o = resolve(1, 1 + g, delay, VALUE)
                counts[o] = counts.get(o, 0) + 1
            owner = counts.get('owner', 0) / TRIALS
            closed = 1.0 - poisson_cdf(delay, lam)
            sigma = math.sqrt(max(closed * (1 - closed), 1e-12) / TRIALS)
            require(abs(owner - closed) <= 5 * sigma + 1e-6, f'MC and closed form differ at L={latency} D={delay}')
            row[f'owner_delay_{delay}'] = {
                'owner_recovers': round(owner, 5),
                'closed_form': round(closed, 5),
                'same_block_auction': round(counts.get('same_block_auction', 0) / TRIALS, 5),
                'attacker_first': round(counts.get('attacker_first', 0) / TRIALS, 5),
            }
        rows[f'{latency}s'] = row
    return rows


def sponsored_race():
    # Sponsor or fresh-key funding: the protected key first appears when the owner
    # broadcasts the opening at tip hc+143+delay, so the attacker's earliest commitment
    # confirms at hc+144+delay.
    out = {}
    for delay in DELAYS:
        out[f'owner_delay_{delay}'] = resolve(1, 1 + MATURE_MIN + delay, delay, VALUE)
    require(all(v == 'owner' for v in out.values()), 'sponsor path lost a race')
    stall = 0
    while resolve(1, 1 + MATURE_MIN, stall, VALUE) == 'owner':
        stall += 1
    out['opening_stall_blocks_tolerated'] = stall - 1
    out['outcome_at_first_untolerated_stall'] = resolve(1, 1 + MATURE_MIN, stall, VALUE)
    require(stall - 1 == MATURE_MIN - 1, 'unexpected stall tolerance')
    return out


def scripts(t, pub):
    h = t.h160(pub)
    wpkh = bytes.fromhex('0014') + h
    return {'wpkh': wpkh,
            'pkh': bytes.fromhex('76a914') + h + bytes.fromhex('88ac'),
            'sh_wpkh': bytes.fromhex('a914') + t.h160(wpkh) + bytes.fromhex('87')}


def fixture(t):
    w = t.build_wallet()
    keys = w['keys']
    plan = [((c, i), 'wpkh', 0) for c in (0, 1) for i in range(20)]
    plan += [((0, 3), 'wpkh', 1), ((1, 7), 'wpkh', 1), ((0, 5), 'pkh', 1), ((0, 9), 'sh_wpkh', 1)]
    deps = []
    for height, (path, enc, n) in enumerate(plan, start=1):
        pub = keys[path]
        deps.append({'path': path, 'enc': enc, 'n': n, 'height': height, 'pub': pub,
                     'spk': scripts(t, pub)[enc],
                     'txid': hashlib.sha256(b'rt837 deposit ' + bytes([path[0], path[1], n]) + enc.encode()).digest(),
                     'amount': 100000 + 1000 * (path[0] * 20 + path[1]) + 7 * n})
    require(len({d['txid'] for d in deps}) == len(deps), 'duplicate fixture txid')
    return w, deps


def scan(t, keys, deps, encodings):
    index = {}
    for pub in keys.values():
        for enc, spk in scripts(t, pub).items():
            if enc in encodings:
                index[spk] = pub
    return [d for d in deps if index.get(d['spk']) == d['pub']]


def policy(t, w, deps, encodings, sequential):
    seen = scan(t, w['keys'], deps, encodings)
    seen_ids = {id(d) for d in seen}
    revealed, exposed = set(), []
    if sequential:
        for d in sorted(seen, key=lambda x: x['height']):
            if d['pub'] in revealed:
                exposed.append(d)  # committed only after an earlier opening disclosed this key
            revealed.add(d['pub'])
    else:
        revealed = {d['pub'] for d in seen}  # one commitment batch before the first opening
    exposed += [d for d in deps if id(d) not in seen_ids and d['pub'] in revealed]
    return seen, revealed, exposed


def attack(t, w, exposed):
    oracle = t.Oracle(w['table'])
    forged, outcomes = 0, {}
    for d in exposed:
        k = oracle(d['pub'])
        require(k is not None, 'oracle miss')
        require(scripts(t, d['pub'])[d['enc']] == d['spk'], 'script mismatch')
        z = hashlib.sha256(b'rt837 attacker transfer' + d['txid'] + bytes([d['n']])).digest()
        if t.ecdsa_verify(t.deser(d['pub']), z, t.ecdsa_sign(k, z)):
            forged += 1
        # The attacker already holds the key, so its commitment confirms with the owner's.
        g = gap_sample(random.Random(SEED), 0)
        o = resolve(1, 1 + g, 0, d['amount'])
        outcomes[o] = outcomes.get(o, 0) + 1
    return forged, outcomes, oracle.queries


def z3_cells():
    hco, hca, h, d, g = z3.Ints('hco hca h d g')

    def valid(hc, hh):
        return z3.And(hh - hc >= MATURE_MIN, hh - hc <= MATURE_MAX)

    def check(*cs):
        s = z3.Solver()
        s.add(hco >= 0, d >= 0, g >= 0, *cs)
        return str(s.check())

    cells = {
        'same_height_commitments_both_open': check(hca == hco, h == hco + MATURE_MIN, valid(hco, h), valid(hca, h)),
        'later_commitment_opens_by_owner_first_height': check(hca >= hco + 1, h <= hco + MATURE_MIN, valid(hca, h)),
        'attacker_opens_by_delayed_owner_delay_lt_gap': check(d < g, hca == hco + g, h <= hco + MATURE_MIN + d, valid(hca, h)),
        'attacker_opens_by_delayed_owner_delay_ge_gap': check(d >= g, hca == hco + g, h <= hco + MATURE_MIN + d, valid(hca, h)),
        'owner_opens_after_more_than_1872_blocks': check(d > MATURE_MAX - MATURE_MIN, valid(hco, hco + MATURE_MIN + d)),
    }
    want = {'same_height_commitments_both_open': 'sat',
            'later_commitment_opens_by_owner_first_height': 'unsat',
            'attacker_opens_by_delayed_owner_delay_lt_gap': 'unsat',
            'attacker_opens_by_delayed_owner_delay_ge_gap': 'sat',
            'owner_opens_after_more_than_1872_blocks': 'unsat'}
    require(cells == want, f'z3 cells {cells}')
    return cells


def main():
    t0 = time.time()
    require('144 <= d <= 2016' in CRF.read_text(), 'CR-F1 window text changed')
    require('second_coin_same_key' in T834.read_text(), 'Turn 834 case names changed')
    require('def opening(nonce, signed_transfer)' in T833.read_text(), 'Turn 833 opening changed')
    require(r_min(10**10) == 14335151, 'CR-F3 reserve for 100 BTC')
    t = load(T836, 't836_helpers')
    w, deps = fixture(t)
    require(len(deps) == 44 and len(w['keys']) == 40, 'fixture size')

    policies = {}
    for name, encs, seq in (('sequential_per_outpoint_wpkh_scan', ('wpkh',), True),
                            ('one_batch_wpkh_scan', ('wpkh',), False),
                            ('one_batch_all_three_encodings', ('wpkh', 'pkh', 'sh_wpkh'), False)):
        seen, revealed, exposed = policy(t, w, deps, encs, seq)
        forged, outcomes, queries = attack(t, w, exposed)
        require(forged == len(exposed), 'attacker failed to sign an exposed deposit')
        require(outcomes.get('same_block_auction', 0) == len(exposed), 'exposed deposit not auctioned')
        policies[name] = {
            'deposits_seen': len(seen), 'keys_revealed': len(revealed),
            'deposits_exposed': len(exposed), 'exposed_sat': sum(x['amount'] for x in exposed),
            'exposed': [{'path': 'm/84h/0h/0h/%d/%d' % x['path'], 'encoding': x['enc'], 'n': x['n']} for x in exposed],
            'ecdsa_forged': forged, 'race_outcomes': outcomes, 'oracle_queries': queries}
    counts = [p['deposits_exposed'] for p in policies.values()]
    require(counts == [4, 2, 0], f'unexpected exposure counts {counts}')

    late = {'path': (0, 0), 'enc': 'wpkh', 'n': 9, 'height': 100, 'pub': w['keys'][(0, 0)], 'amount': 50000000}
    late['spk'] = scripts(t, late['pub'])['wpkh']
    late['txid'] = hashlib.sha256(b'rt837 late deposit').digest()
    f_late, o_late, _ = attack(t, w, [late])
    require(f_late == 1 and o_late == {'same_block_auction': 1}, 'post-migration deposit not exposed')
    unsafe_scripts = policies['one_batch_all_three_encodings']['keys_revealed'] * 3

    same_key = same_key_race()
    sponsored = sponsored_race()
    cells = z3_cells()
    wall = round(time.time() - t0, 2)
    out = {
        'schema': 'sitoshi/redteam-dormant-commit-same-block-race/1',
        'role': 'Red-Team',
        'target': 'CR-F1 commit-reveal applied to dormant hashed-key wallets (Turns 831, 833, 834)',
        'rule_modeled': 'opaque commitment opens iff 144 <= depth <= 2016; no ordering between commitments; conflicting openings decided by fee',
        'reserve_vs_attacker_bid_100btc': {'owner_reserve_sat': r_min(VALUE), 'attacker_bid_sat': VALUE - DUST},
        'turn834_cases': {
            'protected_coin': 'commitment consumes the transfer input; no migration',
            'second_coin_same_key': 'key revealed in mempool before the commitment confirms; see same_key_funding_race',
            'second_coin_fresh_key': 'key first revealed by the opening; see sponsor_or_fresh_key_funding'},
        'same_key_funding_race': {'trials_per_latency': TRIALS, 'seed': SEED, 'block_interval_s': BLOCK_S, 'by_crqc_latency': same_key},
        'sponsor_or_fresh_key_funding': sponsored,
        'bip84_fixture': {'mnemonic': 'abandon x11 about', 'keys': 40, 'deposits': 44,
                          'extra_deposits': ['receive/3 wpkh reuse', 'change/7 wpkh reuse', 'receive/5 as P2PKH', 'receive/9 as P2SH-P2WPKH'],
                          'policies': policies},
        'post_migration_deposit': {'deposit_sat': late['amount'], 'outcome': o_late,
                                   'scripts_unsafe_after_full_migration': unsafe_scripts},
        'z3': cells,
        'lift_conditions_for_dormant_commit_reveal': [
            'DR-1: fund the commitment from an input whose spending key is not the protected key (sponsor or fresh key); never from a same-key coin.',
            'DR-2: commit every confirmed outpoint locked to the key, scanning P2PKH, P2WPKH and P2SH-P2WPKH, before any opening reveals it; one batch, all maturing at the same height.',
            'DR-3: treat any deposit to a revealed key script as unprotected under CR-F1; the same-block auction costs the owner the full value.',
            'DR-4: CR-F1 cannot order two opaque commitments maturing at the same height; protecting coins after the key is exposed needs an ordered commitment rule (open for Architect).'],
        'scope': 'Offline model. Blocks are Poisson with a 600 s mean; the attacker gets into the first block after its CRQC finishes; propagation and block capacity are ignored. The oracle answers only for honest-table keys. No funds at risk; consensus, R6.20, v0.6 and v0.7 rule text unchanged.',
        'source_sha256': sha_file(Path(__file__)),
        'input_sha256': {'turn836': sha_file(T836), 'turn834': sha_file(T834), 'turn833': sha_file(T833), 'cr_f_freeze': sha_file(CRF)},
        'verify_cmd': VERIFY,
        'wall_seconds': wall,
        'result': 'PASS',
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    s60 = same_key['60s']['owner_delay_0']['owner_recovers']
    s600 = same_key['600s']['owner_delay_0']['owner_recovers']
    print(f'PASS Red-Team dormant CR-F1 same-block race: same-key funding owner recovers {s60} at 60 s and {s600} at 600 s CRQC latency; '
          f'sponsor path owner 3/3 delays, stall <= 143 blocks; BIP84 fixture exposed {counts[0]}/{counts[1]}/{counts[2]} of 44; '
          f'post-migration deposit auctioned; {wall}s')


if __name__ == '__main__':
    main()
