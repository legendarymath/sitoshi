"""Replay the mined QRUOV boundary and certify payment scheduling under RT-Q3D.10."""
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
LIMIT, N, FRAME = 4_000_000, 256, 115_888
AES, MAYO = 23_802, 3_171
F6, F8, RT = 28_139, 28_379, 40_861
MINED = 123
MARKER = '// release-q31-funded-payment-deferral-rtq3d10-v1'


def require(ok, label):
    if not ok:
        raise RuntimeError(label)


def weight(aes, shake, shake_charge):
    return FRAME + AES * aes + shake_charge * shake + MAYO * (N - aes - shake)


def ceil_positive(numerator, denominator):
    return max(0, (numerator + denominator - 1) // denominator)


def prove(label, expected, *conditions):
    solver = z3.Solver()
    solver.set(timeout=10_000)
    solver.add(*conditions)
    result = solver.check()
    if result != expected:
        detail = solver.model() if result == z3.sat else solver.reason_unknown()
        raise RuntimeError(f'{label}: {result}, expected {expected}: {detail}')
    return str(result)


def replay():
    # A SHAKE first disclosure has the same serialized field length as AES.
    require(weight(0, MINED, AES) == 3_465_277, 'T2354 wire weight')
    require(weight(0, MINED, F6) == 3_998_728, 'T2354 F6 charged weight')
    histogram = [0] * 8
    feasible = []
    for shake in range(N + 1):
        for aes in range(N + 1 - shake):
            if weight(aes, shake, F6) > LIMIT:
                continue
            choices = ceil_positive(weight(aes, shake, F8) - LIMIT, F8 - AES)
            require(choices <= min(shake, 7), 'F8 pre-funding control')
            histogram[choices] += 1
            feasible.append((aes, shake))
    require(histogram == [9211, 25, 20, 16, 12, 8, 5, 1], 'T2366 composition histogram')
    require([weight(i, MINED - i, F8) for i in (0, 6, 7)] == [4_028_248, 4_000_786, 3_996_209], 'T2366 six/seven boundary')
    return feasible, histogram


def schedule(feasible):
    # Each deferred SHAKE is replaced in this block by a separately funded MAYO-2
    # payment. The original SHAKE UTXO remains available for a later block.
    min2 = lambda left, right: z3.If(left <= right, left, right)
    a, s, p, d = z3.Ints('aes shake prefunding_allowance deferral_allowance')
    valid = [a >= 0, s >= 0, a + s <= N, weight(a, s, F6) <= LIMIT]
    budgets = [p >= 0, p <= N, d >= 0, d <= N]

    def scheduled(aes, shake):
        switched = min2(p, shake)
        deferred = min2(d, shake - switched)
        return weight(aes + switched, shake - switched - deferred, RT)

    # If using every available pre-funding choice exhausts the SHAKE supply,
    # the resulting weight is already <= the original F6 weight. Otherwise a
    # feasible schedule uses both allowances until it fits or exhausts SHAKE.
    x, y = z3.Ints('actual_prefunding actual_deferrals')
    options = [x >= 0, x <= p, y >= 0, y <= d, x + y <= s]
    proofs = {
        'feasible_schedule_missed_by_constructive_rule': prove('constructive rule', z3.unsat, *valid, *budgets, *options, weight(a + x, s - x - y, RT) <= LIMIT, scheduled(a, s) > LIMIT),
        'mined_endpoint_fits_but_some_old_mix_fails': prove('uniform frontier', z3.unsat, *valid, *budgets, scheduled(0, MINED) <= LIMIT, scheduled(a, s) > LIMIT),
        'mined_endpoint_is_an_old_feasible_mix': prove('nonvacuity', z3.sat, *valid, a == 0, s == MINED),
    }
    need = weight(0, MINED, RT) - LIMIT
    pre_only = ceil_positive(need, RT - AES)
    frontier = []
    for allowance in range(pre_only + 1):
        worst = 0
        for aes, shake in feasible:
            switched = min(allowance, shake)
            pending = shake - switched
            excess = weight(aes + switched, pending, RT) - LIMIT
            delayed = ceil_positive(excess, RT - MAYO)
            require(delayed <= pending, 'schedule spends an unavailable SHAKE payment')
            worst = max(worst, delayed)
        endpoint = ceil_positive(need - allowance * (RT - AES), RT - MAYO)
        require(worst == endpoint, 'enumeration disagrees with mined endpoint')
        frontier.append([allowance, worst])
    require(frontier[-1][1] == 0 and frontier[-2][1] > 0, 'pre-funding threshold')
    # A separate necessary bound applies to already-funded SHAKE payments
    # under any framing. No availability of MAYO backfill is assumed here.
    count = z3.Int('independent_shake_first_spends')
    ceiling = LIMIT // RT
    proofs['above_framing_free_SHAKE_ceiling'] = prove('raw first-spend ceiling', z3.unsat, count > ceiling, count * RT <= LIMIT)
    proofs['ceiling_fits_in_charge_only_relaxation'] = prove('raw ceiling control', z3.sat, count == ceiling, count * RT <= LIMIT)
    return proofs, frontier, ceiling


def falcon_h2():
    # H2 prices the cheaper of two rounded calibrations. A strictly positive
    # saving requires a charge of at most 25 WU. Check the rounding boundary
    # for either calibration using exact integer arithmetic.
    saving = 897 - (870 + 1)
    measured_charge = 99
    require(saving - measured_charge == -73, 'T2369 measured H2 net')
    cost, verify = z3.Ints('decode_ticks verify_ticks')
    checks = {}
    for price in (1471, 3907):
        charge = (price * cost + verify - 1) / verify
        checks[str(price)] = prove(f'H2 rounding at {price}', z3.unsat, cost >= 0, verify > 0, z3.Xor(charge < saving, price * cost <= (saving - 1) * verify))
    return checks


def archive(frontier, ceiling):
    first = frontier[0][1]
    last = frontier[-1][0]
    block = f'''{MARKER}
= Funded QRUOV payments under the RT-Q3D.10 candidate

Turn 2354 mined 123 independently keyed QRUOV-SHAKE payments alongside 133 MAYO-2 payments. The replay recovers 3,465,277 serialized WU and 3,998,728 F6 charged WU. Turn 2367 closed both timing runs for the ten earlier rows. Its separate q31 measurements requested higher charges. The proposed first spends cost 23,802 WU for AES and 40,861 WU for SHAKE. These are candidate prices from one host. The Red-Team veto remains open.

At the proposed SHAKE price, at most {ceiling} independent SHAKE first spends fit under 4,000,000 WU even before transaction framing and other payments. At least {MINED - ceiling} of the mined SHAKE payments would therefore have to move to another block if all keys were already funded. The charge-only ceiling gives a necessary bound. A block attaining that ceiling has not been demonstrated here.

Keeping Turn 2354's framing and all 256 payment slots gives a second, exact result. With every original key already funded, at least {first} SHAKE payments must move if each vacated slot takes a separately funded MAYO-2 payment and all 133 original MAYO-2 payments stay. With advance choice of profile, {last} SHAKE-to-AES choices suffice to retain all original payments in that block. The calculation assumes that replacement payments are available. Deferral leaves the original coin spendable. AES selection must precede funding. Z3 and an independent enumeration agree that the mined endpoint sets the required allowances for every composition admitted by F6 in this fixture.

Turn 2369 separately measured a 99 WU Falcon key decode charge against a 26-byte saving, giving a net loss of 73 WU under H2's comparison. H2 assigns the 870-byte body and one-byte tag to optional negotiated relay. The canonical 897-byte key remains the basis for witness serialization and commitments. The receipt checks the integer rounding threshold for both H2 calibrations. Its timing evidence comes from Turn 2369.
'''
    addition = block.encode('utf-8')
    original = DRAFT.read_bytes()
    if MARKER.encode() in original:
        require(original.count(MARKER.encode()) == 1 and addition in original, 'existing draft section differs')
        return 'already present'
    path = None
    try:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', prefix='q31_funded_', delete=False) as handle:
            path = Path(handle.name)
            handle.write(original + b'\n\n' + addition)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(Path(tmp) / 'check.pdf')], cwd=ROOT, check=True)
        shutil.copymode(DRAFT, path)
        require(DRAFT.read_bytes() == original, 'draft changed during compile')
        os.replace(path, DRAFT)
        return 'updated'
    finally:
        if path is not None:
            path.unlink(missing_ok=True)


def main():
    require(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_SHA, 'public v1.3 SHA-256 mismatch')
    feasible, histogram = replay()
    proofs, frontier, ceiling = schedule(feasible)
    h2 = falcon_h2()
    draft = archive(frontier, ceiling)
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'F6_feasible_compositions': len(feasible), 'T2366_histogram': histogram, 'candidate_mined_mix_WU': weight(0, MINED, RT), 'SHAKE_charge_only_ceiling': ceiling, 'funded_SHAKE_minimum_delayed_any_framing': MINED - ceiling, 'fixed_256_slots_prefunding_allowance_and_minimum_deferrals': frontier, 'proofs': proofs, 'H2_rounded_calibration_counterexamples': h2, 'public_v13_sha256': PUBLIC_SHA, 'draft': draft}, sort_keys=True))


if __name__ == '__main__':
    main()
