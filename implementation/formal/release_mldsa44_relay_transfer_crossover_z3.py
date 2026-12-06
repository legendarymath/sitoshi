"""Verify the transfer/CPU crossover from the native Turn 2091 receipt.

Run without arguments for a read-only replay. --archive also privately compiles
and installs the checked section in the archival Typst source.
"""
import argparse
import hashlib
import json
import os
import stat
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

from z3 import And, If, Real, RealVal, Solver, Xor, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
PUBLIC_HASH = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
HANDOFF = ROOT / 'specs/drafts/sit_bip_0304_r6_10_1_fe1_1641_record_handoff.py'
HANDOFF_HASH = '6330902e056880681fc2cfec9be13fff8a9f73df400c8cf8ea4de30a3c4edb5f'
HANDOFF_TOKEN = 'R6101_FE1_1641_FALCON_1471_RECORD_CLOSED_HANDOFF_LISTED'
# Turn 2091, same 1,024-payment panel. Each pair is (frame bytes, median CPU ns).
ROWS = {'stock': (2478083, 16501172), 'trim': (2460945, 16664617),
        'select': (2442348, 16797722)}
MARK = '// release-editor: turn-2091-native-hint-transfer-crossover'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def q(value):
    value = Fraction(value)
    return RealVal(f'{value.numerator}/{value.denominator}')


def exclude(label, *constraints):
    solver = Solver()
    solver.set(timeout=10000)
    solver.add(*constraints)
    result = solver.check()
    require(result == unsat, f'{label}: expected unsat, got {result}')


def relay_bounds():
    sb, sc = ROWS['stock']
    tb, tc = ROWS['trim']
    eb, ec = ROWS['select']
    require((sb - tb, sb - eb) == (17138, 35735), 'Turn 2091 byte accounting')
    require(sb == 3 + 1024 * 2420, 'stock frame count prefix or signature length')
    # x is transmission time in ns per payload byte. CPU ns are treated as
    # service times for the two idealized models, with one batch on one core.
    x = Real('ns_per_byte')
    serial_edge = Fraction(ec - sc, sb - eb)
    overlap_first = Fraction(tc, sb)
    overlap_second = Fraction(ec, tb)
    require(0 < overlap_first < overlap_second, 'overlap interval empty')
    serial = {k: b * x + c for k, (b, c) in ROWS.items()}
    overlap = {k: If(b * x >= c, b * x, c) for k, (b, c) in ROWS.items()}
    expected_serial = {'stock': x <= q(serial_edge), 'trim': False,
                       'select': x >= q(serial_edge)}
    expected_overlap = {'stock': x <= q(overlap_first),
                        'trim': And(x >= q(overlap_first), x <= q(overlap_second)),
                        'select': x >= q(overlap_second)}
    for mode, times, expected in [('serial', serial, expected_serial),
                                  ('overlap', overlap, expected_overlap)]:
        for name, time in times.items():
            cheapest = And(*[time <= other for other in times.values()])
            exclude(f'{mode}/{name}', x > 0, Xor(cheapest, expected[name]))
    # Decimal megabits per second. Endpoints are ties and are kept exact.
    return {'serial_stock_select_Mbps': Fraction(8000) / serial_edge,
            'overlap_trim_low_Mbps': Fraction(8000) / overlap_second,
            'overlap_trim_high_Mbps': Fraction(8000) / overlap_first}


def charge_check():
    # R6.5.M2, with work in Falcon-verify units and WU as the denominator.
    work = Fraction(2306, 1024)
    allowed_per_wu = Fraction(6, 5) * 2306 / 4000000
    required = work / allowed_per_wu
    charge = -(-required.numerator // required.denominator)
    require(charge == 3256, 'ML-DSA integer charge')
    premium = Real('fractional_ml_work_increase')
    headroom = charge * allowed_per_wu / work - 1
    exclude('ML-DSA modeled work envelope', premium >= 0,
            Xor(q(work) * (1 + premium) <= charge * q(allowed_per_wu),
                premium <= q(headroom)))
    require((charge - 1) * allowed_per_wu < work, 'charge minimality')
    return charge, headroom


def handoff_replay():
    require(digest(HANDOFF) == HANDOFF_HASH, 'R6.10.1 source differs from release receipt')
    run = subprocess.run([sys.executable, '-B', str(HANDOFF)], cwd=ROOT,
                         capture_output=True, text=True, timeout=120)
    require(run.returncode == 0 and HANDOFF_TOKEN in run.stdout,
            f'R6.10.1 handoff replay failed: {run.stdout[-1500:]} {run.stderr[-500:]}')


def section(rates, charge, headroom):
    serial = float(rates['serial_stock_select_Mbps'])
    low = float(rates['overlap_trim_low_Mbps'])
    high = float(rates['overlap_trim_high_Mbps'])
    return f'''{MARK}
== Native ML-DSA relay on a bandwidth-limited link

Turn 2091 sent the same 1,024 payments in three formats. Stock used 2,478,083 bytes and 16.501172 ms of median receiver CPU. Removing hint padding used 2,460,945 bytes and 16.664617 ms. The native select decoder used 2,442,348 bytes and 16.797722 ms. The receiver reconstructed each stock signature and verified it with liboqs.

If transfer finishes before verification starts, batch time is frame bytes divided by payload rate plus receiver time. At {serial:.2f} Mb/s the stock and select formats tie. Select wins below that rate and stock wins above it. Padding trim has no winning interval on these medians. If transfer and receiver work overlap perfectly, batch time is the larger of the two service times. In that model padding trim wins between {low:.2f} and {high:.2f} Mb/s, with a tie at each endpoint. Z3 checked all positive rates in both models. Actual network goodput, pipeline overlap and end-to-end latency need measurement. The crossover estimates use differences between reported medians and carry no sampling interval.

Turn 2092 independently measured a 36,072-byte saving and a 1.02080× median paired receiver CPU ratio for native Elias–Fano on fresh fixtures. Each panel supports comparison against its own stock control. The on-chain ML-DSA-44 signature is 2,420 bytes. Under the R6.5.M2 work assumptions its minimum integer charge is {charge:,} WU, with {float(100 * headroom):.5f}% modeled work headroom. The observed relay CPU ratios include reconstruction.

Turn 2090 measured 1.62935% and 1.62857% Falcon overhead with portable native Keccak on sibling threads. The receipt reported identical classifications for all five T-005 reports at the historical and current charges. R6.10.1 records Falcon at 1,471 WU and FE-1 at 1,641 WU. The council snapshot through Turn 2093 still recorded one approval and an open Red-Team veto.
'''


def archive(note):
    before = DRAFT.read_bytes()
    encoded = note.encode('utf-8')
    if MARK.encode() in before:
        require(before.count(MARK.encode()) == 1 and encoded in before,
                'existing archive section differs from this replay')
        return 'already present'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        candidate = Path(f.name)
    try:
        candidate.write_bytes(before + b'\n\n' + encoded)
        with tempfile.TemporaryDirectory() as temp:
            pdf = Path(temp) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)],
                           cwd=ROOT, check=True, timeout=180)
            with pdf.open('rb') as stream:
                require(stream.read(5) == b'%PDF-', 'private compile produced no PDF')
        os.chmod(candidate, stat.S_IMODE(DRAFT.stat().st_mode))
        require(DRAFT.read_bytes() == before, 'draft changed during private compile; retry')
        os.replace(candidate, DRAFT)
        return 'appended after private compile'
    finally:
        candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(digest(PUBLIC) == PUBLIC_HASH, 'public v1.1 SHA-256 mismatch')
    rates = relay_bounds()
    charge, headroom = charge_check()
    handoff_replay()
    note = section(rates, charge, headroom)
    disposition = archive(note) if args.archive else 'read-only replay'
    print(json.dumps({'status': 'PASS', 'source': 'Turn 2091 supplied stdout, 1024 payments',
                      'fresh_cpu_timings': False, 'network_timings_measured': False,
                      'winner_set_equivalences_unsat': 6,
                      'rates_Mbps_exact': {k: str(v) for k, v in rates.items()},
                      'rates_Mbps_rounded': {k: round(float(v), 3) for k, v in rates.items()},
                      'mldsa_charge_wu': charge, 'modeled_headroom_pct': str(100 * headroom),
                      'formal_handoff': HANDOFF_TOKEN, 'public_v1_1_sha256': PUBLIC_HASH,
                      'archive': disposition}, sort_keys=True))


if __name__ == '__main__':
    main()
