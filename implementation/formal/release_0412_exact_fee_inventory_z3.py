"""Minimum pre-funded P2TR inventory for one R5 challenge at a choice of fee rates."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PRIOR = 'implementation/formal/release_0412_priority_depth_certificate_z3.py'
R5 = 'specs/drafts/sit_bip_0412_r5_escrow_single_output.py'
RATES = tuple(range(2, 11))
MIN_COIN = 330
HEADING = '== Confirmed fee coins for a one-output reserve challenge'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def replay(root, path, expected_key):
    run = subprocess.run([sys.executable, str(root / path)], cwd=root, capture_output=True, text=True, timeout=180)
    require(run.returncode == 0, path + '\n' + (run.stdout + run.stderr)[-3000:])
    decoder = json.JSONDecoder()
    for offset, char in enumerate(run.stdout):
        if char != '{':
            continue
        try:
            obj, _ = decoder.raw_decode(run.stdout, offset)
        except ValueError:
            continue
        if isinstance(obj, dict) and expected_key in obj and obj.get('status') == 'PASS':
            return obj
    raise ValueError('Missing complete PASS receipt for ' + path)


def replay_inputs():
    # Earlier release checks can typeset or annotate their draft. Give them a private copy.
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        for name in ('specs', 'implementation', 'benchmarks'):
            shutil.copytree(ROOT / name, work / name, ignore=shutil.ignore_patterns('__pycache__', 'target', '.venv'))
        prior = replay(work, PRIOR, 'height_checks')
        checks = prior['height_checks']
        require(checks['next_block_age_equals_current_confirmations'] == 'unsat', 'CR-R4 next-block age')
        for edge in (144, 2016):
            require(checks['next_reveal_edge_' + str(edge)] == 'sat', 'CR-R4 boundary')
        require(checks['tied_requires_boundary'] == 'unsat', 'R4 reserve priority boundary')
        result = replay(work, R5, 'r5_honest')['r5_honest']
        require(result['weight_wu'] == 1169 and result['vsize'] == 293, 'R5 model baseline changed')
    return result['weight_wu']


def stock_weight(sponsors, outputs):
    # Core 28 fixture shape. Each input has an empty scriptSig and a 64-byte key-path witness.
    # Byte strings below measure serialization only. They carry no wallet keys or signatures.
    inputs = sponsors + 1
    require(1 <= inputs < 253 and 1 <= outputs < 253, 'CompactSize range')
    version = (3).to_bytes(4, 'little')
    txin = bytes(36) + b'\x00' + (1).to_bytes(4, 'little')
    txout = bytes(8) + b'\x22\x51\x20' + bytes(32)
    body = bytes([inputs]) + inputs * txin + bytes([outputs]) + outputs * txout
    locktime = bytes(4)
    stripped = version + body + locktime
    witness = b'\x01\x40' + bytes(64)
    full = version + b'\x00\x01' + body + inputs * witness + locktime
    return 3 * len(stripped) + len(full)


def sizes(baseline):
    stock = stock_weight(1, 1)
    require((stock, stock_weight(1, 2)) == (674, 846), 'Turn 994 serialization')
    weights = {k: baseline + stock_weight(k, 1) - stock for k in range(1, 15)}
    require(all(weights[k] - weights[k-1] == 230 for k in range(2, 15)), 'sponsor-input increment')
    require(weights[13] <= 4000 < weights[14], 'R5 weight boundary')
    return {k: (weight + 3) // 4 for k, weight in weights.items()}


def rate_one(base, vsizes):
    # Full escrow principal returns in the single output. Every sponsor satoshi goes to fees.
    # Model floor is a wallet inventory assumption. R5 allows a maximum of 4,000 WU here.
    k, fee = z3.Ints('number_of_sponsors paid_fee')
    solver = z3.Solver()
    solver.add(k >= 1, base + 230 * (k-1) <= 4000, fee >= MIN_COIN * k)
    excess = fee - (base + 230 * (k-1) + 3) / 4
    candidate = MIN_COIN - vsizes[1]
    solver.push()
    solver.add(excess < candidate)
    require(solver.check() == z3.unsat, 'a smaller rate-one excess exists')
    solver.pop()
    solver.add(k == 1, fee == MIN_COIN, excess == candidate)
    require(solver.check() == z3.sat and candidate > 0, 'missing attainable rate-one bound')
    return candidate


def selections(count):
    return [(i,) for i in range(count)] + [(i, j) for i in range(count) for j in range(i+1, count)]


def minimum_inventory(vsizes):
    # Any used coin is bounded above by the largest permissible total fee.
    ceiling = max(RATES) * max(vsizes[1], vsizes[2])
    certificates = {}
    for count in range(1, len(RATES)+1):
        coins = [z3.Int(f'coin_{i}') for i in range(count)]
        subsets = selections(count)
        solver = z3.SolverFor('QF_LIA')
        solver.set(timeout=180000)
        solver.add(coins[0] >= MIN_COIN, coins[-1] <= ceiling)
        solver.add(*(a <= b for a, b in zip(coins, coins[1:])))
        for rate in RATES:
            solver.add(z3.Or(*[sum(coins[i] for i in subset) == rate * vsizes[len(subset)] for subset in subsets]))
        verdict = solver.check()
        certificates[str(count)] = str(verdict)
        if verdict == z3.unsat:
            continue
        require(verdict == z3.sat, f'inventory size {count}: {solver.reason_unknown()}')
        model = solver.model()
        amounts = [model.eval(coin).as_long() for coin in coins]
        require(all(MIN_COIN <= value <= ceiling for value in amounts), 'inventory bounds')
        quotes = {}
        for rate in RATES:
            # Enumerate with ordinary integers, then check the realized fee against the wire weight.
            options = [s for s in subsets if sum(amounts[i] for i in s) == rate * vsizes[len(s)]]
            require(bool(options), f'missing independent quote at {rate} sat/vB')
            selected = options[0]
            paid = sum(amounts[i] for i in selected)
            quotes[str(rate)] = {'coin_slots': list(selected), 'vbytes': vsizes[len(selected)], 'fee_sat': paid}
        return amounts, quotes, certificates
    raise ValueError('Failed the one-separate-coin-per-rate upper bound')


def archive(paragraphs):
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    start = text.find(HEADING)
    if start != -1:
        # Solver witnesses may vary. The archival passage contains only invariant results.
        require(paragraphs in text, 'existing inventory passage differs from this result')
        updated = original
    else:
        updated = original + ('\n\n' + paragraphs + '\n').encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        path = Path(handle.name)
    try:
        path.write_bytes(updated)
        with tempfile.TemporaryDirectory() as folder:
            pdf = Path(folder) / 'archival-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)], cwd=ROOT, check=True, timeout=180)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'archival PDF missing')
        require(DRAFT.read_bytes() == original, 'archival draft changed during verification')
        if updated != original:
            shutil.copymode(DRAFT, path)
            os.replace(path, DRAFT)
    finally:
        path.unlink(missing_ok=True)


def main():
    base = replay_inputs()
    vsizes = sizes(base)
    excess = rate_one(base, vsizes)
    coins, quotes, certificates = minimum_inventory(vsizes)
    paragraphs = '\n\n'.join([HEADING,
        'Turn 994 measured 674 WU for a stock Bitcoin Core 28 transaction with two Taproot key-path inputs and one output. Returning sponsor change in a second output increased its weight to 846 WU. With one output returning the full escrow principal, the entire sponsor coin pays the fee. The mined one-output cases paid 2,000 sat and 10,000 sat.',
        f'The Turn 992 R5 challenge model uses {base:,} WU with one sponsor. A second confirmed Taproot sponsor with a 64-byte default signature adds 230 WU. The resulting challenge sizes are {vsizes[1]} and {vsizes[2]} vB. These sizes include the proposed escrow witness. The stock Core experiment measured the sequence lock and fee funding with ordinary Taproot spends.',
        f'For a wallet holding only confirmed fee coins worth at least {MIN_COIN} sat each, the minimum inventory is {len(coins)} coins to quote every whole fee rate from 2 through 10 sat/vB exactly. Each quote uses one or two distinct coins from that inventory to fund a single challenge. Quotes are alternatives for the same payment. The solver excluded every smaller inventory, and independent integer enumeration checked each quote. At 1 sat/vB, even allowing all sponsor inputs that fit under the R5 weight cap, the smallest excess is {excess} sat. A single {MIN_COIN}-sat coin attains it.',
        'The calculation assumes a fixed owner witness, confirmed fee coins, no sponsor change, and no other source of fee funding. It establishes inventory coverage for an initial payment. Replacement fees, mining priority and Red-Team clearance remain separate questions.' ])
    archive(paragraphs)
    hashes = {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in (PRIOR, R5)}
    print(json.dumps({'status':'PASS', 'archive':'typeset', 'sources_sha256':hashes, 'r5_sponsor_vbytes':[vsizes[1], vsizes[2]], 'rate_one_minimum_excess_sat':excess, 'minimum_coins':len(coins), 'example_inventory_sat':coins, 'quotes':quotes, 'inventory_size_checks':certificates}, sort_keys=True))


if __name__ == '__main__':
    main()
