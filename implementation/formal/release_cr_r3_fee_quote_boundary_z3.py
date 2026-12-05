"""Verify the CR-R3 wallet quote boundary and optionally archive the checked result."""

import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
PROOFS = {
    'migration_destination_binding_z3.py': 'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e',
    'first_use_input_budget_z3.py': '92b1a84dc4df9c2a4f3b75f4096142945464659f2f38c5cf0a2e7447e143019b',
}
CHILD_VB = 65
SAT_PER_BTC = 100_000_000
RPC_LIMIT = 100_000_000  # Exclusive bound for a positive explicit cap, in sat/kvB.
RESERVE_NUM = 2060 * 100  # Substitute phi = 99/100 in the Turn 275 formula.
RESERVE_DEN = 144 * 997_940
MARKER = '// release-cr-r3-positive-fee-quote-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def ceil_div(numerator, denominator):
    return (numerator + denominator - 1) // denominator


def reserve(value_sat):
    return 65 + ceil_div(RESERVE_NUM * value_sat, RESERVE_DEN)


def quote(fee_sat, vbytes):
    return ceil_div(1000 * fee_sat, vbytes)


def verify_boundary():
    max_fee = (RPC_LIMIT - 1) * CHILD_VB // 1000
    max_value = (max_fee - 65) * RESERVE_DEN // RESERVE_NUM
    modeled = reserve(100 * SAT_PER_BTC)
    require(modeled == 14_335_151, 'Turn 275 reserve mismatch')
    require(quote(modeled, CHILD_VB) == 220_540_785, 'Turn 276 child quote mismatch')
    require(quote(modeled, 123 + CHILD_VB) == 76_250_804, 'Turn 276 package quote mismatch')
    require(quote(12_600, 135 + CHILD_VB) == 63_000, 'Turn 272 package quote mismatch')

    # Relational encoding independent of the Python ceiling and inverse formulas.
    value, fee, rate = z3.Ints('coin_value_sat reserve_sat child_rate_sat_kvb')
    solver = z3.Solver()
    solver.add(value > 0, (fee - 66) * RESERVE_DEN < RESERVE_NUM * value,
               RESERVE_NUM * value <= (fee - 65) * RESERVE_DEN,
               (rate - 1) * CHILD_VB < 1000 * fee, 1000 * fee <= rate * CHILD_VB)
    for point in (max_value, max_value + 1):
        solver.push()
        solver.add(value == point)
        require(solver.check() == z3.sat, 'missing boundary witness')
        model = solver.model()
        require(model.eval(fee).as_long() == reserve(point), 'boundary fee mismatch')
        require(model.eval(rate).as_long() == quote(reserve(point), CHILD_VB), 'boundary quote mismatch')
        solver.pop()
    solver.add(z3.Xor(value <= max_value, rate < RPC_LIMIT))
    require(solver.check() == z3.unsat, 'fee quote boundary equivalence failed')
    return {
        'max_coin_sat': max_value, 'max_child_fee_at_positive_cap_sat': max_fee,
        'boundary_child_quote_sat_kvb': quote(reserve(max_value), CHILD_VB),
        'next_coin_sat_child_quote_sat_kvb': quote(reserve(max_value + 1), CHILD_VB),
        'universal_boundary_counterexample': 'unsat', 'modeled_100_btc_fee_sat': modeled,
    }


def replay():
    receipts = {}
    for name, expected in PROOFS.items():
        path = Path(__file__).with_name(name)
        require(sha(path.read_bytes()) == expected, f'formal source identity changed: {name}')
        result = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, timeout=180)
        require(result.returncode == 0, f'{name} failed: {(result.stdout + result.stderr)[-1500:]!r}')
        receipts[name] = {'source_sha256': expected, 'exit_code': result.returncode}
    return receipts


def section(bounds):
    return f'''{MARKER}
== Migration wallet fee quotes on Bitcoin Core 28

CR-R3 uses a committed reserve of 14,335,151 sat for a 100 BTC coin at a modeled congestion fraction of 0.99 (Turn 275). In Turn 276 the signed child occupied 65 vB and the parent occupied 123 vB. The fee divided across both transactions gave a wallet quote of 76,250,804 sat/kvB. Core rejected the package with that cap. Quoting the child separately gave 220,540,785 sat/kvB, which Core rejected at RPC argument validation. Its upper limit for a positive explicit fee-rate cap was 100,000,000 sat/kvB, exclusive.

For a 65 vB child, the wallet rounds 1,000 times its fee in satoshis divided by 65 up to the next integer sat/kvB, retaining exact integers. The largest child fee this rule can quote below the RPC limit is {bounds['max_child_fee_at_positive_cap_sat']:,} sat. At a congestion fraction of 0.99, the largest coin value whose CR-R3 reserve fits that bound is {bounds['max_coin_sat']:,} sat. Adding one satoshi to the coin changes the child quote from {bounds['boundary_child_quote_sat_kvb']:,} to {bounds['next_coin_sat_child_quote_sat_kvb']:,} sat/kvB. Z3 checked the equivalence for every positive integer coin value. This bound describes the wallet's positive explicit cap. Mempool admission and mining require separate evidence.

Turn 272 mined a 12,600 sat fee in a 200 vB classical package. Turn 277 mined the full 100,000 sat reserve in its Core 28 relay fixture. Broadcast and confirmation of the 14,335,151 sat example remain open in the receipts through Turn 278.
'''


def archive(bounds, install):
    directory_fd = os.open(DRAFT.parent, os.O_RDONLY)
    try:
        fcntl.flock(directory_fd, fcntl.LOCK_EX)
        original = DRAFT.read_bytes()
        block = section(bounds).encode('utf-8')
        if MARKER.encode() in original:
            require(original.count(MARKER.encode()) == 1 and block in original, 'existing archival note differs')
            candidate = original
        else:
            candidate = original.rstrip(b'\r\n') + b'\n\n' + block
        with tempfile.TemporaryDirectory(dir=DRAFT.parent) as scratch:
            pdf = Path(scratch) / 'private.pdf'
            # Keep the source beside the draft so all relative imports retain their meaning.
            with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
                source = Path(handle.name)
            try:
                source.write_bytes(candidate)
                source.chmod(DRAFT.stat().st_mode & 0o777)
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)],
                               cwd=ROOT, check=True, timeout=180,
                               env={**os.environ, 'SOURCE_DATE_EPOCH': '946684800'})
                rendered = pdf.read_bytes()
                require(rendered.startswith(b'%PDF-'), 'private render missing PDF header')
                require(sha(PUBLIC.read_bytes()) == PUBLIC_SHA, 'public v0.1 digest mismatch')
                require(DRAFT.read_bytes() == original, 'draft changed during build, rerun against latest source')
                if install and candidate != original:
                    os.replace(source, DRAFT)
                return {'draft_sha256': sha(candidate), 'private_pdf_sha256': sha(rendered),
                        'private_pdf_bytes': len(rendered), 'public_v01_sha256': PUBLIC_SHA,
                        'draft_matches_candidate': DRAFT.read_bytes() == candidate}
            finally:
                source.unlink(missing_ok=True)
    finally:
        os.close(directory_fd)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--install-archive', action='store_true')
    args = parser.parse_args()
    bounds = verify_boundary()
    proofs = replay()
    receipt = archive(bounds, args.install_archive)
    require(not args.install_archive or receipt['draft_matches_candidate'], 'draft installation failed')
    print(json.dumps({'wallet_quote': bounds, 'z3': z3.get_version_string(),
                      'formal_replays': proofs, 'archive': receipt}, sort_keys=True))


if __name__ == '__main__':
    main()
