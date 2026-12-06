"""Reconcile the T1838 and T1843 capacity ledgers for the same 23-claim shape."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import socket
import stat
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
PUBLIC_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
LIMIT = 4_000_000
DEBIT = 1_280_000
STEP = 40_000
T1838_WHOLE = 1_320_469
T1843_CEILING = 1_298_894
CLAIMS = 23
CLAIM_SURCHARGE = 1_425
CHAIN_SURCHARGE = 1_664
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': (
        '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
        'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': (
        '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
        '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def replay_archive():
    evidence = {}
    for name, (source_hash, output_hash) in REPLAYS.items():
        path = FORMAL / name
        require(sha(path.read_bytes()) == source_hash, f'Source differs from Turn 1842: {name}')
        run = subprocess.run([sys.executable, '-B', str(path)], cwd=ROOT, check=True,
                             stdout=subprocess.PIPE, timeout=180)
        forms = {'raw': run.stdout, 'trimmed terminal newline': run.stdout.rstrip(b'\r\n')}
        match = next((kind for kind, data in forms.items() if sha(data) == output_hash), None)
        require(match is not None, f'Archived output differs: {name}; raw SHA-256 {sha(run.stdout)}')
        evidence[name] = {'source_sha256': source_hash, 'stdout_sha256': output_hash,
                          'stdout_framing': match}
    return evidence


def measure_block_reserve():
    with tempfile.TemporaryDirectory(prefix='sitoshi-release-block-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        common = ['-regtest', f'-datadir={datadir}', f'-rpcport={port}']
        daemon = subprocess.Popen(['bitcoind', *common, '-listen=0', '-connect=0',
                                   '-discover=0', '-rpcbind=127.0.0.1', '-printtoconsole=0'])
        cli = ['bitcoin-cli', *common, '-rpcconnect=127.0.0.1', '-rpcclienttimeout=30']

        def rpc(*args):
            return subprocess.check_output([*cli, *args], text=True, timeout=45).strip()

        try:
            chain = json.loads(rpc('-rpcwait', '-rpcwaittimeout=30', 'getblockchaininfo'))
            require(chain['chain'] == 'regtest' and chain['blocks'] == 0, 'Expected a fresh regtest')
            version = json.loads(rpc('getnetworkinfo'))['version']
            descriptor = json.loads(rpc('getdescriptorinfo', 'raw(51)'))['descriptor']
            block_hash, = json.loads(rpc('generatetodescriptor', '1', descriptor))
            block = json.loads(rpc('getblock', block_hash, '2'))
            wire = bytes.fromhex(rpc('getblock', block_hash, '0'))
            coinbase, = block['tx']
            require(wire[80] == 1 and 'coinbase' in coinbase['vin'][0], 'Unexpected block framing')
            require(any(v['scriptPubKey']['hex'].startswith('6a24aa21a9ed')
                        for v in coinbase['vout']), 'Missing witness commitment')
            require(len(wire) == block['size'], 'Serialized block size differs from Core')
            weight = 3 * block['strippedsize'] + len(wire)
            require(weight == block['weight'] == 4 * 81 + coinbase['weight'], 'Weight ledgers disagree')
            return {'core_version': version, 'sample_block_hash': block_hash,
                    'header_and_count_wu': 4 * 81, 'coinbase_wu': coinbase['weight'],
                    'total_wu': weight}
        finally:
            if daemon.poll() is None:
                daemon.terminate()
                try:
                    daemon.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    daemon.kill()
                    daemon.wait()


def prove_ceiling(per_carrier_extra, reserve, name):
    ceiling = (LIMIT - reserve) // 3 - per_carrier_extra
    debit = z3.Int('debit_' + name)
    solver = z3.Solver()
    solver.add(debit >= 0, reserve + 3 * (debit + per_carrier_extra) <= LIMIT)
    for constraint, expected in [(debit == ceiling, z3.sat), (debit > ceiling, z3.unsat)]:
        solver.push()
        solver.add(constraint)
        require(solver.check() == expected, f'Unexpected Z3 ceiling result for {name}')
        solver.pop()
    return ceiling


def prove_capacity(debit, per_carrier_extra, reserve, expected):
    count = z3.Int('carrier_count')
    solver = z3.Solver()
    solver.add(count >= 0, count <= 251, reserve + count * (debit + per_carrier_extra) <= LIMIT)
    # With the coinbase included, up to 251 carriers preserve the one-byte transaction count.
    solver.push()
    solver.add(count == expected)
    require(solver.check() == z3.sat, f'Expected {expected} carriers to fit at D={debit}')
    solver.pop()
    solver.add(count > expected)
    require(solver.check() == z3.unsat, f'More than {expected} carriers fit at D={debit}')


def reconcile(block):
    surcharge = CLAIMS * CLAIM_SURCHARGE + CHAIN_SURCHARGE
    whole_extra = T1838_WHOLE - DEBIT
    reserve = block['total_wu']
    surcharge_ceiling = prove_ceiling(surcharge, 0, 'surcharge')
    whole_ceiling = prove_ceiling(whole_extra, 0, 'whole')
    measured_ceiling = prove_ceiling(whole_extra, reserve, 'core_reserve')
    require(surcharge_ceiling == T1843_CEILING, 'Could not reproduce the Turn 1843 threshold')
    require(surcharge_ceiling - whole_ceiling == whole_extra - surcharge == 6030,
            'The two published ledgers do not reconcile')
    require(DEBIT == measured_ceiling // STEP * STEP, 'Measured reserve changes the final grid step')
    prove_capacity(DEBIT, whole_extra, reserve, 3)
    prove_capacity(DEBIT + STEP, whole_extra, reserve, 2)
    return {'surcharge_per_carrier_wu': surcharge, 'whole_carrier_extra_wu': whole_extra,
            'difference_per_carrier_wu': whole_extra - surcharge,
            'surcharge_only_ceiling_wu': surcharge_ceiling, 'whole_before_reserve_ceiling_wu': whole_ceiling,
            'whole_with_sample_reserve_ceiling_wu': measured_ceiling,
            'spare_wu_at_three_current_carriers': LIMIT - reserve - 3 * T1838_WHOLE,
            'capacity_current_grid_step': 3, 'capacity_next_grid_step': 2}


def archive_section(block, ledger):
    heading = '== Block weight for three 23-claim SR-1H recoveries'
    section = f'''{heading}

Turn 1843's envelope-debit ceiling of {T1843_CEILING:,} WU can be reproduced by adding {ledger['surcharge_per_carrier_wu']:,} WU to each debit for the shared branch and 23 claim surcharges. Turn 1838 gives {T1838_WHOLE:,} WU for the complete carrier at a debit of {DEBIT:,} WU. That fixture carries {ledger['difference_per_carrier_wu']:,} WU per carrier beyond the surcharges. Using its complete weight gives a ceiling of {ledger['whole_before_reserve_ceiling_wu']:,} WU before allocating space for the block header, transaction count and coinbase.

Bitcoin Core regtest supplied a witness-committing coinbase weighing {block['coinbase_wu']:,} WU. The header and one-byte transaction count add {block['header_and_count_wu']:,} WU. Holding that coinbase size and Turn 1838's carrier shape fixed gives an exact three-carrier debit ceiling of {ledger['whole_with_sample_reserve_ceiling_wu']:,} WU. At the frozen debit, three carriers leave {ledger['spare_wu_at_three_current_carriers']:,} WU. The next 40,000 WU step fits two. Z3 checked both capacities. Core supplied the framing measurement. Carrier admission and end-to-end receiver timing remain open.
'''
    before = DRAFT.read_bytes()
    encoded = section.encode('utf-8')
    if heading.encode() in before:
        require(before.count(heading.encode()) == 1 and encoded in before,
                'Existing archival section differs; review the measured fixture before revising it')
        return 'already recorded'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        candidate = Path(f.name)
        try:
            f.write(before + b'\n\n' + encoded)
        except BaseException:
            candidate.unlink(missing_ok=True)
            raise
    try:
        with tempfile.TemporaryDirectory(prefix='sitoshi-draft-check-') as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(Path(tmp) / 'draft.pdf')], cwd=ROOT, check=True, timeout=240)
        require(DRAFT.read_bytes() == before, 'Draft changed during compilation')
        candidate.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'recorded in draft'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true', help='Append the verified note to the archival draft')
    args = parser.parse_args()
    require(sha(PUBLIC.read_bytes()) == PUBLIC_HASH, 'Public v0.9 digest mismatch')
    replays = replay_archive()
    block = measure_block_reserve()
    ledger = reconcile(block)
    archive = archive_section(block, ledger) if args.record else 'verification only'
    print(json.dumps({'status': 'PASS', 'vote': 'WORKING', 'archive': archive,
                      'public_v09_sha256': PUBLIC_HASH, 'z3_version': z3.get_version_string(),
                      'archived_replays': replays, 'regtest': block, 'capacity': ledger,
                      'scope': 'Capacity for identical T1838 carriers at fixed coinbase size. Core mined only the coinbase. No receiver or consumer-host timings were taken.'}, sort_keys=True))


if __name__ == '__main__':
    main()
