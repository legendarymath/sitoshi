"""Replay release evidence with topology-checked CPU placement. Run with --archive to update the draft."""
import argparse
import concurrent.futures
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
SYS_CPU = Path('/sys/devices/system/cpu')
F4 = 'specs/drafts/sit_bip_0002_fn_dsa_f4_verifier_schedule_envelope.py'
R69 = 'specs/drafts/sit_bip_0304_r6_9_fe1_charge_of_record_freeze.py'
PANEL = 'implementation/consensus/falcon512_portable_prefix_payment_panel.py'
RELAY = 'benchmarks/slh128s_upper_tree_relay_batch.json'
PUBLIC = 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
PUBLIC_SHA = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(relative):
    return hashlib.sha256((ROOT / relative).read_bytes()).hexdigest()


def cpu_list(value):
    cpus = set()
    for part in value.strip().split(','):
        bounds = part.split('-')
        require(1 <= len(bounds) <= 2, 'invalid Linux CPU list')
        first, last = int(bounds[0]), int(bounds[-1])
        require(0 <= first <= last, 'invalid CPU range')
        cpus.update(range(first, last + 1))
    return cpus


def physical_groups():
    allowed = set(os.sched_getaffinity(0))
    by_core = {}
    siblings = {}
    for cpu in sorted(allowed):
        base = SYS_CPU / f'cpu{cpu}' / 'topology'
        key = tuple(int((base / field).read_text()) for field in ('physical_package_id', 'core_id'))
        by_core.setdefault(key, set()).add(cpu)
        siblings[cpu] = cpu_list((base / 'thread_siblings_list').read_text()) & allowed
    groups = list(by_core.values())
    for group in groups:
        for cpu in group:
            require(siblings[cpu] == group, f'CPU {cpu}: sibling list disagrees with package/core IDs')
    return sorted(groups, key=min), siblings


def partition(groups):
    require(len(groups) >= 2, 'concurrent replay requires at least two available physical cores')
    representatives = [min(group) for group in groups]
    return representatives[::2], representatives[1::2]


def sibling_collision(left, right, siblings):
    a, b = z3.Ints('selected_left_cpu selected_right_cpu')
    solver = z3.Solver()
    solver.add(z3.Or(*[a == cpu for cpu in left]), z3.Or(*[b == cpu for cpu in right]))
    solver.add(z3.Or(*[z3.And(a == cpu, b == sibling) for cpu in left for sibling in siblings[cpu]]))
    return str(solver.check())


def check_partition_controls():
    groups = [{8, 104}, {84, 180}, {27}]
    siblings = {cpu: group for group in groups for cpu in group}
    require(sibling_collision([8, 84], [104, 180], siblings) == 'sat', 'missed a logical-only split')
    left, right = partition(groups)
    require(sibling_collision(left, right, siblings) == 'unsat', 'mixed-width control failed')
    require(cpu_list('8,27-29,104') == {8, 27, 28, 29, 104}, 'CPU-list parser failed')


def pinned_worker(mask, relative):
    cpus = cpu_list(mask)
    os.sched_setaffinity(0, cpus)
    require(set(os.sched_getaffinity(0)) == cpus, 'kernel did not apply the requested affinity')
    require(relative in (F4, R69), 'unknown replay')
    print('AFFINITY=' + mask, flush=True)
    os.execv(sys.executable, [sys.executable, '-B', str(ROOT / relative)])


def replay(relative, cpus, markers):
    mask = ','.join(map(str, sorted(cpus)))
    before = digest(relative)
    run = subprocess.run([sys.executable, '-B', __file__, '--worker', mask, relative], cwd=ROOT, capture_output=True, text=True, timeout=90)
    output = run.stdout + '\n' + run.stderr
    require(run.returncode == 0, f'{relative} exited {run.returncode}\n{output[-3000:]}')
    require(run.stdout.splitlines()[0] == 'AFFINITY=' + mask, 'missing child affinity receipt')
    for marker in markers:
        require(marker in output, f'{relative} missing {marker!r}\n{output[-3000:]}')
    require(digest(relative) == before, f'{relative} changed during replay')
    return {'source': relative, 'sha256': before, 'cpus': sorted(cpus), 'verdict': markers[0]}


def relay_receipt():
    expected = '344ae9afb725f247114223d17a367b75ea422ef1afcaea3259ace0b1e75a013d'
    raw = (ROOT / RELAY).read_bytes()
    require(hashlib.sha256(raw).hexdigest() == expected, 'Turn 2063 relay dataset missing or changed')
    json.loads(raw)
    # Columns transcribed from the RunPod stdout bound to the dataset digest above.
    rows = [(16, 125009, 125703, 694), (64, 496201, 502791, 6590), (256, 1962343, 2011143, 48800), (1024, 7598385, 8044551, 446166)]
    for count, shared_frame, fresh_frame, shared_saving in rows:
        raw_frame = 7 + 7856 * count
        require(raw_frame == fresh_frame and raw_frame - shared_frame == shared_saving, f'relay byte mismatch at {count} payments')
    return {'dataset_sha256': expected, 'frame_accounting_panels': len(rows) * 2, 'new_signatures_generated': False, 'timings_remeasured': False}


def archive(groups, left, right):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    start = '// BEGIN RELEASE PHYSICAL CORE REPLAY T2069'
    end = '// END RELEASE PHYSICAL CORE REPLAY T2069'
    section = f'''{start}
== Falcon verification under sibling load

At Turn 2069, a sibling hardware thread verifying stock Falcon payments raised the measured grinding delta to 1.61537% and 1.61879% in two runs. Each exceeded both the 1.55624% mixed-block allowance and the 1.5859% Falcon-only allowance at 1,468 WU. The earlier Turn 2059 gates shared 16 physical cores despite using disjoint logical CPU numbers. The Red-Team timing finding remains open for Falcon and FE-1. The FE-1 charge of record is 1,636 WU for tapleaf `0xc4`.

The release replay found {len(groups)} available physical cores. It assigned {len(left)} cores to the Falcon R6.5.F4 replay and {len(right)} to the FE-1 R6.9 replay, selecting one logical CPU per core. Linux sibling lists agreed with package and core IDs. Both archived formal decisions reproduced. This placement separates the two replay processes. Consumer-node performance with sibling verification active remains a separate measurement.

At Turn 2063, 1,024 stock SLH-DSA signatures occupied 8,044,551 bytes in the raw relay frame. The shared-key frame used 7,598,385 bytes, saving 446,166 bytes. The fresh-key panel selected the raw frame and saved zero bytes. The release replay checked the archived dataset digest and frame arithmetic at 16, 64, 256 and 1,024 payments. The savings apply to relay traffic. Every reconstructed signature still undergoes stock verification.
{end}
'''.encode()
    before = draft.read_bytes()
    a, b = start.encode(), end.encode()
    if a in before or b in before:
        require(before.count(a) == before.count(b) == 1, 'ambiguous archival markers')
        first = before.index(a)
        last = before.index(b, first) + len(b)
        updated = before[:first] + section.rstrip(b'\n') + before[last:]
    else:
        updated = before + b'\n\n' + section
    with tempfile.TemporaryDirectory() as artifacts:
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as handle:
            candidate = Path(handle.name)
            handle.write(updated)
        try:
            shutil.copymode(draft, candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(artifacts) / 'draft-check.pdf')], cwd=ROOT, check=True, timeout=120)
            require(draft.read_bytes() == before, 'draft changed during compilation; rerun against the new revision')
            if updated != before:
                os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
    return hashlib.sha256(updated).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    parser.add_argument('--worker', nargs=2)
    args = parser.parse_args()
    if args.worker:
        pinned_worker(*args.worker)
        return
    check_partition_controls()
    groups, siblings = physical_groups()
    left, right = partition(groups)
    require(sibling_collision(left, right, siblings) == 'unsat', 'two replay workers could share a physical core')
    require(digest(PANEL) == '15647d41e4d4324ed4829f8f7f03a4b38754980c1d7462f6efdd9122df3719a5', 'Turn 2057 Falcon benchmark source differs')
    require(digest(R69) == 'd099c3349dc05f4aab0d54cbc85554bebf719fbd1fc446517127ab8cc5bbe1e0', 'R6.9 source differs')
    require(digest(PUBLIC) == PUBLIC_SHA, 'public v1.1 PDF digest mismatch')
    lines = (ROOT / 'specs/releases/SHA256SUMS.txt').read_text().splitlines()
    require(any(PUBLIC_SHA in line.split() and Path(PUBLIC).name in line for line in lines), 'public v1.1 manifest mismatch')
    relay = relay_receipt()
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        falcon = pool.submit(replay, F4, left, ['R65F4_FALCON_SCHEDULE_ENVELOPE_1_AND_8_BLOCK_ONLY', 'Z3_8blk_grind', 'Z4_9blk_grind'])
        fe1 = pool.submit(replay, R69, right, ['1636_CHARGE_OF_RECORD', 'Z1_mixed_1636', 'Z2_fe_only_1635'])
        receipts = [falcon.result(), fe1.result()]
    result = {'status': 'PASS', 'physical_cores': len(groups), 'cross_gate_sibling_collision': 'unsat', 'logical_only_negative_control': 'sat', 'replays': receipts, 'relay': relay, 'public_v1_1_sha256': PUBLIC_SHA, 'sibling_load_timing_veto': 'OPEN'}
    if args.archive:
        result['draft_sha256'] = archive(groups, left, right)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
