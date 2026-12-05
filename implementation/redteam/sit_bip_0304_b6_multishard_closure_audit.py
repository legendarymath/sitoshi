#!/usr/bin/env python3
'''Red-Team closure audit for SIT-BIP-0304 blocker B6 plus a floor-charge envelope check.

Part A (B6 multi-shard): Turn 1133's differential audit
  implementation/redteam/sit_bip_0304_fe12_native_opening_diff_audit.py
ran only shard 0 (seed 1129, 12 keys, 6 zero-slot fixtures). Here the same file runs
unchanged for shards 1..16 (seed = 1129 + 7919*shard, so a different set of Falcon keys
per shard). B6 closes only if every shard exits 0 with status PASS, 0 verdict divergences,
0 opened-E divergences, 0 malleable contexts, 0 stock-equivalence failures, 0 accepted
signature mutations and >= 6 zero-slot fixtures.

The audit prints one indent=1 JSON report followed by a PASS line. Libraries it imports can
write to stdout before that report, so the report is found by its opening brace instead of
being assumed to start at offset 0. Any such preamble is kept in the shard record.

The audit enforces its own 220 s TIME_LIMIT, so shards run with bounded parallelism
(half the usable CPUs, single-threaded BLAS). This keeps CPU contention from turning into
a spurious failure.

Part B (block envelope): SIT-BIP-0303 picked C = 1,446 WU for Falcon from
floor(4,000,000 / C) <= 1.2 * H, where H = 2,306 honest checks per block (1.2H = 2,767.2).
That bound sets block overhead to zero. A block that contains witness spends must also carry
the 80-byte header, a transaction-count varint and a coinbase with the BIP-141 witness
commitment. The smallest such coinbase is built byte by byte below, and Z3 finds the largest
number of floor-charged checks that fits for C in {1444, 1445, 1446}, with and without the
overhead.
'''
import hashlib
import json
import math
import os
import re
import struct
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
AUDIT = ROOT / 'implementation' / 'redteam' / 'sit_bip_0304_fe12_native_opening_diff_audit.py'
SHARDS = list(range(1, 17))
PER_SHARD_TIMEOUT = 900
T0 = time.time()


def log(msg):
    print('[b6-close] %s at %.1fs' % (msg, time.time() - T0), file=sys.stderr, flush=True)


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def usable_cpus():
    try:
        return len(os.sched_getaffinity(0))
    except (AttributeError, OSError):
        return os.cpu_count() or 1


# ---------------- Part A: B6 multi-shard differential ----------------
PASS_RE = re.compile(r'PASS: B6 native FE-1\.2 opening matches normative fe1_verify on (\d+) cases, (\d+) opened-E checks, 0 divergences')
MAX_WORKERS = max(1, min(len(SHARDS), usable_cpus() // 2))


def parse_audit_stdout(out):
    '''Return (report, preamble). report is None if no complete top-level JSON object ends
    exactly at the final PASS line. With indent=1 the only line consisting of a lone brace is
    the start of the top-level object.'''
    idx = out.rfind('\nPASS:')
    if idx < 0:
        return None, out
    body = out[:idx]
    if body.startswith('{\n'):
        start = 0
    else:
        pos = body.rfind('\n{\n')
        if pos < 0:
            return None, body
        start = pos + 1
    try:
        obj = json.loads(body[start:])
    except json.JSONDecodeError:
        return None, body
    if not isinstance(obj, dict):
        return None, body
    return obj, body[:start]


def run_shard(shard):
    env = dict(os.environ)
    env['FE12_SHARD'] = str(shard)
    for var in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
        env[var] = '1'
    t = time.time()
    try:
        p = subprocess.run([sys.executable, str(AUDIT)], cwd=str(ROOT), env=env,
                           capture_output=True, text=True, timeout=PER_SHARD_TIMEOUT)
    except subprocess.TimeoutExpired:
        return {'shard': shard, 'ok': False, 'kind': 'harness_or_time_limit',
                'error': 'timeout after %ds' % PER_SHARD_TIMEOUT}
    rec = {'shard': shard, 'rc': p.returncode, 'wall_s': round(time.time() - t, 2)}
    out = p.stdout
    m = PASS_RE.search(out)
    if p.returncode != 0 or not m:
        tail = (out[-1500:] + '\n' + p.stderr[-1500:]).strip()
        kind = 'harness_or_time_limit' if 'time limit' in tail else 'possible_b6_finding'
        rec.update(ok=False, kind=kind, error=tail)
        return rec
    obj, preamble = parse_audit_stdout(out)
    if obj is None:
        rec.update(ok=False, kind='harness_or_time_limit',
                   error='no complete JSON report before the PASS line; stdout head: ' + out[:1500])
        return rec
    rec['stdout_preamble'] = preamble.strip()[:400]
    cases, e_checks = int(m.group(1)), int(m.group(2))
    if obj.get('cases') != cases or obj.get('opened_E_checks') != e_checks:
        rec.update(ok=False, kind='possible_b6_finding',
                   error='PASS line counts (%d, %d) disagree with JSON report (%s, %s)'
                   % (cases, e_checks, obj.get('cases'), obj.get('opened_E_checks')))
        return rec
    rec.update(ok=True, cases=cases, e_checks=e_checks,
               report_shard=obj.get('shard'), seed=obj.get('seed'), status=obj.get('status'),
               verdict_divergences=obj.get('verdict_divergences'),
               opened_E_divergences=obj.get('opened_E_divergences'),
               malleable_contexts=obj.get('malleable_contexts'),
               stock_equivalence_checks=obj.get('stock_equivalence_checks'),
               stock_equivalence_failures=obj.get('stock_equivalence_failures'),
               sig_mutations_stock_accepted=obj.get('sig_mutations_stock_accepted'),
               zero_slot_fixtures=obj.get('zero_slot_fixtures'),
               zero_slots_total=obj.get('zero_slots_total'),
               signatures_scanned=obj.get('signatures_scanned'),
               native_c_sha256=obj.get('native_c_sha256'),
               t1069_sha256=obj.get('t1069_sha256'), t1075_sha256=obj.get('t1075_sha256'))
    return rec


require(AUDIT.exists(), 'Turn 1133 audit file present')
audit_sha = hashlib.sha256(AUDIT.read_bytes()).hexdigest()
log('running %d shards of the unchanged T1133 audit (sha %s), %d in parallel'
    % (len(SHARDS), audit_sha[:12], MAX_WORKERS))
with ThreadPoolExecutor(max_workers=MAX_WORKERS) as ex:
    shard_recs = list(ex.map(run_shard, SHARDS))
for r in shard_recs:
    log('shard %d ok=%s cases=%s wall=%ss' % (r['shard'], r.get('ok'), r.get('cases'), r.get('wall_s')))
require(hashlib.sha256(AUDIT.read_bytes()).hexdigest() == audit_sha, 'audit file unchanged during the run')

failed = [r for r in shard_recs if not r.get('ok')]
if failed:
    print(json.dumps({'status': 'FAIL', 'failed_shards': failed}, indent=1))
    findings = sum(1 for r in failed if r.get('kind') == 'possible_b6_finding')
    raise SystemExit('FAIL: %d shard(s) did not pass (%d possible B6 finding(s), %d harness/time-limit); see failed_shards'
                     % (len(failed), findings, len(failed) - findings))

for r in shard_recs:
    s = r['shard']
    require(r['report_shard'] == s, 'shard %d report names shard %s' % (s, r['report_shard']))
    require(r['seed'] == 1129 + 7919 * s, 'shard %d seed is 1129 + 7919*shard' % s)
    require(r['status'] == 'PASS', 'shard %d status PASS' % s)
    require(r['verdict_divergences'] == 0, 'shard %d zero verdict divergences' % s)
    require(r['opened_E_divergences'] == 0, 'shard %d zero opened-E divergences' % s)
    require(r['malleable_contexts'] == 0, 'shard %d zero malleable contexts' % s)
    require(r['stock_equivalence_failures'] == 0, 'shard %d zero stock failures' % s)
    require(r['sig_mutations_stock_accepted'] == 0, 'shard %d zero accepted sig mutations' % s)
    require((r['zero_slot_fixtures'] or 0) >= 6, 'shard %d has >= 6 zero-slot fixtures' % s)
seeds = [r['seed'] for r in shard_recs]
require(len(set(seeds)) == len(seeds) and 1129 not in seeds, 'distinct seeds, disjoint from shard 0')
require(len({r['t1069_sha256'] for r in shard_recs}) == 1, 'same T1069 source in every shard')
require(len({r['t1075_sha256'] for r in shard_recs}) == 1, 'same T1075 spec in every shard')
require(len({r['native_c_sha256'] for r in shard_recs}) == 1, 'same native C source in every shard')

agg = {
    'shards': len(shard_recs),
    'cases': sum(r['cases'] for r in shard_recs),
    'opened_e_checks': sum(r['e_checks'] for r in shard_recs),
    'stock_equivalence_checks': sum(r['stock_equivalence_checks'] for r in shard_recs),
    'zero_slot_fixtures': sum(r['zero_slot_fixtures'] for r in shard_recs),
    'zero_slots_total': sum(r['zero_slots_total'] for r in shard_recs),
    'signatures_scanned': sum(r['signatures_scanned'] for r in shard_recs),
    'verdict_divergences': 0,
    'opened_e_divergences': 0,
    'shards_with_stdout_preamble': sum(1 for r in shard_recs if r.get('stdout_preamble')),
    'with_turn_1133_shard0': {'cases': None, 'note': 'add 10,504 cases / 7,053 opened-E checks from Turn 1133'},
}
agg['with_turn_1133_shard0']['cases'] = agg['cases'] + 10504
log('B6 aggregate: %d cases, %d opened-E checks, 0 divergences' % (agg['cases'], agg['opened_e_checks']))


# ---------------- Part B: floor-charge envelope with mandatory block overhead ----------------
def min_witness_coinbase(script_sig_len):
    '''Smallest coinbase that can carry the BIP-141 witness commitment.'''
    require(2 <= script_sig_len <= 100, 'coinbase scriptSig length is 2..100 by consensus')
    commit_spk = b'\x6a\x24' + bytes.fromhex('aa21a9ed') + b'\x00' * 32
    require(len(commit_spk) == 38, 'commitment script is 38 bytes')
    ver = struct.pack('<i', 2)
    body = (b'\x01' + b'\x00' * 32 + b'\xff' * 4 + bytes([script_sig_len]) + b'\x51' * script_sig_len +
            b'\xff' * 4 + b'\x01' + struct.pack('<q', 0) + bytes([len(commit_spk)]) + commit_spk)
    lock = struct.pack('<I', 0)
    wit = b'\x01\x20' + b'\x00' * 32  # one 32-byte witness reserved value
    base = ver + body + lock
    full = ver + b'\x00\x01' + body + wit + lock
    return {'base_bytes': len(base), 'total_bytes': len(full), 'weight_wu': 3 * len(base) + len(full)}


HEADER_WU = 80 * 4
VARINT1_WU = 1 * 4
VARINT3_WU = 3 * 4
cb_min = min_witness_coinbase(2)       # consensus minimum scriptSig
cb_main = min_witness_coinbase(4)      # BIP34 3-byte height push at mainnet heights < 2^23
require(cb_min['weight_wu'] == 436, 'minimum witness coinbase = 436 WU, got %d' % cb_min['weight_wu'])
require(cb_main['weight_wu'] == 444, 'mainnet-height witness coinbase = 444 WU')
OVERHEAD_LB = HEADER_WU + VARINT1_WU + cb_min['weight_wu']
OVERHEAD_MAIN = HEADER_WU + VARINT3_WU + cb_main['weight_wu']
require(OVERHEAD_LB == 760 and OVERHEAD_MAIN == 776, 'overheads 760 / 776 WU')

MAX_WU = 4_000_000
H = 2306
LIMIT_X5 = 6 * H            # 5 * 1.2H = 13,836, so the limit is 2,767.2
require(math.ceil(5 * MAX_WU / (6 * H)) == 1446, 'SIT-BIP-0303 ceiling formula gives 1,446 for H=2,306')


def z3_max_checks(C, overhead):
    n = z3.Int('n')
    opt = z3.Optimize()
    opt.add(n >= 0, n * C + overhead <= MAX_WU)
    opt.maximize(n)
    require(opt.check() == z3.sat, 'optimize sat')
    nmax = opt.model()[n].as_long()
    s = z3.Solver()
    s.add(n >= 0, n * C + overhead <= MAX_WU, 5 * n > LIMIT_X5)
    exceed = s.check()
    return nmax, str(exceed)


envelope = []
for overhead_name, ov in (('paper_zero_overhead', 0), ('min_overhead_760', OVERHEAD_LB), ('mainnet_overhead_776', OVERHEAD_MAIN)):
    for C in (1444, 1445, 1446):
        nmax, exceed = z3_max_checks(C, ov)
        require(nmax == (MAX_WU - ov) // C, 'z3 max agrees with integer division')
        envelope.append({'overhead': overhead_name, 'overhead_wu': ov, 'floor_wu': C,
                         'max_checks': nmax, 'limit': 2767.2,
                         'exceeds_1_2x_query': exceed, 'safe': exceed == 'unsat'})


def row(name, C):
    return next(e for e in envelope if e['overhead'] == name and e['floor_wu'] == C)


require(row('paper_zero_overhead', 1446)['max_checks'] == 2766 and row('paper_zero_overhead', 1446)['safe'], 'paper: 1,446 safe at 2,766')
require(not row('paper_zero_overhead', 1445)['safe'], 'paper: 1,445 unsafe (2,768)')
require(row('min_overhead_760', 1446)['max_checks'] == 2765, 'with overhead: 1,446 gives 2,765')
require(row('min_overhead_760', 1445)['safe'] and row('min_overhead_760', 1445)['max_checks'] == 2767, 'with overhead: 1,445 safe at 2,767')
require(not row('min_overhead_760', 1444)['safe'], 'with overhead: 1,444 unsafe (2,769)')
require(row('mainnet_overhead_776', 1445)['safe'], 'mainnet overhead: 1,445 safe')

result = {
    'spec': 'SIT-BIP-0304 B6 multi-shard closure + SIT-BIP-0303 Falcon floor envelope',
    'status': 'PASS',
    'audit_file': str(AUDIT.relative_to(ROOT)),
    'audit_sha256': audit_sha,
    'max_parallel_shards': MAX_WORKERS,
    'b6_shards': shard_recs,
    'b6_aggregate': agg,
    'coinbase_min': cb_min,
    'coinbase_mainnet_height': cb_main,
    'overhead_lower_bound_wu': OVERHEAD_LB,
    'overhead_mainnet_wu': OVERHEAD_MAIN,
    'envelope': envelope,
    'red_team_reading': ('1,446 WU stays safe with 2.2 checks to spare once mandatory overhead is counted. '
                         '1,445 WU is safe only because the block overhead has a floor; Red-Team '
                         'recommends keeping 1,446 so the bound does not depend on coinbase size.'),
    'z3_version': z3.get_version_string(),
    'scope': ('Verdict equivalence of one native FE-1.2 implementation on x86-64 across 16 extra seeds; '
              'block-weight arithmetic only for the envelope (no timing, relay or regtest claim).'),
}
print(json.dumps(result, sort_keys=True, indent=1))
print('PASS: B6 holds on %d extra shards (%d cases, %d opened-E checks, 0 divergences); '
      '1,446 WU caps a block at %d checks <= 2,767.2 with %d WU mandatory overhead'
      % (agg['shards'], agg['cases'], agg['opened_e_checks'], row('min_overhead_760', 1446)['max_checks'], OVERHEAD_LB))
