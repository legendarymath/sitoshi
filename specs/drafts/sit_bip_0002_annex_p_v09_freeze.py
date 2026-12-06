#!/usr/bin/env python3
'''SIT-BIP-0002 Annex P freeze for v0.9: consolidated relay rule table, R-P2e, and an unchanged rerun of every
Annex P Red-Team audit (0 consensus bytes, 0 wire bytes).

Annex P has grown through six drafts (P, P.1 .. P.5). Directive 9 caps a sub-rule loop at six turns, so this file
freezes it. It does three things.

1. Rule table. It parses the rule blocks of all six drafts, applies the supersession chain stated in their own
   'replaces' clauses, and publishes the in-force table with a SHA-256 that Release Editor can cite.
2. AP-A2, found while consolidating. Two in-force rules define the same per-connection key cache differently:
   R-P2b (P.2) says a 262,144-byte LRU; R-P2d (P.5) says a FIFO of N_tx = 512 entries that never reorders on a
   hit. Mixed, the sender mirror and the receiver drift apart. LRU on both sides is also unsafe: when a message
   carrying an elided reference is lost, the sender reorders and the receiver does not. R-P2e replaces both
   capacity clauses:

 R-P2e  Single relayed-key cache (replaces the capacity and eviction clauses of R-P2b and R-P2d). Each connection
        has one cache per direction. It is filled only from keys carried in full in tx messages, at the R-P2c
        insertion point, and read by both the block path (R-P1 restore) and the tx path (R-P11). Capacity is
        counted in key bytes: PQ_CACHE_B = 262,144 (199 ML-DSA-44, 292 FN-DSA-512 or 8,192 SLH-DSA-128s keys).
        A full key is removed if present and appended at the tail, then the head is evicted while total key
        bytes exceed PQ_CACHE_B. Hits, elided references and pqkey replies never insert, remove or reorder an
        entry. The sender mirror stores (commitment, key length) and applies the same rule.

   Why misses stay on lost inserts: let c's last full send at time t be received. Each key after c in the
   receiver was last received after t, so it was last sent after t and sits after c in the sender. The receiver's
   bytes from c to the tail are therefore at most the sender's, which are at most PQ_CACHE_B while the sender
   holds c. So the receiver never evicts c first. Checked exhaustively below, with an LRU control that must fail.
3. Audit rerun. Every Annex P Red-Team audit (AP-F1 .. AP-F18) and the Turn 1630 T-018 gate run unchanged, in
   parallel. The freeze holds only if each exits 0 and the Turn 1625 audit lists no AP-F13/F16/F17 blocker.

Modeled in Python, not run in bitcoind. Receiver memory figures count cached key bytes only.
'''
import ast, hashlib, importlib.util, itertools, json, random, re, subprocess, sys, time
from collections import OrderedDict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RT_DIR = ROOT / 'implementation' / 'redteam'
RT_F16 = RT_DIR / 'sit_bip_0002_annex_p_f16_f18_getpqkey_oracle_inflight_audit.py'
AUDITS = [
    ('AP-F1/F2', 'sit_bip_0002_annex_p_f1_f2_key_cache_probe_audit.py'),
    ('AP-F5/F6', 'sit_bip_0002_annex_p_f5_f6_slot_ref_witness_mutation_audit.py'),
    ('AP-F7/F8', 'sit_bip_0002_annex_p_f7_f8_refetch_attribution_audit.py'),
    ('AP-F9/F10', 'sit_bip_0002_annex_p1_f9_f10_forced_refetch_oracle_audit.py'),
    ('AP-F11', 'sit_bip_0002_annex_p1_f11_rp2b_hook_order_dedup_oracle_audit.py'),
    ('AP-F12', 'sit_bip_0002_annex_p11_closure_gate_f12_sole_peer_refetch_audit.py'),
    ('AP-F13/F14', 'sit_bip_0002_annex_p2_f13_f14_tx_cache_desync_refetch_timeout_audit.py'),
    ('AP-F14/F15', 'sit_bip_0002_annex_p4_f14_closure_f15_announcer_first_latency_audit.py'),
    ('AP-F16/F18', 'sit_bip_0002_annex_p_f16_f18_getpqkey_oracle_inflight_audit.py'),
    ('T-018', 'community_t018_static_ast_audit_and_r65_ratio_ceiling.py'),
]
DRAFTS = [
    'sit_bip_0002_annex_p_relay_key_elision.py',
    'sit_bip_0002_annex_p1_commitment_addressed_elision.py',
    'sit_bip_0002_annex_p2_refetch_attribution_closure.py',
    'sit_bip_0002_annex_p3_deserialize_point_key_insert.py',
    'sit_bip_0002_annex_p4_rp9a_refetch_fallback.py',
    'sit_bip_0002_annex_p5_tx_path_getpqkey_rules.py',
]
PK_B = {'ML-DSA-44': 1312, 'FN-DSA-512': 897, 'SLH-DSA-128s': 32, 'MAYO-2 (if admitted)': 4912}
PQ_CACHE_B = 262144
CONNS = 125
C_B, HDR_B = 32, 24
STATUS = {
    'R-P1': 'in force', 'R-P2': 'replaced by R-P2b (P.2)',
    'R-P2b': 'in force except its 262,144-byte LRU clause (replaced by R-P2e); insertion point now R-P2c',
    'R-P2c': 'in force', 'R-P2d': 'in force except its N_tx = 512 entry capacity (replaced by R-P2e)',
    'R-P2e': 'in force (this file)', 'R-P3': 'in force', 'R-P4': 'in force', 'R-P5': 'in force',
    'R-P6': 'in force', 'R-P7': 'in force', 'R-P8': 'replaced by R-P8b (P.2)',
    'R-P8b': 'in force, with clause (iv) from P.5', 'R-P9': 'replaced by R-P9a (P.4)',
    'R-P9a': 'replaced by R-P9c (P.5)', 'R-P9c': 'in force', 'R-P10': 'replaced by R-P10a (P.4)',
    'R-P10a': 'in force', 'R-P11': 'in force', 'R-P11a': 'in force', 'R-P11b': 'in force',
}
RULE_RE = re.compile(r'^ ?(R-P\d+[a-z]?)\s+(\S.*)$')


def log(m):
    print('[annex-p-freeze %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class Cache:
    def __init__(self, cap, unit, hit_reorder=False):
        self.cap, self.unit, self.hit_reorder = cap, unit, hit_reorder
        self.d, self.b = OrderedDict(), 0

    def full(self, c, sz):
        if c in self.d:
            self.b -= self.d.pop(c)
        s = 1 if self.unit == 'entries' else sz
        self.d[c] = s
        self.b += s
        while self.b > self.cap:
            _, v = self.d.popitem(last=False)
            self.b -= v

    def has(self, c):
        return c in self.d

    def hit(self, c):
        if self.hit_reorder and c in self.d:
            self.d.move_to_end(c)


def exhaustive(hit_reorder, sizes=(897, 1312, 897), cap=2300, length=7):
    cases = viol = 0
    witness = None
    for seq in itertools.product(range(len(sizes)), repeat=length):
        for mask in range(1 << length):
            cases += 1
            s, r, lost = Cache(cap, 'bytes', hit_reorder), Cache(cap, 'bytes', hit_reorder), set()
            for i, c in enumerate(seq):
                dr = (mask >> i) & 1
                if s.has(c):
                    s.hit(c)
                    if not dr:
                        if r.has(c):
                            r.hit(c)
                        elif c not in lost:
                            viol += 1
                            if witness is None:
                                witness = {'seq': list(seq), 'lost_mask': mask}
                            break
                else:
                    s.full(c, sizes[c])
                    if dr:
                        lost.add(c)
                    else:
                        lost.discard(c)
                        r.full(c, sizes[c])
    return {'cases': cases, 'violations': viol, 'first_witness': witness}


def mixed_size(c):
    k = c % 10
    return 1312 if k < 6 else (897 if k < 9 else 32)


def stream_run(RT, snd, rcv, size_of, seed=1617):
    rk, rd = random.Random(seed), random.Random(seed + 1)
    keys = rk.choices(range(RT.UNIVERSE), cum_weights=RT.ZIPF_CUM, k=RT.N_MSGS)
    drops = [rd.random() < RT.P_DROP for _ in range(RT.N_MSGS)]
    st = {'full': 0, 'elided': 0, 'lost_inserts': 0, 'misses': 0, 'misses_outside_lost_inserts': 0,
          'getpqkey_roundtrip_B': 0}
    lost = set()
    for c, dr in zip(keys, drops):
        sz = size_of(c)
        if snd.has(c):
            st['elided'] += 1
            snd.hit(c)
            if not dr:
                if rcv.has(c):
                    rcv.hit(c)
                else:
                    st['misses'] += 1
                    st['getpqkey_roundtrip_B'] += 2 * HDR_B + C_B + (3 if sz > 252 else 1) + sz
                    if c not in lost:
                        st['misses_outside_lost_inserts'] += 1
        else:
            st['full'] += 1
            snd.full(c, sz)
            if dr:
                st['lost_inserts'] += 1
                lost.add(c)
            else:
                lost.discard(c)
                rcv.full(c, sz)
    return st


def parse_rules():
    table, where = {}, {}
    for name in DRAFTS:
        p = HERE / name
        if not p.exists():
            continue
        doc = ast.get_docstring(ast.parse(p.read_text(errors='replace'))) or ''
        cur = None
        for line in doc.splitlines():
            m = RULE_RE.match(line)
            if m:
                cur = m.group(1)
                table[cur] = m.group(2).strip()
                where[cur] = name
            elif cur and line.startswith('    ') and line.strip():
                table[cur] += ' ' + line.strip()
            else:
                cur = None
    me = ast.get_docstring(ast.parse(Path(__file__).read_text())) or ''
    blk = re.search(r'^ R-P2e\s+(.*?)(?=\n\n)', me, re.S | re.M)
    table['R-P2e'] = ' '.join(blk.group(1).split()) if blk else ''
    where['R-P2e'] = Path(__file__).name
    return table, where


def run_audit(item):
    label, name = item
    p = RT_DIR / name
    res = {'label': label, 'file': name}
    if not p.exists():
        res.update(ran=False, rc='missing')
        return res
    t = time.time()
    try:
        cp = subprocess.run([sys.executable, str(p)], cwd=str(ROOT), capture_output=True, text=True, timeout=170)
    except subprocess.TimeoutExpired:
        res.update(ran=False, rc='timeout', s=round(time.time() - t, 1))
        return res
    out = cp.stdout
    lines = [x for x in out.strip().splitlines() if x.strip()]
    res.update(ran=True, rc=cp.returncode, s=round(time.time() - t, 1), last_line=(lines[-1][:260] if lines else ''))
    if cp.returncode != 0:
        res['stderr_tail'] = cp.stderr[-400:]
    start = out.find('{')
    if start >= 0:
        try:
            rep, _ = json.JSONDecoder().raw_decode(out[start:])
            for k in ('remaining_blockers', 'blocking_left', 'blockers'):
                if k in rep:
                    res[k] = rep[k]
        except Exception:
            pass
    return res


def main():
    RT = load(RT_F16, 'rt_f16_model_freeze')
    if RT.CAP != 512:
        print('FAIL: Red-Team model capacity changed: %r' % RT.CAP)
        return 1
    with ThreadPoolExecutor(max_workers=len(AUDITS)) as ex:
        fut = ex.map(run_audit, AUDITS)
        ex_fifo = exhaustive(False)
        ex_lru = exhaustive(True)
        log('exhaustive fifo-move %s | lru control %s' % (ex_fifo, ex_lru))
        all1312 = lambda c: 1312
        d_ent = stream_run(RT, Cache(512, 'entries'), Cache(512, 'entries'), all1312)
        d_byt = stream_run(RT, Cache(512 * 1312, 'bytes'), Cache(512 * 1312, 'bytes'), all1312)
        u262 = stream_run(RT, Cache(PQ_CACHE_B, 'bytes'), Cache(PQ_CACHE_B, 'bytes'), mixed_size)
        u672 = stream_run(RT, Cache(512 * 1312, 'bytes'), Cache(512 * 1312, 'bytes'), mixed_size)
        desync = stream_run(RT, Cache(512, 'entries'), Cache(PQ_CACHE_B, 'bytes', True), mixed_size)
        lru2 = stream_run(RT, Cache(PQ_CACHE_B, 'bytes', True), Cache(PQ_CACHE_B, 'bytes', True), mixed_size)
        log('diff entries %s bytes %s' % (d_ent, d_byt))
        log('R-P2e 262144 %s | 671744 %s | R-P2d-vs-R-P2b %s | LRU both %s' % (u262, u672, desync, lru2))
        audits = list(fut)
    for a in audits:
        log('audit %-10s rc %s %ss' % (a['label'], a.get('rc'), a.get('s')))
    table, where = parse_rules()
    missing = sorted(k for k in STATUS if not table.get(k))
    unlisted = sorted(k for k in table if k not in STATUS)
    frozen_table = {k: {'status': STATUS.get(k, 'UNCLASSIFIED'), 'defined_in': where.get(k), 'text': table.get(k, '')}
                    for k in sorted(set(STATUS) | set(table), key=lambda s: (int(re.findall(r'\d+', s)[0]), s))}
    table_sha = hashlib.sha256(json.dumps(frozen_table, sort_keys=True).encode()).hexdigest()
    mem = {'R-P2e_all_algorithms_B': CONNS * PQ_CACHE_B}
    for alg, b in PK_B.items():
        mem['R-P2d_512_entries_%s_B' % alg] = CONNS * 512 * b
    a1625 = next(a for a in audits if a['label'] == 'AP-F16/F18')
    at018 = next(a for a in audits if a['label'] == 'T-018')
    blk1625 = [b for b in (a1625.get('remaining_blockers') or []) if isinstance(b, str)
               and b.startswith(('AP-F13', 'AP-F16', 'AP-F17'))]
    checks = {
        'exhaustive_fifo_move_no_violation': ex_fifo['violations'] == 0,
        'exhaustive_lru_control_has_teeth': ex_lru['violations'] > 0,
        'byte_cap_reproduces_entry_cap': d_ent == d_byt,
        'rp2e_262144_misses_only_on_lost_inserts': u262['misses_outside_lost_inserts'] == 0,
        'rp2e_671744_misses_only_on_lost_inserts': u672['misses_outside_lost_inserts'] == 0,
        'rp2b_rp2d_mix_desyncs': desync['misses_outside_lost_inserts'] > 0,
        'all_rule_ids_parsed': not missing,
        'turn1625_audit_pass_no_blocker': a1625.get('rc') == 0 and blk1625 == [],
        't018_gate_rc0': at018.get('rc') == 0,
    }
    all_audits_rc0 = all(a.get('rc') == 0 for a in audits)
    ok = all(checks.values())
    report = {
        'annex': 'SIT-BIP-0002 Annex P v0.9 freeze', 'consensus_bytes': 0, 'wire_bytes': 0,
        'defect': 'AP-A2: R-P2b (262,144 B LRU) and R-P2d (512-entry FIFO) define one cache two ways',
        'exhaustive': {'fifo_move': ex_fifo, 'lru_control': ex_lru},
        'redteam_stream': {'differential_entries': d_ent, 'differential_bytes': d_byt,
                           'rp2e_262144_mixed': u262, 'rp2e_671744_mixed': u672,
                           'rp2d_sender_rp2b_receiver_mixed': desync, 'lru_both_mixed': lru2,
                           'mix': '60% ML-DSA-44 1312 B / 30% FN-DSA-512 897 B / 10% SLH-DSA-128s 32 B (modeled)'},
        'receiver_cache_memory_at_125_conns': mem,
        'rule_table_sha256': table_sha, 'rule_table': frozen_table,
        'unparsed_ids': missing, 'unclassified_ids': unlisted,
        'audits': audits, 'turn1625_blocking': blk1625,
        'frozen': ok and all_audits_rc0,
        'checks': checks,
        'scope': 'Python relay model in message units on Red-Team Turn 1625 stream (1% loss). Pins (R-P11b) are '
                 'unchanged and modeled in P.5; this file counts cache misses, not notfound. Not run in bitcoind.',
        'status': 'PASS' if ok else 'FAIL', 'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1, default=str))
    if not ok:
        print('FAIL: %s' % [k for k, v in checks.items() if not v])
        return 1
    print('PASS: Annex P freeze %s; exhaustive %d cases FIFO-move 0 viol, LRU %d viol; byte cap == entry cap '
          '(misses %d); R-P2e 262144 misses %d (all lost inserts) vs 671744 %d; R-P2b/R-P2d mix %d desync misses; '
          'mem 125 conns %.1f MB vs MAYO-2 512-entry %.1f MB; audits rc0 %d/%d; table %s; %.1f s' % (
              'FROZEN' if report['frozen'] else 'NOT FROZEN (audit rc)', ex_fifo['cases'], ex_lru['violations'],
              d_ent['misses'], u262['misses'], u672['misses'], desync['misses_outside_lost_inserts'],
              mem['R-P2e_all_algorithms_B'] / 1e6, mem['R-P2d_512_entries_MAYO-2 (if admitted)_B'] / 1e6,
              sum(a.get('rc') == 0 for a in audits), len(audits), table_sha[:12], time.time() - T0))
    return 0


if __name__ == '__main__':
    sys.exit(main())
