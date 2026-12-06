#!/usr/bin/env python3
'''Red-Team AP-F19 + T-018 pinning trace: attack Annex P.5's global pin cap and adjudicate the last v0.9 blocker.

Part A (AP-F19). Annex P.5 R-P11b pins every elided key for T_pin = 120 s under ONE node-wide cap
PIN_MAX = 4 MiB (3,196 ML-DSA-44 keys). Because the cap is shared by all connections, a peer that makes the
node elide many distinct keys can fill it, after which every other connection falls back to full keys.
Part A measures this with the Architect's own Sender class (imported unchanged), sharing one pin table across
8 honest connections plus one attacker connection, and runs a single-connection cap sweep with the Architect's
honest_run (1% loss, getpqkey traffic counted). Pass criteria: honest notfound = 0 and penalties = 0 at every
cap, and an exhausted cap degrades exactly to the no-elision wire baseline (never below stock Core).

Part B (T-018 pinning). The v0.9 release text references T-018/pinning; shard 1065 reports pinning_escapes=4.
The source is fetched as TEXT and never executed. ast locates every assignment or dict entry producing a
pinning value and the innermost functions computing it, then checks that scope for SIT-BIP RULE anchors
(R6.5 charges, R-P rule ids, getpqkey/pqkey, key elision, R6.8, Annex P). Label-only mentions (SIT-BIP ids,
tapleaf) are reported but do not bind. No rule anchor -> generic relay-pinning model, non-binding for v0.9.
Fetch failure or a rule anchor -> the blocker stays.

Part C. Reruns Annex P.5 (Architect, Turn 1636) and the Turn 1639 gate unchanged.
'''
import ast, hashlib, importlib.util, json, math, random, re, subprocess, sys, time, urllib.request
from collections import deque
from pathlib import Path
import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
DRAFTS = ROOT / 'specs' / 'drafts'
P5_PATH = DRAFTS / 'sit_bip_0002_annex_p5_tx_path_getpqkey_rules.py'
G1639 = ROOT / 'implementation' / 'redteam' / 'community_t005_s421_s378_oracle_and_release_scope_gate.py'
TYP = DRAFTS / 'SIT-BIP-0001.typ'
T018_1065 = ('1cd1c51b-459b-4c3a-8cdf-31c784c42a17', '650b86b0ff26')
RAW = 'https://raw.githubusercontent.com/legendarymath/sitoshi/community-verified/community/verified/T-018/'
RULE_ANCHORS = ('R-P', 'getpqkey', 'pqkey', 'Annex P', 'annex_p', 'elision', 'elide', 'R6.5', 'R6.8',
                '3256', '1446', '6721')
LABEL_ANCHORS = ('SIT-BIP', 'sit_bip', 'tapleaf')
RULE_IDS = ('R-P2d', 'R-P11', 'R-P11a', 'R-P11b', 'R-P9c')


def log(m):
    print('[rt-ap-f19 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def require(c, m):
    if not c:
        print('FAIL: ' + m)
        sys.exit(1)


def load_p5():
    spec = importlib.util.spec_from_file_location('annex_p5_rules', str(P5_PATH))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def wire_bytes(P5, st):
    req = st['served'] + st['honest_notfound']
    return (st['elided'] * P5.C_B + st['full'] * P5.KEY_B
            + req * (P5.C_B + P5.HDR_B)
            + st['served'] * (P5.KEY_B + 3 + P5.HDR_B)
            + st['honest_notfound'] * (P5.C_B + P5.HDR_B))


def cap_sweep(P5):
    base = P5.RT.N_MSGS * P5.KEY_B
    rows = []
    for cap in (0, 4, 64, 512, P5.PIN_MAX_KEYS):
        st = P5.honest_run(True, pin_max=cap)
        b = wire_bytes(P5, st)
        rows.append({'pin_cap_keys': cap, 'elided': st['elided'], 'full': st['full'],
                     'fallback_full': st['fallback_full'], 'misses': st['misses'],
                     'honest_notfound': st['honest_notfound'], 'penalties': st['penalties'],
                     'wire_B': b, 'ratio_vs_no_elision': round(b / base, 6)})
    return base, rows


def saturation(P5, A, steps=2000, n_honest=8, seed=1919):
    RT = P5.RT
    rng = random.Random(seed)
    keys = rng.choices(range(RT.UNIVERSE), cum_weights=RT.ZIPF_CUM, k=steps)
    pins, pin_q = {}, deque()
    conns = [P5.Sender(RT.CAP, True, P5.PIN_MAX_KEYS) for _ in range(n_honest + 1)]
    for s in conns:
        s.pins, s.pin_q = pins, pin_q          # R-P11b: one node-wide pin table, dedup by commitment
    att = conns[-1]
    nxt = 10 ** 9
    h_ref = h_full = a_ref = peak = 0
    for i in range(steps):
        for _ in range(A):                     # attacker: each fresh key sent full, then re-sent -> elided+pinned
            att.send(nxt, i)
            a_ref += att.send(nxt, i) == 'ref'
            nxt += 1
        for s in conns[:-1]:
            if s.send(keys[i], i) == 'ref':
                h_ref += 1
            else:
                h_full += 1
        peak = max(peak, len(pins))
    msgs = h_ref + h_full
    return {'attacker_elisions_per_unit': A, 'honest_msgs': msgs, 'honest_elided': h_ref,
            'honest_elided_fraction': round(h_ref / msgs, 4),
            'honest_cap_fallbacks': sum(s.fallback_full for s in conns[:-1]),
            'attacker_elided': a_ref, 'peak_pins': peak,
            'honest_wire_ratio_vs_no_elision': round((h_ref * P5.C_B + h_full * P5.KEY_B) / (msgs * P5.KEY_B), 6)}


def part_a(P5):
    base, rows = cap_sweep(P5)
    for r in rows:
        require(r['honest_notfound'] == 0 and r['penalties'] == 0,
                'cap %d: honest notfound/penalties must be 0' % r['pin_cap_keys'])
    r0 = rows[0]
    require(r0['elided'] == 0 and r0['wire_B'] == base, 'exhausted cap degrades exactly to the no-elision baseline')
    require(rows[-1]['fallback_full'] == 0, 'honest traffic alone never reaches the 4 MiB cap')
    a_sat = math.ceil(P5.PIN_MAX_KEYS / (P5.PIN_W + 1))
    sat = [saturation(P5, a) for a in (0, a_sat // 2, 2 * a_sat)]
    require(sat[0]['honest_cap_fallbacks'] == 0, 'no attacker -> no honest fallback')
    require(all(x['peak_pins'] <= P5.PIN_MAX_KEYS for x in sat), 'global cap respected under flood')
    require(all(x['honest_wire_ratio_vs_no_elision'] <= 1.0 for x in sat), 'never worse than no-elision baseline')
    degraded = sat[-1]['honest_elided_fraction'] < sat[0]['honest_elided_fraction']
    r, f = z3.Ints('ref full')
    s = z3.Solver()
    s.add(r >= 0, f >= 0, r + f >= 1, r * P5.C_B + f * P5.KEY_B > (r + f) * P5.KEY_B)
    z_loss_free = str(s.check())
    require(z_loss_free == 'unsat', 'loss-free elided stream never exceeds baseline bytes')
    miss_B = P5.C_B + (P5.C_B + P5.HDR_B) + (P5.KEY_B + 3 + P5.HDR_B)
    rate = P5.PIN_MAX_KEYS / P5.T_PIN_S
    log('cap sweep %s; saturation fractions %s; a_sat %d/unit = %.1f elisions/s' % (
        [(x['pin_cap_keys'], x['ratio_vs_no_elision']) for x in rows],
        [x['honest_elided_fraction'] for x in sat], a_sat, rate))
    return {'no_elision_baseline_B': base, 'cap_sweep': rows, 'saturation': sat,
            'attacker_units_to_saturate': a_sat, 'attacker_elisions_per_s_to_saturate': round(rate, 2),
            'honest_elision_degraded_under_flood': degraded,
            'z3_loss_free_exceeds_baseline': z_loss_free,
            'per_missed_reference_B': miss_B, 'per_full_key_B': P5.KEY_B,
            'verdict': ('AP-F19 NON-BLOCKING: a peer driving ~%.1f distinct elisions/s fills the shared 4 MiB pin cap '
                        'and honest connections fall back to full keys (elided fraction %.4f -> %.4f). Honest '
                        'notfound and penalties stay 0 at every cap; the floor is the stock no-elision wire cost, '
                        'plus 4 MiB RAM.' % (rate, sat[0]['honest_elided_fraction'], sat[-1]['honest_elided_fraction']))}


def fetch_1065():
    uid, pref = T018_1065
    try:
        req = urllib.request.Request(RAW + uid + '.py', headers={'User-Agent': 'sitoshi-redteam-static-audit'})
        with urllib.request.urlopen(req, timeout=10) as r:
            body = r.read(400000)
    except Exception as e:
        return None, {'fetched': False, 'error': type(e).__name__, 'executed': False}
    sha = hashlib.sha256(body).hexdigest()
    return body.decode('utf-8', 'replace'), {'fetched': True, 'bytes': len(body), 'sha256': sha,
                                             'sha_prefix_matches_digest': sha.startswith(pref), 'executed': False}


def pinning_trace(text):
    tree = ast.parse(text)
    producers, funcs = [], []
    for n in ast.walk(tree):
        if isinstance(n, (ast.Assign, ast.AugAssign, ast.AnnAssign)):
            tg = n.targets if isinstance(n, ast.Assign) else [n.target]
            if n.value is not None and any('pinning' in ast.unparse(t).lower() for t in tg):
                producers.append(ast.unparse(n)[:200])
        elif isinstance(n, ast.Dict):
            for k, v in zip(n.keys, n.values):
                if isinstance(k, ast.Constant) and isinstance(k.value, str) and 'pinning' in k.value.lower():
                    producers.append(repr(k.value) + ': ' + ast.unparse(v)[:160])
        elif isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)):
            if 'pinning' in ast.unparse(n).lower():
                funcs.append(n)
    inner = [f for f in funcs if not any(g is not f and any(x is g for x in ast.walk(f)) for g in funcs)]
    scope = '\n'.join(ast.unparse(f) for f in inner) if inner else text
    low = scope.lower()
    return {'producers': producers[:12], 'functions': [f.name for f in inner][:12],
            'scope': 'innermost_functions' if inner else 'whole_source',
            'rule_anchors_in_pinning_scope': sorted({a for a in RULE_ANCHORS if a.lower() in low}),
            'label_anchors_in_pinning_scope': sorted({a for a in LABEL_ANCHORS if a.lower() in low}),
            'rule_anchors_anywhere': sorted({a for a in RULE_ANCHORS if a.lower() in text.lower()}),
            'uses_random_in_scope': 'random' in low,
            'bip125_tokens_in_scope': sorted({t for t in ('replace', 'rbf', 'ancestor', 'descendant', 'package',
                                                          'cpfp', 'fee') if t in low})}


def release_contexts():
    if not TYP.exists():
        return {'present': False}
    t = TYP.read_text(encoding='utf-8', errors='replace')
    out = []
    for m in re.finditer(r'(?i)T-018|\bpinning\b', t):
        a, b = max(0, m.start() - 140), min(len(t), m.end() + 140)
        out.append(' '.join(t[a:b].split()))
    return {'present': True, 'hits': len(out), 'contexts': out[:8]}


def part_b():
    text, info = fetch_1065()
    res = {'source': info, 'release_text': release_contexts()}
    if text is None:
        res['verdict'] = 'BLOCKER STAYS: shard 1065 source unavailable, pinning predicate cannot be traced'
        res['binding'] = True
        return res
    try:
        tr = pinning_trace(text)
    except SyntaxError:
        res['verdict'] = 'BLOCKER STAYS: shard 1065 source does not parse'
        res['binding'] = True
        return res
    res['trace'] = tr
    if tr['rule_anchors_in_pinning_scope']:
        res['binding'] = True
        res['verdict'] = ('BLOCKER STAYS: pinning_escapes is computed next to SIT-BIP rule anchors %s; '
                          'a concrete predicate is required' % tr['rule_anchors_in_pinning_scope'])
    else:
        res['binding'] = False
        res['verdict'] = ('NOT A SIT-BIP RESULT: pinning_escapes=4 is computed in %s with no SIT-BIP rule anchor '
                          '(labels only: %s); it models generic relay pinning and binds no v0.9 rule' % (
                              tr['functions'] or 'module scope', tr['label_anchors_in_pinning_scope']))
    log('T-018 1065: %s' % res['verdict'][:120])
    return res


def rerun(path, timeout=300):
    cp = subprocess.run([sys.executable, str(path)], cwd=str(ROOT), capture_output=True, text=True, timeout=timeout)
    lines = cp.stdout.strip().splitlines()
    return {'rc': cp.returncode, 'tail': (lines[-1] if lines else '')[:400], 'stderr_tail': cp.stderr[-300:] if cp.returncode else ''}


def main():
    p5_text = P5_PATH.read_text(errors='replace')
    rule_text = {k: bool(re.search(re.escape(k) + r'(?![A-Za-z0-9_])', p5_text)) for k in RULE_IDS}
    require(all(rule_text.values()), 'Annex P.5 states every rule id: %s' % rule_text)
    P5 = load_p5()
    a = part_a(P5)
    b = part_b()
    c5 = rerun(P5_PATH)
    require(c5['rc'] == 0, 'Annex P.5 rerun failed: %s %s' % (c5['tail'], c5['stderr_tail']))
    c39 = rerun(G1639)
    require(c39['rc'] == 0, 'Turn 1639 gate rerun failed: %s %s' % (c39['tail'], c39['stderr_tail']))
    blockers = []
    if b['binding']:
        blockers.append('T-018 shard 1065: ' + b['verdict'])
    closed = ['AP-F13/F16/F17: R-P2d, R-P11, R-P11a, R-P11b stated in Annex P.5; its Turn 1625 rerun reports no '
              'blocking item (Annex P stays excluded from v0.9 text and frozen under directive 9)']
    nonblocking = [a['verdict'], 'AP-F15: R-P9c stated in Annex P.5', 'AP-F18: R-P2d move-to-tail stated in Annex P.5']
    if not b['binding']:
        nonblocking.append('T-018 shard 1065 pinning_escapes: generic relay pinning, tracked as pre-existing Bitcoin '
                           'Core relay policy, not a SIT-BIP rule')
    report = {'schema': 'sitoshi/redteam/annex-p5-f19-t018-pinning/1',
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'annex_p5_rule_text': rule_text, 'part_a_ap_f19': a, 'part_b_t018_pinning': b,
              'rerun_annex_p5': c5, 'rerun_turn1639': c39,
              'closed': closed, 'remaining_blockers': blockers, 'nonblocking': nonblocking,
              'veto_lift_ready': not blockers,
              'veto_policy': 'Red-Team flips to APPROVE on the turn after this gate PASSes with remaining_blockers == [].',
              'scope': ('Relay model in message units (pin window = L_MAX + 1 units stands for T_pin = 120 s); not run in '
                        'bitcoind. Pin cap counted in ML-DSA-44 keys. Attacker cost (fees, mempool admission of its own '
                        'key-reusing transactions) not modeled. Community code fetched as text, never executed.'),
              'z3_version': z3.get_version_string(), 'status': 'PASS', 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    sat = a['saturation']
    print('PASS: AP-F19 cap fills at %.1f elisions/s; honest elided %.4f -> %.4f under flood, notfound 0 at caps %s, '
          'cap0 = baseline %d B; T-018 1065 binding=%s; P.5 rc %d, T1639 rc %d; blockers %d' % (
              a['attacker_elisions_per_s_to_saturate'], sat[0]['honest_elided_fraction'],
              sat[-1]['honest_elided_fraction'], [r['pin_cap_keys'] for r in a['cap_sweep']],
              a['no_elision_baseline_B'], b['binding'], c5['rc'], c39['rc'], len(blockers)))


if __name__ == '__main__':
    main()
