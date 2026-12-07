#!/usr/bin/env python3
"""SIT-BIP-0002 R6.6-H2: consolidated Falcon-512 E1 conformance vector set v2.

RT-H1.1 (T2564) showed that H1's vector set (sit-falcon-e1-vectors/1) has no class
exercising the normative 'coefficient magnitude > 2047' rejection. This script:
  1. reruns RT-H1.1 and requires stock liboqs to accept 0 over-cap signatures;
  2. loads (or regenerates) the H1 vector file;
  3. merges both into sit-falcon-e1-vectors/2 with one public-key table;
  4. replays every vector through stock liboqs AND an independent strict decoder
     written from the H1 rule text (capped and uncapped modes);
  5. proves with Z3 that the norm bound alone does not imply the cap.
Rule text and FA 1630 / FE 1817 WU rows are unchanged. Exit 0 iff every check passes.
"""
import hashlib, json, subprocess, sys, time
from pathlib import Path
import oqs
from z3 import Int, Solver, sat, unsat

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
H1_SRC = 'specs/drafts/sit_bip_0002_r6_6_h1_falcon_row_freeze_vectors.py'
H1_VEC = ROOT / 'specs/drafts/sit_bip_0002_r6_6_h1_falcon_e1_vectors.json'
RT_SRC = 'implementation/redteam/rt_h11_falcon_overcap_coefficient_split_gate.py'
RT_VEC = ROOT / 'implementation/redteam/rt_h11_falcon_overcap_vectors.json'
OUT_VEC = ROOT / 'specs/drafts/sit_bip_0002_r6_6_h2_falcon_e1_vectors_v2.json'
SIG_LEN = 666
HDR = 0x39
NONCE = 40
N = 512
BETA2 = 34034726
CAP = 2047
FA_ROW = 1630
FE_ROW = 1817
RT_CLASS = {'honest': 'rt_honest', 'v0': 'crafted_v0', 'incap_high': 'crafted_incap_high', 'overcap': 'overcap_coef'}

checks = {}


def chk(name, cond):
    checks[name] = bool(cond)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def run(rel, timeout=220):
    p = subprocess.run([sys.executable, rel], cwd=str(ROOT), capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout, p.stderr


def last_json(out):
    i = out.find('{')
    j = out.rfind('}')
    if i < 0 or j < i:
        return None
    try:
        return json.loads(out[i:j + 1])
    except Exception:
        return None


def strict_decode(sig, cap=True):
    """Independent decoder from the H1 rule text. Returns (ok, reason, max_abs)."""
    if len(sig) != SIG_LEN:
        return False, 'length', None
    if sig[0] != HDR:
        return False, 'header', None
    bits = ''.join(format(b, '08b') for b in sig[1 + NONCE:])
    total = len(bits)
    pos = 0
    mx = 0
    for _ in range(N):
        if pos + 8 > total:
            return False, 'truncated', mx
        neg = bits[pos] == '1'
        low = int(bits[pos + 1:pos + 8], 2)
        pos += 8
        high = 0
        while True:
            if pos >= total:
                return False, 'truncated', mx
            if bits[pos] == '1':
                pos += 1
                break
            high += 1
            pos += 1
            if cap and high > 15:
                return False, 'cap', max(mx, (high << 7) | low)
        t = (high << 7) | low
        if neg and t == 0:
            return False, 'neg_zero', mx
        mx = max(mx, t)
    end = (pos + 7) // 8 * 8
    if '1' in bits[pos:end]:
        return False, 'trailing_bits', mx
    if '1' in bits[end:]:
        return False, 'trailing_bytes', mx
    return True, None, mx


def stock_ok(ver, msg, sig, pk):
    try:
        return bool(ver.verify(msg, sig, pk))
    except Exception:
        return False


def replay(alg, vlist, pklist):
    ver = oqs.Signature(alg)
    res = []
    for v in vlist:
        s = bytes.fromhex(v['sig'])
        m = bytes.fromhex(v['msg'])
        pk = bytes.fromhex(pklist[v['key']])
        st = stock_ok(ver, m, s, pk)
        rule = (len(s) == SIG_LEN) and st
        ok, reason, mx = strict_decode(s, True)
        uok, ureason, umx = strict_decode(s, False)
        res.append(dict(stock=st, rule=rule, strict=ok, reason=reason, mx=mx, uok=uok, ureason=ureason, umx=umx, slen=len(s), hdr=s[0] if s else None))
    return res


def fail_exit(msg):
    print(json.dumps({'gate': 'R6.6-H2', 'error': msg, 'checks': checks}, indent=1))
    print('FAIL: SIT-BIP-0002 R6.6-H2 | ' + msg)
    sys.exit(1)


def main():
    # 1. RT-H1.1 rerun
    rc, out, err = run(RT_SRC)
    rt = last_json(out)
    tok = rt.get('token') if rt else None
    chk('rt_h11_exit0', rc == 0)
    chk('rt_h11_stock_never_accepts_overcap', rt is not None and rt.get('stock_accepts_overcap') == 0
        and tok != 'RT_H11_STOCK_ACCEPTS_OVERCAP_H1_RULE_CONTRADICTED')
    chk('rt_vec_file_present', RT_VEC.exists())
    # 2. H1 vector file
    h1_regen = False
    if not H1_VEC.exists():
        rc1, out1, err1 = run(H1_SRC)
        h1_regen = True
        chk('h1_rerun_exit0_token', rc1 == 0 and 'H1_FALCON_E1P_FROZEN_FA_1630' in out1)
    chk('h1_vec_file_present', H1_VEC.exists())
    if not (RT_VEC.exists() and H1_VEC.exists()):
        fail_exit('missing input vector file; rt rc=%s stderr_tail=%s' % (rc, err[-400:]))
    h1_blob = H1_VEC.read_bytes()
    rt_blob = RT_VEC.read_bytes()
    h1 = json.loads(h1_blob)
    rtd = json.loads(rt_blob)
    alg = h1['alg']
    chk('alg_match', alg == rtd.get('alg'))
    rule = h1['rule_text']
    chk('rule_pins_cap', 'magnitude > 2047' in rule)
    chk('rule_pins_rows', ('%d WU' % FA_ROW) in rule and ('%d WU' % FE_ROW) in rule)

    # 3. merge
    pks, pkidx, vecs = [], {}, []

    def addpk(h):
        if h not in pkidx:
            pkidx[h] = len(pks)
            pks.append(h)
        return pkidx[h]

    for v in h1['vectors']:
        vecs.append(dict(source='H1', key=addpk(h1['public_keys'][v['key']]), cls=v['class'],
                         msg=v['msg'], sig=v['sig'], expect_accept=bool(v['expect_accept'])))
    for v in rtd['vectors']:
        vecs.append(dict(source='RT-H1.1', key=addpk(v['pk']), cls=RT_CLASS.get(v['kind'], 'rt_' + v['kind']),
                         msg=v['msg'], sig=v['sig'], expect_accept=(v['expected'] == 'accept')))

    # 4. replay
    res = replay(alg, vecs, pks)
    chk('rule_matches_expect_all', all(r['rule'] == v['expect_accept'] for r, v in zip(res, vecs)))
    chk('stock_accept_666_implies_strict', all(r['strict'] for r in res if r['stock'] and r['slen'] == SIG_LEN))
    chk('strict_reject_implies_rule_reject', all(not r['rule'] for r in res if not r['strict']))
    by = {}
    for r, v in zip(res, vecs):
        by.setdefault(v['cls'], []).append((r, v))
    over = by.get('overcap_coef', [])
    n_rt_keys = len({v['key'] for v in vecs if v['source'] == 'RT-H1.1'})
    chk('overcap_count_ge_32', len(over) >= 32)
    chk('overcap_len666_hdr39', all(r['slen'] == SIG_LEN and r['hdr'] == HDR for r, _ in over))
    chk('overcap_stock_rejects_all', all(not r['stock'] for r, _ in over))
    chk('overcap_strict_reason_is_cap', all(r['reason'] == 'cap' for r, _ in over))
    chk('overcap_uncapped_decodes', all(r['uok'] for r, _ in over))
    chk('overcap_coef_in_2048_5833', all(r['umx'] is not None and 2048 <= r['umx'] <= 5833 for r, _ in over))
    inc = by.get('crafted_incap_high', [])
    chk('incap_count_eq_keys', len(inc) == n_rt_keys and n_rt_keys >= 8)
    chk('incap_strict_and_stock_accept', all(r['strict'] and r['stock'] for r, _ in inc))
    chk('incap_max_in_1920_2047', all(1920 <= r['mx'] <= 2047 for r, _ in inc))
    chk('v0_and_rt_honest_accept', all(r['stock'] and r['strict'] for c in ('crafted_v0', 'rt_honest') for r, _ in by.get(c, [])))
    h1_counts = {}
    for v in vecs:
        if v['source'] == 'H1':
            h1_counts[v['cls']] = h1_counts.get(v['cls'], 0) + 1
    chk('h1_originals_32', h1_counts.get('original') == 32)
    chk('h1_classes_min8', all(c >= 8 for c in h1_counts.values()))
    # wrong-message control
    ver = oqs.Signature(alg)
    acc = [v for v in vecs if v['expect_accept']][:8]
    wm = 0
    for v in acc:
        m = bytearray(bytes.fromhex(v['msg']))
        m[0] ^= 1
        wm += int(stock_ok(ver, bytes(m), bytes.fromhex(v['sig']), bytes.fromhex(pks[v['key']])))
    chk('wrong_message_control_rejects', len(acc) == 8 and wm == 0)

    # 5. Z3
    v = Int('v')
    s = Solver(); s.add(v == 5833, v * v <= BETA2); z_5833 = s.check() == sat
    s = Solver(); s.add(v >= 5834, v * v <= BETA2); z_5834 = s.check() == unsat
    R = rt.get('overcap_rest_norm2_max') if rt else None
    z_gap = False
    if isinstance(R, int):
        s = Solver(); s.add(v >= 2048, v * v + R <= BETA2); z_gap = s.check() == sat
    chk('z3_single_coef_5833_sat', z_5833)
    chk('z3_single_coef_5834_unsat', z_5834)
    chk('z3_norm_does_not_imply_cap_sat', z_gap)

    # 6. write v2 and replay from disk
    hist = {}
    for c, lst in by.items():
        h = {}
        for r, _ in lst:
            k = r['reason'] or 'strict_ok'
            h[k] = h.get(k, 0) + 1
        hist[c] = dict(n=len(lst), strict_reasons=h, rule_accept=sum(int(r['rule']) for r, _ in lst))
    doc = {
        'schema': 'sit-falcon-e1-vectors/2',
        'alg': alg,
        'rule_text': rule,
        'rule_text_sha256': sha(rule.encode()),
        'supersedes': {'sit-falcon-e1-vectors/1': sha(h1_blob), 'sit-falcon-e1-vectors/1-overcap': sha(rt_blob)},
        'conformance': 'A verifier conforms iff its accept bit equals expect_accept on every vector. strict_reject_reason is diagnostic only.',
        'public_keys': pks,
        'vectors': [dict(key=v['key'], cls=v['cls'], source=v['source'], msg=v['msg'], sig=v['sig'],
                         expect_accept=v['expect_accept'], strict_reject_reason=r['reason'])
                    for v, r in zip(vecs, res)],
    }
    blob = json.dumps(doc, sort_keys=True, separators=(',', ':')).encode()
    OUT_VEC.write_bytes(blob)
    re_doc = json.loads(OUT_VEC.read_bytes())
    re_res = replay(alg, re_doc['vectors'], re_doc['public_keys'])
    chk('v2_file_replay_identical', len(re_res) == len(res) and all(a['rule'] == b['rule'] and a['reason'] == b['reason'] for a, b in zip(res, re_res))
        and all(r['rule'] == v['expect_accept'] for r, v in zip(re_res, re_doc['vectors'])))

    ok = all(checks.values())
    token = 'H2_FALCON_E1_VECTORS_V2_CAP_COVERED_FA_1630' if ok else 'H2_FAILED'
    summary = {
        'gate': 'SIT-BIP-0002 R6.6-H2',
        'token': token,
        'rt_h11_token': tok,
        'h1_regenerated': h1_regen,
        'vectors_total': len(vecs),
        'public_keys': len(pks),
        'per_class': hist,
        'overcap_coefs': [r['umx'] for r, _ in over],
        'rows_wu_unchanged': {'FA': FA_ROW, 'FE': FE_ROW},
        'vector_file': {'path': str(OUT_VEC.relative_to(ROOT)), 'bytes': len(blob), 'sha256': sha(blob)},
        'scope': 'One host, liboqs Falcon-padded-512. Conformance is empirical over the published vectors; over-cap vectors are key-holder-crafted (no third-party malleability). Pricing is unaffected.',
        'veto_effect': 'R6.5 veto stands pending physical arm64/apple_m/riscv64 sit-z9-report/1 records.',
        'checks': checks,
        'checks_passed': sum(1 for x in checks.values() if x),
        'checks_total': len(checks),
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(summary, indent=1))
    print('%s: SIT-BIP-0002 R6.6-H2 | %s | vectors=%d overcap=%d cap_only=%s | FA=%d FE=%d | %d/%d checks' % (
        'PASS' if ok else 'FAIL', token, len(vecs), len(over), checks.get('overcap_strict_reason_is_cap'),
        FA_ROW, FE_ROW, summary['checks_passed'], summary['checks_total']))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
