"""Red-Team audit of Turn 623's signer funding-body parser.

Target: implementation/regtest/sweep_funding_witness_projection.py :: recover()

Findings checked here:
  G1  recover() accepts a witness-flagged body whose every witness stack is empty.
      Core refuses this serialization ('Superfluous witness record').
  G2  recover() caps the body at 4,000,000 bytes regardless of stripped size, so it
      accepts bodies whose BIP-141 weight 3*stripped + total exceeds MAX_BLOCK_WEIGHT.
  M   Turn 623's 30 refusal checks catch only a minority of single-check mutants.

Neither gap lets a host change amounts or keys: the txid binds the stripped bytes.
The effects are conformance and liveness: the signer authenticates bodies that no
node would parse or mine, and it streams unhashed bytes that no block could carry.
"""
import hashlib
import json
import random
import tempfile
import types
from pathlib import Path

from z3 import Int, Optimize, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
TARGET = ROOT / 'implementation/regtest/sweep_funding_witness_projection.py'
VERIFY = 'python3 implementation/redteam/funding_parser_conformance_audit.py'
MAX_WEIGHT = 4_000_000
SEQ = (0xfffffffd).to_bytes(4, 'little')


def require(cond, why):
    if not cond:
        raise AssertionError(why)


def load(source, name):
    mod = types.ModuleType(name)
    mod.__file__ = str(TARGET)
    exec(compile(source, str(TARGET), 'exec'), mod.__dict__)
    return mod


def cs(n):
    if n < 253:
        return bytes([n])
    if n <= 0xffff:
        return b'\xfd' + n.to_bytes(2, 'little')
    if n <= 0xffffffff:
        return b'\xfe' + n.to_bytes(4, 'little')
    return b'\xff' + n.to_bytes(8, 'little')


def compact_at(b, i):
    tag = b[i]
    if tag < 253:
        return tag
    w = {253: 2, 254: 4, 255: 8}[tag]
    return int.from_bytes(b[i + 1:i + 1 + w], 'little')


def txid_of(stripped):
    return hashlib.sha256(hashlib.sha256(stripped).digest()).digest()[::-1].hex()


def p2tr(rng):
    return b'\x51\x20' + rng.randbytes(32)


def parts(rng, n_in, scripts, amounts):
    ins = [rng.randbytes(32) + rng.randrange(4).to_bytes(4, 'little') + b'\x00' + SEQ for _ in range(n_in)]
    outs = [a.to_bytes(8, 'little') + cs(len(s)) + s for a, s in zip(amounts, scripts)]
    return {'version': (2).to_bytes(4, 'little'), 'ins': ins, 'outs': outs, 'lock': bytes(4), 'out_count': cs(len(outs))}


def stripped(p):
    return p['version'] + cs(len(p['ins'])) + b''.join(p['ins']) + p['out_count'] + b''.join(p['outs']) + p['lock']


def full(p, witnesses):
    w = b''.join(cs(len(st)) + b''.join(cs(len(it)) + it for it in st) for st in witnesses)
    return p['version'] + b'\x00\x01' + cs(len(p['ins'])) + b''.join(p['ins']) + p['out_count'] + b''.join(p['outs']) + w + p['lock']


def pad_to(p, target):
    x = 64
    for _ in range(6):
        w = [[bytes(x)]] + [[bytes(64)] for _ in range(len(p['ins']) - 1)]
        b = full(p, w)
        if len(b) == target:
            return b
        x += target - len(b)
    raise AssertionError('padding did not converge')


def hardened(recover, body, txid, req):
    """Turn 623 recover() plus the two missing consensus-shape checks."""
    records, consumed, committed = recover(body, txid, req)
    if 3 * committed + len(body) > MAX_WEIGHT:
        raise ValueError('block weight')
    if body[4] == 0:
        n_in = compact_at(body, 6)
        section = body[6 + committed - 8:len(body) - 4]
        if section == bytes(n_in):
            raise ValueError('superfluous witness')
    return records, consumed, committed


def outcome(fn, body, txid, req):
    try:
        r = fn(body, txid, req)
        return ('ok', r[0], r[2])
    except ValueError as e:
        return ('refuse', str(e))
    except Exception as e:  # mutants may crash instead of refusing
        return ('crash', type(e).__name__)


MUTANTS = [
    ('m1_noncanonical', "require(value >= minimum, 'noncanonical CompactSize')", 'pass'),
    ('m2_stripped_envelope', "require(committed <= 1_000_000, 'stripped envelope')", 'pass'),
    ('m3_script_type', "require(script[:2] == bytes.fromhex('5120'), 'selected script type')", 'pass'),
    ('m4_script_width', "require(width == 34, 'selected script width')", 'pass'),
    ('m5_witness_flag', "require(exact(stream, 1) == bytes([1]), 'witness flag')", 'exact(stream, 1)'),
    ('m6_empty_inputs', "require(inputs > 0, 'empty inputs')", 'pass'),
    ('m7_wire_envelope', "require(0 < len(body) <= 4_000_000, 'wire envelope')", 'pass'),
    ('m8_trailing', "require(stream.tell() == len(body), 'trailing bytes')", 'pass'),
    ('m9_txid', "require(txid == expected_txid, 'funding txid')", 'pass'),
    ('m10_request_list', "require(len(rank) == len(requested) and len(rank) > 0, 'request list')", 'pass'),
    ('m11_requested_vout', "require(min(rank) >= 0 and max(rank) < outputs, 'requested vout')", 'pass'),
]


def build_cases():
    rng = random.Random(62304)
    scripts = [p2tr(rng) for _ in range(64)]
    amounts = [1_000_000 + i for i in range(64)]
    p = parts(rng, 3, scripts, amounts)
    s = stripped(p)
    f = full(p, [[rng.randbytes(64)] for _ in range(3)])
    txid = txid_of(s)
    require(len(s) == 2885 and len(f) == 3085, f'fixture size {len(s)} {len(f)}')
    req = random.Random(7).sample(range(64), 8)
    oracle = [(amounts[v], scripts[v][2:]) for v in req]
    cases = []

    def add(group, name, body, tx, rq, expect):
        cases.append({'group': group, 'name': name, 'body': body, 'txid': tx, 'req': rq, 'expect': expect})

    add('honest', 'full', f, txid, req, 'ok')
    add('honest', 'stripped', s, txid, req, 'ok')
    for tag, body in (('full', f), ('stripped', s)):
        add('t623', tag + ' last byte flipped', body[:-1] + bytes([body[-1] ^ 1]), txid, [0], 'funding txid')
        add('t623', tag + ' truncated', body[:-1], txid, [0], 'short read')
        add('t623', tag + ' trailing byte', body + bytes(1), txid, [0], 'trailing bytes')
        add('t623', tag + ' duplicate request', body, txid, [0, 0], 'request list')
        add('t623', tag + ' vout 64', body, txid, [64], 'requested vout')
    p1 = dict(p)
    p1['out_count'] = b'\xfd' + (64).to_bytes(2, 'little')
    s1 = stripped(p1)
    add('ext', 'E1 noncanonical output count', s1, txid_of(s1), [0], 'noncanonical CompactSize')
    p2 = dict(p)
    p2['ins'] = [rng.randbytes(32) + bytes(4) + cs(1_000_000) + bytes(1_000_000) + SEQ]
    s2 = stripped(p2)
    add('ext', 'E2 stripped body above 1,000,000 B', s2, txid_of(s2), [0], 'stripped envelope')
    scripts_m = [b'\x00\x14' + rng.randbytes(20), b'\x00\x20' + rng.randbytes(32)] + [p2tr(rng) for _ in range(6)]
    amounts_m = [5000 + i for i in range(8)]
    pm = parts(rng, 2, scripts_m, amounts_m)
    fm = full(pm, [[rng.randbytes(64)] for _ in range(2)])
    tm = txid_of(stripped(pm))
    add('honest', 'mixed outputs, P2TR request', fm, tm, [2, 7], 'ok')
    add('ext', 'E3 P2WPKH output requested', fm, tm, [0], 'selected script width')
    add('ext', 'E4 P2WSH output requested', fm, tm, [1], 'selected script type')
    add('ext', 'E5 witness flag 0x02', f[:5] + b'\x02' + f[6:], txid, [0], 'witness flag')
    body6 = p['version'] + b'\x00\x01\x00' + p['out_count'] + b''.join(p['outs']) + p['lock']
    s6 = p['version'] + b'\x00' + p['out_count'] + b''.join(p['outs']) + p['lock']
    add('ext', 'E6 zero inputs behind witness marker', body6, txid_of(s6), [0], 'empty inputs')
    add('ext', 'E7 4,000,001 B body', pad_to(p, 4_000_001), txid, [0], 'wire envelope')
    g1 = p['version'] + b'\x00\x01' + s[4:-4] + bytes(3) + p['lock']
    g2 = pad_to(p, 4_000_000)
    require(len(g1) == 2890 and len(g2) == 4_000_000, 'gap body sizes')
    add('gap', 'G1 all-empty witness stacks', g1, txid, req, 'superfluous witness')
    add('gap', 'G2 4,000,000 B body, weight above block limit', g2, txid, req, 'block weight')
    return cases, {'p': p, 's': s, 'f': f, 'txid': txid, 'oracle': oracle, 'g1': g1, 'g2': g2}


def random_differential(recover, n=200):
    rng = random.Random(4231)
    mismatches = 0
    for _ in range(n):
        k = rng.randint(1, 80)
        scripts, kinds = [], []
        for _ in range(k):
            t = rng.random()
            if t < 0.7:
                scripts.append(p2tr(rng)); kinds.append(True)
            elif t < 0.85:
                scripts.append(b'\x00\x14' + rng.randbytes(20)); kinds.append(False)
            else:
                scripts.append(b'\x6a' + cs(10) + rng.randbytes(10)); kinds.append(False)
        if not any(kinds):
            scripts[0] = p2tr(rng); kinds[0] = True
        amounts = [rng.randrange(0, 2_100_000_000_000_000) for _ in range(k)]
        n_in = rng.randint(1, 6)
        p = parts(rng, n_in, scripts, amounts)
        wit = [[rng.randbytes(rng.randint(0, 200)) for _ in range(rng.randint(0, 3))] for _ in range(n_in)]
        wit[0] = wit[0] or [rng.randbytes(64)]
        s = stripped(p)
        tx = txid_of(s)
        pool = [i for i, ok in enumerate(kinds) if ok]
        req = rng.sample(pool, rng.randint(1, len(pool)))
        oracle = [(amounts[v], scripts[v][2:]) for v in req]
        for body in (full(p, wit), s):
            a = outcome(recover, body, tx, req)
            b = outcome(lambda x, y, z: hardened(recover, x, y, z), body, tx, req)
            if not (a[0] == 'ok' and a == b and a[1] == oracle and a[2] == len(s)):
                mismatches += 1
    return 2 * n, mismatches


def core_check(mod, fx):
    with tempfile.TemporaryDirectory(prefix='sitoshi-rt-parser-') as d:
        node = mod.Node(Path(d))
        try:
            version = node.ready()
            honest = node.rpc('decoderawtransaction', [fx['f'].hex(), True])
            require(honest['txid'] == fx['txid'], 'Core honest txid')
            try:
                node.rpc('decoderawtransaction', [fx['g1'].hex(), True])
                g1 = 'decoded'
            except RuntimeError as e:
                g1 = str(e)
            big = node.rpc('decoderawtransaction', [fx['g2'].hex(), True])
        finally:
            node.close()
    require('decode' in g1.lower(), f'Core accepted superfluous witness body: {g1}')
    require(big['txid'] == fx['txid'] and int(big['weight']) == 3 * len(fx['s']) + len(fx['g2']), 'Core G2 weight')
    require(int(big['weight']) > MAX_WEIGHT, 'G2 should exceed block weight')
    return {'core': version, 'honest_weight_wu': int(honest['weight']), 'g1_core_result': g1, 'g2_core_weight_wu': int(big['weight']), 'g2_core_txid_matches': True}


def z3_checks():
    S, T = Int('S'), Int('T')
    out = []
    s1 = Solver()
    s1.add(S >= 60, S <= 1_000_000, T >= S + 2, T <= 4_000_000, 3 * S + T > MAX_WEIGHT)
    out.append({'name': 'T623 envelope admits a body whose weight exceeds MAX_BLOCK_WEIGHT', 'expected': 'sat', 'result': str(s1.check())})
    s2 = Solver()
    s2.add(S >= 60, S <= 1_000_000, T >= S, 3 * S + T <= MAX_WEIGHT, T - S > 4 * (1_000_000 - S))
    out.append({'name': 'hardened rule: unhashed bytes exceed 4*(1,000,000 - stripped)', 'expected': 'unsat', 'result': str(s2.check())})
    o = Optimize()
    o.add(S >= 60, S <= 1_000_000, T >= S, T <= 4_000_000)
    o.maximize(T - (MAX_WEIGHT - 3 * S))
    require(o.check() == sat, 'optimize')
    excess = o.model().eval(T - (MAX_WEIGHT - 3 * S)).as_long()
    out.append({'name': 'max bytes T623 admits beyond any block-valid body', 'expected': 3_000_000, 'result': excess})
    require(out[0]['result'] == 'sat' and out[1]['result'] == 'unsat' and excess == 3_000_000, 'z3 results')
    return out


def main():
    source = TARGET.read_text(encoding='utf-8')
    original = load(source, 't623_original')
    recover = original.recover
    cases, fx = build_cases()
    hard = lambda b, t, r: hardened(recover, b, t, r)

    base = []
    for c in cases:
        o = outcome(recover, c['body'], c['txid'], c['req'])
        h = outcome(hard, c['body'], c['txid'], c['req'])
        if c['group'] == 'gap':
            require(o[0] == 'ok' and o[1] == fx['oracle'], f"T623 should accept {c['name']}: {o[:2]}")
            require(h == ('refuse', c['expect']), f"hardened should refuse {c['name']}: {h[:2]}")
        elif c['expect'] == 'ok':
            require(o[0] == 'ok' and o == h, f"honest {c['name']}: {o[:2]} {h[:2]}")
        else:
            require(o == ('refuse', c['expect']) and h == o, f"{c['name']}: T623 {o[:2]} hardened {h[:2]}")
        base.append(o)
    require(base[0][1] == fx['oracle'] and base[1][1] == fx['oracle'], 'oracle records')

    t623_idx = [i for i, c in enumerate(cases) if c['group'] in ('honest', 't623')]
    ext_idx = [i for i, c in enumerate(cases) if c['group'] in ('honest', 't623', 'ext')]
    mutants = []
    for name, old, new in MUTANTS:
        require(source.count(old) == 1, f'mutation site {name}')
        m = load(source.replace(old, new), 't623_' + name).recover
        res = {i: outcome(m, cases[i]['body'], cases[i]['txid'], cases[i]['req']) for i in ext_idx}
        k623 = [cases[i]['name'] for i in t623_idx if res[i] != base[i]]
        kext = [cases[i]['name'] for i in ext_idx if res[i] != base[i]]
        mutants.append({'mutant': name, 'killed_by_t623_suite': bool(k623), 'killed_by_extended_suite': bool(kext), 'first_killing_case': (k623 or kext or [None])[0]})
    t623_kills = sum(m['killed_by_t623_suite'] for m in mutants)
    ext_kills = sum(m['killed_by_extended_suite'] for m in mutants)
    require(ext_kills == len(MUTANTS), f'extended suite missed {[m["mutant"] for m in mutants if not m["killed_by_extended_suite"]]}')
    require(t623_kills == 4, f'T623 suite kill count {t623_kills}')

    diff_n, diff_bad = random_differential(recover)
    require(diff_bad == 0, f'differential mismatches {diff_bad}')
    core = core_check(original, fx)
    z3 = z3_checks()

    report = {
        'result': 'PASS',
        'target': str(TARGET.relative_to(ROOT)),
        'target_sha256': hashlib.sha256(source.encode('utf-8')).hexdigest(),
        'fixture': {'stripped_bytes': len(fx['s']), 'full_bytes': len(fx['f']), 'inputs': 3, 'outputs': 64, 'requested': 8},
        'gaps': {
            'G1_superfluous_witness': {'bytes': len(fx['g1']), 't623': 'accepted, records equal honest', 'core': core['g1_core_result'], 'hardened': 'superfluous witness'},
            'G2_overweight_body': {'bytes': len(fx['g2']), 'weight_wu': 3 * len(fx['s']) + len(fx['g2']), 'core_weight_wu': core['g2_core_weight_wu'], 't623': 'accepted', 'hardened': 'block weight'},
        },
        'cases': [{'group': c['group'], 'name': c['name'], 'bytes': len(c['body']), 't623': list(base[i][:2]) if base[i][0] != 'ok' else 'ok'} for i, c in enumerate(cases)],
        'mutation': {'mutants': len(MUTANTS), 'killed_by_t623_30_refusals': t623_kills, 'killed_by_extended_suite': ext_kills, 'detail': mutants},
        'differential': {'bodies': diff_n, 'mismatches': diff_bad},
        'core': core,
        'z3': z3,
        'required_signer_rule': 'After the txid check, refuse a funding body if 3*stripped_bytes + total_bytes > 4,000,000 (BIP-141 MAX_BLOCK_WEIGHT) or if it carries the witness marker while every witness stack is empty. Refusal tests must cover non-canonical CompactSize, stripped size above 1,000,000 B, non-P2TR requested outputs of width 22 and 34, a flag byte other than 0x01, zero inputs behind the marker, and a body above the wire cap.',
        'scope': 'Wallet funding-body parser only. The txid binds stripped content, so neither gap changes amounts, keys, or BIP-341 sighashes. Impact: the signer authenticates bodies that Core will not deserialize or mine, and a host can stream up to 3,000,000 unhashed bytes more than any block-valid body. Synthetic bodies; Core is used only for decode and weight.',
        'v0_4': 'unaffected: Turn 623 is a wallet benchmark, not R6.20 or frozen R8 consensus text',
        'v0_5_blockers': ['SIT-BIP-0102 R5.7-g4 logged-vsize fix (Turn 600)', 'SIT-BIP-0103 S23-m distinct-body meter (Turn 609)'],
        'verify_cmd': VERIFY,
        'self_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(report, indent=1))
    print(f"PASS Red-Team funding parser audit: {core['core']}; G1 {len(fx['g1'])} B accepted by T623, Core: decode failed; G2 {len(fx['g2'])} B at {core['g2_core_weight_wu']} WU accepted by T623; mutants T623 {t623_kills}/{len(MUTANTS)} vs extended {ext_kills}/{len(MUTANTS)}; differential {diff_n} bodies 0 mismatches; Z3 slack {z3[2]['result']} B")


if __name__ == '__main__':
    main()
