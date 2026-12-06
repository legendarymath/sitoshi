#!/usr/bin/env python3
# RT-OTS2c: anchor RT-OTS2b's BIP341 script-path sighash (implementation/redteam/
# rt_ots2b_fee_bump_digest_invariance_gate.py, Turn 2155) to Bitcoin Core's official
# bip341_wallet_vectors.json. RT-OTS2b's scope note said its sighash was 'not
# cross-checked against the BIP341 JSON vectors'; W6.1 (Turn 2163) reuses its table.
#
# Method: load RT-OTS2b unmodified, capture the exact TapSighash preimage its
# sigmsg_digest builds, convert script-path -> key-path (spend_type 0x02 -> 0x00 and
# strip the 37-byte BIP342 extension, which must equal tapleaf||0x00||0xffffffff), and
# require byte equality with Core's sigMsg and sigHash for every keyPathSpending case.
# Then run two negative controls with exact predicted mismatch sets and rerun Part B.
import glob, hashlib, importlib.util, json, os, struct, sys, time
from urllib.request import urlopen

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
TARGET = os.path.join(HERE, 'rt_ots2b_fee_bump_digest_invariance_gate.py')
CORE_URL = 'https://raw.githubusercontent.com/bitcoin/bitcoin/v27.1/src/test/data/bip341_wallet_vectors.json'
CACHE = '/tmp/sitoshi_bip341_wallet_vectors_v27_1.json'
REQUIRED_TYPES = {0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83}
FAILS = []


def log(m):
    print('[rt-ots2c %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def check(name, cond):
    if not cond:
        FAILS.append(name)
    return bool(cond)


def sha(b):
    return hashlib.sha256(b).digest()


def load_target():
    spec = importlib.util.spec_from_file_location('rt_ots2b_target', TARGET)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def load_vectors():
    cands = []
    env = os.environ.get('SITOSHI_CORE_BIP341_VECTORS')
    if env:
        cands.append(env)
    cands.append(CACHE)
    for pat in ('/workspace/*/src/test/data/bip341_wallet_vectors.json',
                '/workspace/sitoshi/tools/*/src/test/data/bip341_wallet_vectors.json',
                '/root/*/src/test/data/bip341_wallet_vectors.json',
                '/opt/*/src/test/data/bip341_wallet_vectors.json'):
        cands += sorted(glob.glob(pat))
    for p in cands:
        if os.path.isfile(p):
            raw = open(p, 'rb').read()
            try:
                json.loads(raw)['keyPathSpending']
                return raw, os.path.abspath(p)
            except Exception:
                continue
    with urlopen(CORE_URL, timeout=30) as r:
        raw = r.read()
    json.loads(raw)['keyPathSpending']
    try:
        with open(CACHE, 'wb') as fh:
            fh.write(raw)
    except OSError:
        pass
    return raw, CORE_URL


class Reader:
    def __init__(self, b):
        self.b, self.i = b, 0

    def take(self, n):
        if self.i + n > len(self.b):
            raise ValueError('truncated tx')
        out = self.b[self.i:self.i + n]
        self.i += n
        return out

    def u(self, n):
        return int.from_bytes(self.take(n), 'little')

    def cs(self):
        n = self.u(1)
        if n < 0xfd:
            return n
        return self.u({0xfd: 2, 0xfe: 4, 0xff: 8}[n])


def parse_tx(given):
    r = Reader(bytes.fromhex(given['rawUnsignedTx']))
    version = struct.unpack('<i', r.take(4))[0]
    n = r.cs()
    if n != len(given['utxosSpent']):
        raise ValueError('prevout count mismatch')
    ins = []
    for sp in given['utxosSpent']:
        txid = r.take(32)
        vout = r.u(4)
        r.take(r.cs())
        seq = r.u(4)
        ins.append({'txid': txid, 'vout': vout, 'amount': sp['amountSats'],
                    'spk': bytes.fromhex(sp['scriptPubKey']), 'seq': seq})
    outs = []
    for _ in range(r.cs()):
        v = struct.unpack('<q', r.take(8))[0]
        outs.append((v, r.take(r.cs())))
    lock = r.u(4)
    if r.i != len(r.b):
        raise ValueError('trailing bytes')
    return {'version': version, 'locktime': lock, 'ins': ins, 'outs': outs}


def spend_type_pos(ht):
    acp = bool(ht & 0x80)
    ot = ht & 3
    # epoch(1) hash_type(1) version(4) locktime(4) [4 x 32 if !ACP] [32 if not NONE/SINGLE]
    return 1 + 1 + 4 + 4 + (0 if acp else 128) + (0 if ot in (2, 3) else 32)


def to_keypath(m, ht, leaf, swap=True):
    pos = spend_type_pos(ht)
    ext = leaf + bytes([0]) + struct.pack('<I', 0xffffffff)
    ok_struct = (m[0] == 0 and m[1] == ht and m[pos] == 2 and m[-37:] == ext)
    if not swap:
        return m, ok_struct
    return m[:pos] + bytes([0]) + m[pos + 1:-37], ok_struct


def main():
    mod = load_target()
    orig = mod.tagged
    captured = {}

    def cap(tag, msg):
        if tag == 'TapSighash':
            captured['m'] = msg
        return orig(tag, msg)

    raw, origin = load_vectors()
    V = json.loads(raw)
    leaf = orig('TapLeaf', bytes([0xc0]) + mod.ser_script(bytes([0x51])))
    log('vectors from %s sha256 %s' % (origin, sha(raw).hex()[:16]))

    cases = []
    for gi, group in enumerate(V['keyPathSpending']):
        tx = parse_tx(group['given'])
        for case in group['inputSpending']:
            f = case['given']
            cases.append({'g': gi, 'tx': tx, 'idx': f['txinIndex'], 'ht': f['hashType'],
                          'annex': 'annex' in f, 'exp': case['intermediary']})

    def run(tx, c, swap=True):
        mod.tagged = cap
        try:
            d = mod.sigmsg_digest(tx, c['idx'], c['ht'], leaf)
        finally:
            mod.tagged = orig
        m = captured['m']
        kp, ok_struct = to_keypath(m, c['ht'], leaf, swap)
        return {'digest_consistent': d == orig('TapSighash', m), 'struct': ok_struct,
                'msg_eq': kp.hex() == c['exp']['sigMsg'].lower(),
                'hash_eq': orig('TapSighash', kp).hex() == c['exp']['sigHash'].lower()}

    rows, skipped = [], 0
    for c in cases:
        if c['annex']:
            skipped += 1
            continue
        r = run(c['tx'], c)
        rows.append({'group': c['g'], 'input': c['idx'], 'hash_type': '0x%02x' % c['ht'], **r})
    matched = [x for x in rows if x['msg_eq'] and x['hash_eq'] and x['struct'] and x['digest_consistent']]
    types_seen = sorted({int(x['hash_type'], 16) for x in matched})
    check('V1_all_cases_match_core', len(rows) > 0 and len(matched) == len(rows))
    check('V2_all_seven_hash_types_covered', REQUIRED_TYPES.issubset(set(types_seen)))
    check('V3_no_annex_skips', skipped == 0)
    log('V cases %d matched %d types %s skipped %d' % (len(rows), len(matched), [hex(t) for t in types_seen], skipped))

    # N1: +1 sat on input 0 amount. Predicted mismatch: every non-ACP case, and ACP cases for input 0.
    n1_obs, n1_pred = [], []
    for c in cases:
        if c['annex']:
            continue
        tx2 = dict(c['tx'])
        tx2['ins'] = [dict(i) for i in c['tx']['ins']]
        tx2['ins'][0]['amount'] += 1
        r = run(tx2, c)
        n1_obs.append(not (r['msg_eq'] and r['hash_eq']))
        n1_pred.append((not (c['ht'] & 0x80)) or c['idx'] == 0)
    n1_ok = n1_obs == n1_pred
    check('N1_amount_plus_one_exact_prediction', n1_ok and any(n1_obs))

    # N2: reverse outputs. Predicted mismatch: DEFAULT/ALL, and SINGLE whose own output changed.
    n2_obs, n2_pred = [], []
    for c in cases:
        if c['annex']:
            continue
        tx2 = dict(c['tx'])
        tx2['outs'] = list(reversed(c['tx']['outs']))
        ot = c['ht'] & 3
        r = run(tx2, c)
        n2_obs.append(not (r['msg_eq'] and r['hash_eq']))
        n2_pred.append(ot in (0, 1) or (ot == 3 and tx2['outs'][c['idx']] != c['tx']['outs'][c['idx']]))
    n2_ok = n2_obs == n2_pred
    check('N2_reversed_outputs_exact_prediction', n2_ok and any(n2_obs))

    # N3: harness sensitivity: leaving spend_type at 0x02 with the extension attached must never match.
    n3 = [run(c['tx'], c, swap=False) for c in cases if not c['annex']]
    check('N3_unconverted_script_path_never_matches', all(not (r['msg_eq'] or r['hash_eq']) for r in n3))
    log('N1 exact %s (%d hit) | N2 exact %s (%d hit) | N3 ok' % (n1_ok, sum(n1_obs), n2_ok, sum(n2_obs)))

    # Part B rerun, unchanged code, unpatched hash.
    mod.tagged = orig
    mod.FAILS.clear()
    b = mod.part_b()
    t = b['table']
    check('B0_part_b_internal_checks', mod.FAILS == [])
    check('B1_table_mismatches_zero', b.get('table_mismatches') == 0)
    check('B2_0x83_stealable_39000', t['0x83']['stealable_sat'] == 39000)
    check('B3_0x82_stealable_99000', t['0x82']['stealable_sat'] == 99000)
    log('B rerun: mismatches %s, 0x83 %s, 0x82 %s' % (b.get('table_mismatches'), t['0x83']['stealable_sat'], t['0x82']['stealable_sat']))

    verdict = 'RTOTS2C_BIP341_VECTOR_ANCHORED' if not FAILS else 'RTOTS2C_FAIL'
    report = {
        'gate': 'RT-OTS2c',
        'target': os.path.relpath(TARGET, os.path.join(HERE, '..', '..')),
        'target_sha256': sha(open(TARGET, 'rb').read()).hex(),
        'vectors': {'origin': origin, 'sha256': sha(raw).hex(), 'cases': len(rows), 'matched': len(matched),
                    'hash_types_matched': ['0x%02x' % x for x in types_seen], 'annex_skipped': skipped},
        'rows': rows,
        'negative_controls': {'N1_amount_plus_one': {'exact': n1_ok, 'mismatches': sum(n1_obs)},
                              'N2_reversed_outputs': {'exact': n2_ok, 'mismatches': sum(n2_obs)},
                              'N3_unconverted': 'never_matches' if 'N3_unconverted_script_path_never_matches' not in FAILS else 'FAILED'},
        'part_b_rerun': {'table_mismatches': b.get('table_mismatches'),
                         'stealable_0x83': t['0x83']['stealable_sat'], 'stealable_0x82': t['0x82']['stealable_sat']},
        'verdict': verdict,
        'findings': [
            'RTOTS2C-C1: RT-OTS2b sigmsg_digest reproduces Core v27.1 BIP341 sigMsg and sigHash for every keyPathSpending case after the spend_type/extension conversion, closing the RT-OTS2b scope note. The 39,000 / 99,000 sat theft figures and the W6.1 table therefore rest on a vector-checked sighash.',
            'RTOTS2C-S1 scope: the vectors exercise key-path messages; the script-path difference is checked structurally (spend_type byte 0x02 and tail tapleaf||0x00||0xffffffff per BIP342), not against an independent script-path vector. No annex cases.'
        ],
        'fails': FAILS,
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1))
    print('%s: RT-OTS2c | %s | matched %d/%d | types %d | failed %s' % ('PASS' if not FAILS else 'FAIL', verdict, len(matched), len(rows), len(types_seen), FAILS))
    sys.exit(0 if not FAILS else 1)


if __name__ == '__main__':
    main()
