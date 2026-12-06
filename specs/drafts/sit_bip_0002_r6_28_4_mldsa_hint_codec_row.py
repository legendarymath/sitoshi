#!/usr/bin/env python3
'''SIT-BIP-0002 R6.28.4 (0 consensus bytes): apply the R6.28.3 one-wire-form rule to
ML-DSA-44 hint codecs before any codec row is registered.

Rows: stock (FIPS 204, 2420 B), trim (4 cumulative hint counts + used index bytes),
ef (1-byte count + Elias-Fano over the 1024 global hint positions, zero padded).
Each codec row must (a) accept only encode(decode(b)) == b, (b) pass the R6.28.1 byte gate on
its encoded form (swept here over the codec region; the 2336-byte c||z prefix is copied
unchanged from stock and was covered by R6.28.1), and (c) charge decode time through rho.
rho comes from the Turn 1548 RunPod medians; Python decode time is not used.
R6.28 loop is at 6/6: frozen for v0.8; codec rows deferred to v0.9.
'''
import os, sys, json, time, hashlib, warnings, contextlib
from fractions import Fraction
from multiprocessing import Pool
warnings.filterwarnings('ignore')
with contextlib.redirect_stdout(sys.stderr):
    import oqs
import z3

T0 = time.time()
def log(m):
    print('[r6.28.4 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)

ALG = 'ML-DSA-44'
CT = 32; ZL = 2304; OMEGA = 80; K = 4
HOFF = CT + ZL; SIGLEN = 2420; PKLEN = 1312; U = K * 256
C_STOCK = 3256; BLOCK = 4000000
# Turn 1548 RunPod median thread ns per batch: (stock, trim, elias_fano)
T1548 = {64: (1028217.0, 1036540.0, 1058107.0),
         256: (4122954.5, 4174045.5, 4315924.0),
         1024: (16668768.5, 16974672.0, 17623415.0)}

# ---------- stock FIPS 204 HintBitUnpack / HintBitPack ----------
def stock_positions(sig):
    if len(sig) != SIGLEN:
        return None
    y = sig[HOFF:]
    pos = []; idx = 0
    for i in range(K):
        end = y[OMEGA + i]
        if end < idx or end > OMEGA:
            return None
        first = idx
        for j in range(idx, end):
            if j > first and y[j - 1] >= y[j]:
                return None
            pos.append(i * 256 + y[j])
        idx = end
    for j in range(idx, OMEGA):
        if y[j] != 0:
            return None
    return pos

def stock_hint(pos):
    y = bytearray(OMEGA + K); idx = 0
    for i in range(K):
        for p in pos:
            if p // 256 == i:
                if idx >= OMEGA:
                    return None
                y[idx] = p % 256; idx += 1
        y[OMEGA + i] = idx
    return bytes(y)

# ---------- trim row ----------
def trim_enc(sig):
    if stock_positions(sig) is None:
        return None
    y = sig[HOFF:]; n = y[OMEGA + K - 1]
    return sig[:HOFF] + bytes(y[OMEGA:OMEGA + K]) + bytes(y[:n])

def trim_dec(b):
    if len(b) < HOFF + K:
        return None
    ends = b[HOFF:HOFF + K]; n = ends[-1]
    if n > OMEGA or len(b) != HOFF + K + n:
        return None
    y = bytearray(OMEGA + K); y[:n] = b[HOFF + K:]; y[OMEGA:] = ends
    return b[:HOFF] + bytes(y)

# ---------- Elias-Fano row ----------
def ef_L(n):
    if n == 0:
        return 0
    L = 0
    while L < 10 and (n << (L + 1)) <= U:
        L += 1
    return L

def ef_enc_pos(pos):
    n = len(pos); L = ef_L(n); bits = []
    for p in pos:
        lo = p & ((1 << L) - 1)
        for k in range(L - 1, -1, -1):
            bits.append((lo >> k) & 1)
    prev = 0
    for p in pos:
        h = p >> L
        bits.extend([0] * (h - prev)); bits.append(1); prev = h
    while len(bits) % 8:
        bits.append(0)
    out = bytearray([n])
    for i in range(0, len(bits), 8):
        v = 0
        for b in bits[i:i + 8]:
            v = (v << 1) | b
        out.append(v)
    return bytes(out)

def ef_dec_pos(blob):
    if not blob:
        return None
    n = blob[0]
    if n > OMEGA:
        return None
    L = ef_L(n); bits = []
    for byte in blob[1:]:
        for k in range(7, -1, -1):
            bits.append((byte >> k) & 1)
    if len(bits) < n * L:
        return None
    lows = []; c = 0
    for _ in range(n):
        v = 0
        for _ in range(L):
            v = (v << 1) | bits[c]; c += 1
        lows.append(v)
    pos = []; h = 0
    for i in range(n):
        while True:
            if c >= len(bits):
                return None
            b = bits[c]; c += 1
            if b:
                break
            h += 1
        p = (h << L) | lows[i]
        if p >= U:
            return None
        pos.append(p)
    return pos

def ef_enc(sig):
    pos = stock_positions(sig)
    if pos is None:
        return None
    return sig[:HOFF] + ef_enc_pos(pos)

def ef_dec(b):
    if len(b) <= HOFF:
        return None
    pos = ef_dec_pos(b[HOFF:])
    if pos is None:
        return None
    h = stock_hint(pos)
    if h is None:
        return None
    return b[:HOFF] + h

def stock_dec(b):
    return b if len(b) == SIGLEN else None

ROWS = ('stock', 'trim', 'ef')
ENC = {'stock': lambda s: s if stock_positions(s) is not None else None, 'trim': trim_enc, 'ef': ef_enc}
DEC = {'stock': stock_dec, 'trim': trim_dec, 'ef': ef_dec}

def canon_decode(row, blob):
    d = DEC[row](blob)
    if d is None or len(d) != SIGLEN or stock_positions(d) is None:
        return None
    if ENC[row](d) != blob:
        return None
    return d

_V = None
def vfy(msg, sig, pk):
    global _V
    if _V is None:
        _V = oqs.Signature(ALG)
    try:
        return bool(_V.verify(msg, sig, pk))
    except Exception:
        return False

def bound_accept(row, blob, msg, pk):
    d = canon_decode(row, blob)
    return d is not None and vfy(msg, d, pk)

def unbound_accept(blob, msg, pk):
    for r in ROWS:
        d = DEC[r](blob)
        if d is not None and len(d) == SIGLEN and vfy(msg, d, pk):
            return True
    return False

def sweep(args):
    row, blob, msg, pk = args
    acc = 0; dec_ok = 0; n = 0
    for i in range(HOFF, len(blob)):
        orig = blob[i]
        for v in range(256):
            if v == orig:
                continue
            m = blob[:i] + bytes([v]) + blob[i + 1:]
            n += 1
            d = canon_decode(row, m)
            if d is None:
                continue
            dec_ok += 1
            if vfy(msg, d, pk):
                acc += 1
    return {'row': row, 'region_B': len(blob) - HOFF, 'mutants': n, 'canonical_decodes': dec_ok, 'accepted': acc}

# ---------- charge ----------
def unsafe(C, rnum, rden):
    return (BLOCK // C) * rnum * C_STOCK > BLOCK * rden

def min_charge(rnum, rden):
    C = C_STOCK
    while unsafe(C, rnum, rden):
        C += 1
    return C

def z3_unsafe(Clo, Chi, rnum, rden):
    s = z3.Solver(); C = z3.Int('C'); N = z3.Int('N')
    s.add(C >= Clo, C <= Chi, N >= 0, N * C <= BLOCK, (N + 1) * C > BLOCK,
          N * rnum * C_STOCK > BLOCK * rden)
    return str(s.check())

def main():
    NKEYS = 1024; NMAT = 64
    log('%d independent %s keys' % (NKEYS, ALG))
    keys = []
    for i in range(NKEYS):
        s = oqs.Signature(ALG)
        pk = s.generate_keypair()
        msg = hashlib.sha256(b'sitoshi-r6.28.4-payment-' + i.to_bytes(4, 'big')).digest()
        sig = s.sign(msg)
        keys.append((pk, msg, sig))
    assert all(len(k[0]) == PKLEN and len(k[2]) == SIGLEN for k in keys)

    log('round trip, honest verify, counts')
    roundtrip_fail = 0; honest_fail = 0; hint_n = []
    lens = {r: [] for r in ROWS}
    for pk, msg, sig in keys:
        pos = stock_positions(sig)
        hint_n.append(len(pos))
        if not vfy(msg, sig, pk):
            honest_fail += 1
        for r in ROWS:
            b = ENC[r](sig)
            lens[r].append(len(b))
            if canon_decode(r, b) != sig:
                roundtrip_fail += 1
    changed_rejects = sum(1 for pk, msg, sig in keys[:NMAT]
                          if not vfy(hashlib.sha256(msg).digest(), sig, pk))

    log('row x form matrix and unbound control on %d keys' % NMAT)
    matrix = {r: {f: 0 for f in ROWS} for r in ROWS}
    unbound_forms = []
    for pk, msg, sig in keys[:NMAT]:
        blobs = {f: ENC[f](sig) for f in ROWS}
        for r in ROWS:
            for f in ROWS:
                if bound_accept(r, blobs[f], msg, pk):
                    matrix[r][f] += 1
        distinct = set(blobs.values())
        unbound_forms.append(sum(1 for b in distinct if unbound_accept(b, msg, pk)))
    diag_ok = all(matrix[r][r] == NMAT for r in ROWS)
    offdiag = sum(matrix[r][f] for r in ROWS for f in ROWS if r != f)

    log('byte-exhaustive sweep over codec region: 4 ef + 4 trim blobs')
    jobs = [('ef', ef_enc(keys[i][2]), keys[i][1], keys[i][0]) for i in range(4)]
    jobs += [('trim', trim_enc(keys[i][2]), keys[i][1], keys[i][0]) for i in range(4, 8)]
    with Pool(8) as p:
        sweeps = p.map(sweep, jobs)
    sweep_acc = sum(s['accepted'] for s in sweeps)

    log('rho from Turn 1548 and charge derivation')
    rho = {}
    for n, (ts, tt, te) in T1548.items():
        rho[n] = {'trim': Fraction(int(2 * tt), int(2 * ts)), 'ef': Fraction(int(2 * te), int(2 * ts))}
    rho_max = {r: max(rho[n][r] for n in rho) for r in ('trim', 'ef')}
    charge = {'stock': C_STOCK}
    z3res = {'stock_at_3256': z3_unsafe(C_STOCK, C_STOCK, 1, 1)}
    z3exp = {'stock_at_3256': 'unsat'}
    for r in ('trim', 'ef'):
        fr = rho_max[r]
        C = min_charge(fr.numerator, fr.denominator)
        charge[r] = C
        z3res[r + '_at_charge'] = z3_unsafe(C, C, fr.numerator, fr.denominator)
        z3res[r + '_at_charge_minus_1'] = z3_unsafe(C - 1, C - 1, fr.numerator, fr.denominator)
        z3res[r + '_lemma_charge_to_8000'] = z3_unsafe(C, 8000, fr.numerator, fr.denominator)
        z3exp[r + '_at_charge'] = 'unsat'
        z3exp[r + '_at_charge_minus_1'] = 'sat'
        z3exp[r + '_lemma_charge_to_8000'] = 'unsat'
        z3res[r + '_at_3256'] = z3_unsafe(C_STOCK, C_STOCK, fr.numerator, fr.denominator)
        z3exp[r + '_at_3256'] = 'sat' if C > C_STOCK else 'unsat'
    z3_ok = z3res == z3exp

    def mean(a):
        return sum(a) / len(a)
    econ = {}
    for stat, fn in (('mean', mean), ('max', max)):
        e = {}
        for r in ROWS:
            sl = fn(lens[r])
            fu = PKLEN + 3 + sl + 3
            kr = sl + 3
            e[r] = {'sig_B': round(sl, 2), 'first_use_witness_B': round(fu, 2),
                    'first_use_charged_WU': round(max(fu, charge[r]), 2),
                    'key_ref_witness_B': round(kr, 2),
                    'key_ref_charged_WU': round(max(kr, charge[r]), 2)}
        for r in ('trim', 'ef'):
            e[r]['first_use_saving_WU'] = round(e['stock']['first_use_charged_WU'] - e[r]['first_use_charged_WU'], 2)
            e[r]['key_ref_penalty_WU'] = round(e[r]['key_ref_charged_WU'] - e['stock']['key_ref_charged_WU'], 2)
            s_fu = e[r]['first_use_saving_WU']; d_kr = e[r]['key_ref_penalty_WU']
            e[r]['breakeven_first_use_fraction'] = round(d_kr / (s_fu + d_kr), 4) if s_fu + d_kr > 0 else None
        econ[stat] = e

    hist = {}
    for n in hint_n:
        hist[n] = hist.get(n, 0) + 1
    checks = {
        'honest_verify_fail_0': honest_fail == 0,
        'roundtrip_fail_0': roundtrip_fail == 0,
        'changed_msg_rejected_all': changed_rejects == NMAT,
        'diagonal_full': diag_ok,
        'offdiagonal_0': offdiag == 0,
        'unbound_control_3_forms': all(u == 3 for u in unbound_forms),
        'sweep_accepted_0': sweep_acc == 0,
        'z3_ok': z3_ok,
        'hint_count_le_omega': max(hint_n) <= OMEGA,
        'ef_lt_trim_lt_stock_mean': mean(lens['ef']) < mean(lens['trim']) < SIGLEN,
    }
    status = 'PASS' if all(checks.values()) else 'FAIL'
    out = {
        'spec': 'SIT-BIP-0002 R6.28.4: R6.28.3 one-wire-form rule applied to ML-DSA-44 hint codecs; 0 consensus bytes; no codec row registered for v0.8; R6.28 frozen (loop 6/6)',
        'keys': NKEYS, 'matrix_keys': NMAT,
        'hint_count': {'min': min(hint_n), 'mean': round(mean(hint_n), 3), 'max': max(hint_n),
                       'hist': dict(sorted(hist.items()))},
        'mean_wire_B': {r: round(mean(lens[r]), 3) for r in ROWS},
        'max_wire_B': {r: max(lens[r]) for r in ROWS},
        'matrix_row_by_form': matrix,
        'unbound_forms_per_sig': sorted(set(unbound_forms)),
        'sweeps': sweeps,
        'rho_turn1548': {str(n): {r: round(float(v), 5) for r, v in d.items()} for n, d in rho.items()},
        'rho_max': {r: round(float(v), 5) for r, v in rho_max.items()},
        'charge_WU': charge,
        'z3': z3res, 'z3_expected': z3exp,
        'economics': econ,
        'register_codec_row_v08': {'trim': False, 'ef': False},
        'checks': checks,
        'scope': 'single x86 liboqs build; rho taken from Turn 1548 RunPod medians, not re-timed; byte sweep covers codec region only (prefix identical to stock, covered by R6.28.1); 1-byte substitutions only',
        'status': status,
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1))
    e = econ['mean']['ef']
    print('%s: R6.28.4 diagonal %s, offdiag %d, unbound forms %s, sweep accepts %d; charge trim %d ef %d WU; ef first-use saving %.2f WU, key-ref penalty %.2f WU, breakeven f=%s' % (
        status, diag_ok, offdiag, sorted(set(unbound_forms)), sweep_acc, charge['trim'], charge['ef'],
        e['first_use_saving_WU'], e['key_ref_penalty_WU'], e['breakeven_first_use_fraction']))
    sys.exit(0 if status == 'PASS' else 1)

if __name__ == '__main__':
    main()
