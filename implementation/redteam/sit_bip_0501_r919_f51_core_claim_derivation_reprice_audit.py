#!/usr/bin/env python3
# Red-Team SR1-F51 re-land: price SR-1H per-claim key derivation against the R9.17/R9.19 debit
# using Bitcoin Core's own libsecp256k1 path (bitcoind deriveaddresses on regtest).
#
# Turn 1807 failed only its own hard-coded threshold assertion (16.40 us expected, 15.47 us computed)
# and timed claims through OpenSSL from Python, which is not the backend Bitcoin Core uses.
# This version derives every threshold from the frozen constants (no hard-coded results),
# cross-checks exhaustive enumeration against a closed form and Z3, and times claim work inside bitcoind.
#
# Claim work (R9.3-3): per claimed coin the verifier derives a public BIP-32 child from the account
# key and applies the BIP-86 taptweak. In Core both steps are a secp256k1 tweak-add.
# Measurement: deriveaddresses over tr(KEY/0/*) and wsh(pk(KEY/0/*)) at two range sizes. Both run the
# same two BIP-32 steps and emit 62-character addresses, so (tr - wsh) per address isolates one
# taptweak (c_tweak). Differencing two range sizes cancels bitcoin-cli start-up and fixed RPC cost.
#   c_lb    = c_tweak                          (one point operation, strictly inside every claim)
#   c_est   = 2 * c_tweak                      (child step + taptweak)
#   c_cover = max(c_est, tr per-address cost)  (two BIP-32 steps + taptweak + encoding)
#
# Block model (R9.17 per-envelope charge): an envelope tx with n claims is charged D + 533 + 239 n WU.
# Claims enter only through (k envelopes, N total claims), so the integer search over k <= N <= nmax*k
# is exact for every per-envelope split. Receiver time per envelope is t_env (claims excluded, as in
# R9.13/R9.19 D(t)); each claim costs c. Remaining weight is filled at phi * P / B per WU
# (phi = 1.0 honest legacy; phi = 1.2 the R9.x lemma assumption; W1 variant uses 1.2 H* / P vs 1.2 H*).
import contextlib, json, shutil, socket, statistics, subprocess, sys, tempfile, time
from fractions import Fraction as F
from pathlib import Path
import z3

T0 = time.time()
fails = []


def need(cond, msg):
    if not cond:
        fails.append(msg)


B = 4000000
P = F('209.77')
HSTAR = F('218.32')
LIMIT_P = F(6, 5) * P
SKEL, PER, NMAX = 533, 239, 255
CARRIER_ALLOW = 6141
STD_N = (CARRIER_ALLOW - SKEL) // PER
need(STD_N == 23, 'carrier-class claim limit != 23')
PROFILES = {
    'r919_floor_D1280000': dict(D=1280000, t_meas=F('54.6217875'),
                                src='Turn 1811 streamed ChaCha12 column stage only (lower bound on the full receiver)'),
    'r917_aes_D480000': dict(D=480000, t_meas=F('27.7651'), src='R9.17 T_EST receiver estimate'),
}


def allowance(D):
    return F(D) * LIMIT_P / B


def ceil_frac(x):
    return -((-x.numerator) // x.denominator)


def c_star(D, t_env, phi, nmax, limit_ms, per=PER):
    best = None
    k = 1
    while k * (D + SKEL) + per * k <= B:
        nhi = min(nmax * k, (B - k * (D + SKEL)) // per)
        for N in range(k, nhi + 1):
            C = k * (D + SKEL) + per * N
            cs = (limit_ms - k * t_env - phi * F(B - C, B) * P) / N
            if best is None or cs < best[0]:
                best = (cs, k, N)
        k += 1
    return best


def q(x):
    x = F(x)
    return z3.Q(x.numerator, x.denominator)


def z3_break(D, t_env, c_ms, phi, nmax, limit_ms, per=PER):
    k, N = z3.Ints('k N')
    s = z3.Solver()
    C = k * (D + SKEL) + per * N
    s.add(k >= 1, N >= k, N <= nmax * k, C <= B)
    s.add(z3.ToReal(k) * q(t_env) + z3.ToReal(N) * q(c_ms)
          + q(phi) * (q(B) - z3.ToReal(C)) * q(P) / q(B) > q(limit_ms))
    r = s.check()
    w = None
    if r == z3.sat:
        m = s.model()
        w = dict(k=m[k].as_long(), N=m[N].as_long())
    return [str(r), w]


def cpu_model():
    try:
        for s in Path('/proc/cpuinfo').read_text().splitlines():
            if s.startswith('model name'):
                return s.partition(':')[2].strip()
    except OSError:
        pass
    return 'unknown'


@contextlib.contextmanager
def regtest():
    datadir = tempfile.mkdtemp(prefix='f51-core-')
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    opts = ['-regtest', '-datadir=' + datadir, '-rpcport=' + str(port)]
    log = tempfile.TemporaryFile()
    node = subprocess.Popen(['bitcoind'] + opts + ['-listen=0', '-connect=0', '-dnsseed=0', '-discover=0',
                            '-listenonion=0', '-server=1', '-printtoconsole=1'], stdout=log, stderr=log)

    def rpc(method, *args, wallet=False, wait=False):
        cmd = ['bitcoin-cli'] + opts + ['-rpcconnect=127.0.0.1']
        if wait:
            cmd += ['-rpcwait', '-rpcwaittimeout=60']
        if wallet:
            cmd.append('-rpcwallet=bench')
        cmd += [method] + [a if isinstance(a, str) else json.dumps(a) for a in args]
        res = subprocess.run(cmd, text=True, capture_output=True, timeout=120)
        if res.returncode:
            raise RuntimeError(method + ': ' + res.stderr.strip()[:400])
        raw = res.stdout.strip()
        return json.loads(raw) if raw[:1] in ('{', '[') else raw
    try:
        rpc('getblockchaininfo', wait=True)
        yield rpc
    finally:
        try:
            rpc('stop')
            node.wait(timeout=30)
        except Exception:
            node.kill()
            node.wait()
        log.close()
        shutil.rmtree(datadir, ignore_errors=True)


def measure_core(reps=9, n1=2000, n2=22000):
    if not shutil.which('bitcoind') or not shutil.which('bitcoin-cli'):
        need(False, 'bitcoind / bitcoin-cli not on PATH')
        return None
    with regtest() as rpc:
        rpc('createwallet', 'bench')
        descs = rpc('listdescriptors', wallet=True)['descriptors']
        tr_desc = next(d['desc'] for d in descs
                       if d['desc'].startswith('tr(') and '/0/*' in d['desc'] and not d.get('internal'))
        key = tr_desc.split('#')[0][3:-1]
        d_tr = rpc('getdescriptorinfo', 'tr(' + key + ')')['descriptor']
        d_wsh = rpc('getdescriptorinfo', 'wsh(pk(' + key + '))')['descriptor']
        a0 = rpc('getnewaddress', '', 'bech32m', wallet=True)
        head_tr = rpc('deriveaddresses', d_tr, [0, 3])
        head_wsh = rpc('deriveaddresses', d_wsh, [0, 3])
        need(head_tr[0] == a0, 'deriveaddresses tr index 0 != wallet first bech32m address')
        need(len(set(len(a) for a in head_tr + head_wsh)) == 1, 'tr and wsh(pk) address lengths differ')
        need(len(set(head_tr) & set(head_wsh)) == 0, 'tr and wsh(pk) produced identical addresses')

        def timed(desc, n):
            t = time.perf_counter()
            out = rpc('deriveaddresses', desc, [0, n - 1])
            el = time.perf_counter() - t
            need(len(out) == n, 'deriveaddresses returned %d of %d' % (len(out), n))
            return el
        timed(d_tr, n1)
        timed(d_wsh, n1)
        rows = []
        dn = n2 - n1
        for r in range(reps):
            order = [(d_tr, 'tr'), (d_wsh, 'wsh')] if r % 2 == 0 else [(d_wsh, 'wsh'), (d_tr, 'tr')]
            t = {}
            for desc, name in order:
                t[name + '1'] = timed(desc, n1)
                t[name + '2'] = timed(desc, n2)
            tr_us = (t['tr2'] - t['tr1']) / dn * 1e6
            wsh_us = (t['wsh2'] - t['wsh1']) / dn * 1e6
            rows.append(dict(tr_us=round(tr_us, 4), wsh_us=round(wsh_us, 4), tweak_us=round(tr_us - wsh_us, 4)))
        sub = rpc('getnetworkinfo')['subversion']
    med = lambda k: statistics.median(row[k] for row in rows)
    res = dict(bitcoind=sub, cpu=cpu_model(), range_sizes=[n1, n2], reps=reps, rows=rows,
               median_tr_address_us=round(med('tr_us'), 4), median_wsh_address_us=round(med('wsh_us'), 4),
               median_tweak_us=round(med('tweak_us'), 4),
               positive_tweak_reps=sum(1 for row in rows if row['tweak_us'] > 0))
    need(res['median_tweak_us'] > 0, 'median tr - wsh(pk) difference not positive; measurement unusable')
    return res


def us_to_ms(us):
    return F(str(round(us, 4))) / 1000


def us(x):
    return round(float(x * 1000), 4)


core = measure_core()
if core is None or fails:
    print(json.dumps(dict(status='FAIL', fails=fails, core=core), indent=1))
    sys.exit(1)

c_lb_ms = us_to_ms(core['median_tweak_us'])
c_est_ms = 2 * c_lb_ms
c_cover_ms = max(c_est_ms, us_to_ms(core['median_tr_address_us']))

# 1. Closed-form cross-check at the G4/R9.19 ceiling with phi = 1.2 against 1.2 P.
closed = {}
for name, prof in PROFILES.items():
    D = prof['D']
    for nm in (NMAX, STD_N):
        cs = c_star(D, allowance(D), F(6, 5), nm, LIMIT_P)[0]
        cf = LIMIT_P / B * (PER + F(SKEL, nm))
        need(cs == cf, '%s n<=%d enumeration %s != closed form %s' % (name, nm, cs, cf))
        closed['%s|n<=%d' % (name, nm)] = us(cf)

# 2. Full grid of break thresholds.
grid = {}
for name, prof in PROFILES.items():
    D = prof['D']
    for tname, t in (('ceiling', allowance(D)), ('measured_stage', prof['t_meas'])):
        for nname, nm in (('consensus255', NMAX), ('standard23', STD_N)):
            for pname, ph, lim in (('phi1.0_vs_1.2P', F(1), LIMIT_P), ('phi1.2_vs_1.2P', F(6, 5), LIMIT_P),
                                   ('w1_vs_1.2Hstar', F(6, 5) * HSTAR / P, F(6, 5) * HSTAR)):
                cs, k, N = c_star(D, t, ph, nm, lim)
                grid['%s|%s|%s|%s' % (name, tname, nname, pname)] = dict(
                    c_star_us=us(cs), k=k, N=N, breaks_at_lb=bool(c_lb_ms > cs), breaks_at_est=bool(c_est_ms > cs))

# 3. Primary target: R9.19 floor D = 1,280,000 WU at the receiver time that D(t) accepts.
D1 = 1280000
A1 = allowance(D1)
prim = c_star(D1, A1, F(6, 5), NMAX, LIMIT_P)
z_est = z3_break(D1, A1, c_est_ms, F(6, 5), NMAX, LIMIT_P)
z_lb = z3_break(D1, A1, c_lb_ms, F(6, 5), NMAX, LIMIT_P)
need(z_est[0] == ('sat' if c_est_ms > prim[0] else 'unsat'), 'z3 (c_est) disagrees with enumeration')
need(z_lb[0] == ('sat' if c_lb_ms > prim[0] else 'unsat'), 'z3 (c_lb) disagrees with enumeration')
std = c_star(D1, A1, F(6, 5), STD_N, LIMIT_P)
meas = c_star(D1, PROFILES['r919_floor_D1280000']['t_meas'], F(1), NMAX, LIMIT_P)

# 4. Counter-fix: per-claim surcharge U priced from the measured cover cost.
U = max(0, ceil_frac(c_cover_ms * B / LIMIT_P) - PER)
z_fix = z3_break(D1, A1, c_cover_ms, F(6, 5), NMAX, LIMIT_P, per=PER + U)
z_fix480 = z3_break(480000, allowance(480000), c_cover_ms, F(6, 5), NMAX, LIMIT_P, per=PER + U)
z_fix_w1 = z3_break(D1, A1, c_cover_ms, F(6, 5) * HSTAR / P, NMAX, F(6, 5) * HSTAR, per=PER + U)
need(z_fix[0] == 'unsat', 'surcharge U does not close D=1,280,000 at the ceiling')
need(z_fix480[0] == 'unsat', 'surcharge U does not close D=480,000 at the ceiling')
need(z_fix_w1[0] == 'unsat', 'surcharge U does not close the W1 1.2 H* variant')
cs_fix = c_star(D1, A1, F(6, 5), NMAX, LIMIT_P, per=PER + U)[0]
need(cs_fix >= c_cover_ms, 'post-fix threshold below the cover cost')
proofs_U = {str(n): B // (D1 + SKEL + (PER + U) * n) for n in (1, STD_N, NMAX)}
proofs_0 = {str(n): B // (D1 + SKEL + PER * n) for n in (1, STD_N, NMAX)}

if c_lb_ms > prim[0]:
    verdict = ('F51 CONFIRMED on the Core backend: one taptweak alone (%.3f us) exceeds the %.3f us break threshold at the R9.19 ceiling; '
               'claims are under-priced by R9.17 + R9.19 D(t).' % (core['median_tweak_us'], us(prim[0])))
elif c_est_ms > prim[0]:
    verdict = ('F51 OPEN on the Core backend: child step + taptweak (%.3f us estimate) exceeds the %.3f us break threshold at the R9.19 ceiling; '
               'the one-operation lower bound (%.3f us) does not.' % (us(c_est_ms), us(prim[0]), core['median_tweak_us']))
else:
    verdict = ('F51 NOT REPRODUCED on this host: Core claim estimate %.3f us is below the %.3f us ceiling threshold; '
               'consumer-CPU shards still required.' % (us(c_est_ms), us(prim[0])))

out = dict(
    finding='SR1-F51 re-land (Turn 1807 reverted on a self-check bug)',
    target='SIT-BIP-0501 R9.17 per-envelope charge with R9.19 D floor 1,280,000 WU; each claim pays only its raw 239 WU and D(t) times the envelope without claims',
    core_measurement=core,
    claim_cost_us=dict(lb_one_tweak=us(c_lb_ms), est_child_plus_tweak=us(c_est_ms), cover=us(c_cover_ms)),
    closed_form_thresholds_us=closed,
    primary=dict(D=D1, allowance_ms=round(float(A1), 5), c_star_us=us(prim[0]), k=prim[1], N=prim[2],
                 standard23_c_star_us=us(std[0]), measured_stage_phi1_c_star_us=us(meas[0]),
                 z3_at_est=z_est, z3_at_lb=z_lb,
                 breaks_at_lb=bool(c_lb_ms > prim[0]), breaks_at_est=bool(c_est_ms > prim[0]),
                 standard23_breaks_at_est=bool(c_est_ms > std[0]), measured_stage_breaks_at_est=bool(c_est_ms > meas[0])),
    grid=grid,
    counter_fix=dict(rule='W_charged = W_tx + p*(max(E, D) - E) + U*N_claims, U = ceil(c_cover*B/(1.2P)) - 239',
                     U_wu=U, c_cover_us=us(c_cover_ms), post_fix_c_star_us=us(cs_fix),
                     z3_D1280000=z_fix, z3_D480000=z_fix480, z3_w1_hstar=z_fix_w1,
                     proofs_per_block_with_U=proofs_U, proofs_per_block_without_U=proofs_0,
                     alternative='Make the Turn 1813 credit-0 claim-count panel normative: D must come from full-receiver time with all n claims inside the timed region, for every n in 1..255'),
    f51_open=bool(c_est_ms > prim[0]),
    verdict=verdict,
    scope='Claim cost timed inside bitcoind (Core libsecp256k1) via deriveaddresses differencing on one server host; RPC/encoding overhead cancels between tr and wsh(pk) of equal address length. Block model is the R9.17 attacker-favourable layout (one 533 WU skeleton per envelope tx). No consumer-hardware data. The debit and U are block space paid to miners, not a burn. v0.9 unaffected.',
    status='PASS' if not fails else 'FAIL',
    fails=fails,
    runtime_s=round(time.time() - T0, 2),
)
print(json.dumps(out, indent=1))
if fails:
    print('FAIL: ' + '; '.join(fails))
    sys.exit(1)
print('PASS: ' + verdict + ' | U=%d WU | z3 fix %s/%s/%s' % (U, z_fix[0], z_fix480[0], z_fix_w1[0]))
