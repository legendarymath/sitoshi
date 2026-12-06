#!/usr/bin/env python3
'''Red-Team 0304-R659-F5: was FE-1's frozen 1,602 WU price measured on the binary Bitcoin Core actually ships?

R6.5.9 froze C_FE = 1,602 WU on x86 using a binding cost of 34.975 ns (Turn 1986) against U_mix(1,602) = 251.21 ns.
Every timed build behind that number (T1981, R6.5.8) was plain gcc -O2/-O3 -fPIC. T1981 tried clang -O2, but clang was
not installed on the pod, so no clang build was ever conformance-tested or timed. Two gaps follow:
  G1 Core hardening. Bitcoin Core enables hardening by default: -fstack-protector-all, -fstack-clash-protection,
     -fcf-protection=full and _FORTIFY_SOURCE. fe1r_decode_acc puts an 8,208-byte array on the stack, so every FE-1
     check (up to 2,496 per block at 1,602 WU) pays a canary check and stack page probes that were not priced.
  G2 Clang. Core's macOS release binaries are built with clang. Clang codegen of the kernel was never checked.
Test: build the R6.5.8 reference kernel (source taken verbatim from the draft module) as gcc -O2 (the priced build),
gcc -O2/-O3 with Core's hardening flags, and clang -O2 plain/hardened (system clang, else the clang bundled in the
ziglang PyPI wheel). Each build must (a) define no writable static/TLS object, (b) match the Python unpack_signed oracle
on the R6.5.7 corpus, and (c) is timed against the priced build on one pinned core over two pools of 256 distinct valid
operands (geometric and maximum-length), 21 paired rounds with alternating order. Excess = max(0, 2 x median paired
slowdown), the R6.5.8-e rule. U = 34.975 ns + worst excess, priced with R6.5.6's integer Z3 over full 4M-WU blocks.
Pre-registered outcomes against R6.5.9-d: lint or conformance failure -> trigger (iii); U > 251.21 ns -> trigger (i)
with the room-rule price; otherwise the freeze holds for every build tested. 0 consensus bytes.
'''
import ctypes as ct
import hashlib
import importlib.util
import json
import math
import os
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as F
from pathlib import Path

import z3

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
DR = ROOT / 'specs' / 'drafts'
FE1P = DR / 'sit_bip_0304_falcon_evaluation_committed_key.py'
R656P = DR / 'sit_bip_0304_r6_5_6_mixed_block_freeze.py'
R657P = DR / 'sit_bip_0304_r6_5_7_constant_flow_s1_stage.py'
R658P = DR / 'sit_bip_0304_r6_5_8_reentrant_s1_decoder.py'
R659P = DR / 'sit_bip_0304_r6_5_9_fe1_x86_freeze.py'
BLOCK = 4000000
C_FE = 1602
BIND_FROZEN_NS = 34.975
U_MIX_NS = 251.21
SEED = 0x6559
ROUNDS = 21
PASSES = 4
POOL = 256
BASE = 'gcc-O2-priced'
HARDEN = ['-fstack-protector-all', '-fstack-clash-protection', '-fcf-protection=full', '-U_FORTIFY_SOURCE',
          '-D_FORTIFY_SOURCE=3']
WRITABLE = ('.data', '.bss', '.tdata', '.tbss', '*COM*')
STREAM_SRC = '''
long long r659_stream(const uint8_t *buf, const size_t *off, const size_t *len, int count, int bound, int q, int n,
                      int passes) {
    long long s = 0;
    for (int p = 0; p < passes; p++)
        for (int i = 0; i < count; i++) {
            const uint8_t * volatile opv = buf + off[i];
            s += fe1r_decode_acc(opv, len[i], bound, q, n, 0);
        }
    return s;
}
'''


def log(m):
    print('[rt-r659-f5 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


def require(c, m):
    if not c:
        print('FAIL: ' + m)
        sys.exit(1)


def sha_file(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def load(name, path):
    require(Path(path).exists(), 'missing %s' % path)
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def zig_env(tmp, extra_path=None):
    env = dict(os.environ)
    env['ZIG_GLOBAL_CACHE_DIR'] = os.path.join(tmp, 'zigcache_g')
    env['ZIG_LOCAL_CACHE_DIR'] = os.path.join(tmp, 'zigcache_l')
    if extra_path:
        env['PYTHONPATH'] = extra_path + os.pathsep + env.get('PYTHONPATH', '')
    return env


def find_clang(tmp):
    for c in ['clang'] + ['clang-%d' % v for v in range(21, 10, -1)]:
        p = shutil.which(c)
        if p:
            return {'cmd': [p], 'env': None, 'source': c}
    try:
        import ziglang  # noqa: F401
        return {'cmd': [sys.executable, '-m', 'ziglang', 'cc'], 'env': zig_env(tmp), 'source': 'ziglang (installed)'}
    except Exception:
        pass
    tgt = os.path.join(tmp, 'zigpkg')
    try:
        p = subprocess.run([sys.executable, '-m', 'pip', 'install', '--quiet', '--disable-pip-version-check',
                            '--target', tgt, 'ziglang'], capture_output=True, text=True, timeout=150)
    except Exception as e:
        return {'error': 'pip: ' + repr(e)[:300]}
    if p.returncode != 0:
        return {'error': 'pip rc %d: %s' % (p.returncode, p.stderr[-300:])}
    return {'cmd': [sys.executable, '-m', 'ziglang', 'cc'], 'env': zig_env(tmp, tgt), 'source': 'ziglang (pip --target)'}


def cc_version(cmd, env):
    try:
        p = subprocess.run(cmd + ['--version'], capture_output=True, text=True, env=env, timeout=120)
    except Exception as e:
        return repr(e)[:160]
    lines = (p.stdout or p.stderr or '').strip().splitlines()
    return lines[0][:160] if lines else 'rc %d' % p.returncode


def build(tmp, tag, cmd, flags, env, text):
    src = Path(tmp) / (tag + '.c')
    so = Path(tmp) / (tag + '.so')
    obj = Path(tmp) / (tag + '.o')
    src.write_text(text)
    try:
        p = subprocess.run(cmd + flags + ['-std=gnu99', '-fPIC', '-shared', str(src), '-o', str(so)],
                           capture_output=True, text=True, env=env, timeout=300)
        if p.returncode != 0:
            return None, p.stderr[-400:]
        q = subprocess.run(cmd + flags + ['-std=gnu99', '-fPIC', '-c', str(src), '-o', str(obj)],
                           capture_output=True, text=True, env=env, timeout=300)
        if q.returncode != 0:
            return None, 'object: ' + q.stderr[-400:]
    except Exception as e:
        return None, repr(e)[:400]
    return {'so': so, 'obj': obj}, ''


def lint(obj):
    d = subprocess.run(['objdump', '-t', str(obj)], capture_output=True, text=True)
    require(d.returncode == 0, 'objdump -t failed: ' + d.stderr[-200:])
    bad = []
    for line in d.stdout.splitlines():
        toks = line.split()
        if 'O' not in toks:
            continue
        i = toks.index('O')
        if i + 1 >= len(toks):
            continue
        sec = toks[i + 1]
        if any(sec == w or sec.startswith(w + '.') for w in WRITABLE):
            bad.append({'symbol': toks[-1], 'section': sec})
    return bad


def kernel_disasm(so):
    d = subprocess.run(['objdump', '-d', '--no-show-raw-insn', str(so)], capture_output=True, text=True)
    if d.returncode != 0:
        return {'error': d.stderr[-200:]}
    body, on = [], False
    for ln in d.stdout.splitlines():
        if ln.endswith('<fe1r_decode_acc>:'):
            on = True
            continue
        if on:
            if not ln.strip():
                break
            body.append(ln)
    b = ' '.join(body)
    return {'kernel_insns': len(body), 'stack_chk_fail': b.count('__stack_chk_fail'), 'fs_canary': b.count('%fs:0x28'),
            'endbr64': b.count('endbr64'), 'memcpy_chk': b.count('__memcpy_chk'), 'memset_chk': b.count('__memset_chk'),
            'stack_probe_stores': sum(1 for x in body if '$0x0,(%rsp)' in x)}


def main():
    rng = random.Random(SEED)
    fe = load('fe1_r659f5', FE1P)
    r656 = load('r656_r659f5', R656P)
    r657 = load('r657_r659f5', R657P)
    r658 = load('r658_r659f5', R658P)
    require((fe.N, fe.Q, fe.S1_BOUND, fe.OP_TAG) == (512, 12289, 6144, 0xd1), 'FE-1 constants moved')
    require(r656.C_FE == C_FE and r658.C_FE == C_FE, 'C_FE moved')
    t659 = R659P.read_text()
    require('ARCHIVE_BIND_NS = 34.975' in t659 and 'C_FE = 1602' in t659, 'R6.5.9 frozen constants moved')
    require('uint8_t fb[8192 + 16];' in r658.MY_SRC, 'R6.5.8 reference kernel changed')
    n, q, bound = fe.N, fe.Q, fe.S1_BOUND
    anch = F(r656.ANCHOR)
    u1602 = r656.u_mix(C_FE)
    u_ns = float(u1602 * anch)
    require(abs(u_ns - U_MIX_NS) < 0.01, 'U_mix(1602) moved: %.3f' % u_ns)
    text = r658.HDR + r658.MY_SRC + STREAM_SRC
    kernel_sha = hashlib.sha256(r658.MY_SRC.encode()).hexdigest()
    I, S, C, LL = ct.c_int, ct.c_size_t, ct.c_char_p, ct.c_longlong

    pools = {}
    for kind in ('geo', 'max'):
        ops, seen = [], set()
        while len(ops) < POOL:
            op = bytes([fe.OP_TAG]) + fe.encode_signed(r658.gen_vec(rng, n, bound, kind))
            if op not in seen:
                seen.add(op)
                ops.append(op)
        offs, o = [], 0
        for x in ops:
            offs.append(o)
            o += len(x)
        pools[kind] = {'ops': ops, 'blob': b''.join(ops), 'off': (S * POOL)(*offs),
                       'len': (S * POOL)(*[len(x) for x in ops]),
                       'min_len': min(len(x) for x in ops), 'max_len': max(len(x) for x in ops)}
    log('pools: ' + ', '.join('%s %d-%d B' % (k, v['min_len'], v['max_len']) for k, v in pools.items()))

    orig_aff = os.sched_getaffinity(0)
    with tempfile.TemporaryDirectory() as tmp:
        plan = [(BASE, ['gcc'], ['-O2'], None),
                ('gcc-O2-core-hardened', ['gcc'], ['-O2'] + HARDEN, None),
                ('gcc-O3-core-hardened', ['gcc'], ['-O3'] + HARDEN, None)]
        clang = find_clang(tmp)
        clang_info = {k: v for k, v in clang.items() if k != 'env'}
        log('clang: %s' % clang_info)
        if 'cmd' in clang:
            plan += [('clang-O2', clang['cmd'], ['-O2'], clang['env']),
                     ('clang-O2-core-hardened', clang['cmd'], ['-O2'] + HARDEN, clang['env'])]
        builds, failed = {}, {}
        for tag, cmd, flags, env in plan:
            res, err = build(tmp, tag, cmd, flags, env, text)
            dropped = []
            if res is None and len(flags) > 1:
                for fl in ('-D_FORTIFY_SOURCE=3', '-fcf-protection=full', '-fstack-clash-protection'):
                    if res is None and fl in flags:
                        flags = [x for x in flags if x != fl]
                        dropped.append(fl)
                        res, err = build(tmp, tag, cmd, flags, env, text)
            if res is None:
                failed[tag] = err
                log('build %s FAILED: %s' % (tag, err[-200:]))
                continue
            res.update({'flags': flags, 'dropped': dropped, 'cc': cc_version(cmd, env)})
            builds[tag] = res
        require(BASE in builds, 'priced gcc -O2 build failed: %s' % failed.get(BASE))
        require('gcc-O2-core-hardened' in builds, 'gcc hardened build failed: %s' % failed.get('gcc-O2-core-hardened'))
        clang_tested = any(t.startswith('clang') for t in builds)

        libs, per = {}, {}
        for tag, b in builds.items():
            lib = ct.CDLL(str(b['so']))
            lib.fe1r_decode_acc.argtypes = [C, S, I, I, I, ct.POINTER(LL)]
            lib.fe1r_decode_acc.restype = I
            lib.r659_stream.argtypes = [C, ct.POINTER(S), ct.POINTER(S), I, I, I, I, I]
            lib.r659_stream.restype = LL
            libs[tag] = lib

            def kdec(x, lib=lib):
                a = LL(0)
                r = lib.fe1r_decode_acc(x, len(x), bound, q, n, ct.byref(a))
                return r, a.value
            stats, mism = r657.conformance(fe, kdec, random.Random(SEED))
            ev = kernel_disasm(b['so'])
            per[tag] = {'cc': b['cc'], 'flags': b['flags'], 'dropped_flags': b['dropped'], 'lint_writable': lint(b['obj']),
                        'conformance': stats, 'conformance_mismatch_sample': str(mism)[:300] if stats.get('mismatch') else '',
                        'kernel_disasm': ev}
            log('%s | %s | lint %d | conformance %s | disasm %s' % (tag, b['cc'][:60], len(per[tag]['lint_writable']),
                                                                  stats, ev))
        ev_h = per['gcc-O2-core-hardened']['kernel_disasm']
        require(ev_h.get('stack_chk_fail', 0) > 0 or ev_h.get('fs_canary', 0) > 0,
                'gcc hardened build carries no stack protector; flags not applied: %s' % ev_h)

        base = libs[BASE]
        for kind, pl in pools.items():
            n1s = [base.fe1r_decode_acc(x, len(x), bound, q, n, None) for x in pl['ops']]
            require(min(n1s) > 0, 'timing operand rejected in %s pool' % kind)
            pl['sum'] = sum(n1s)
            for tag, lib in libs.items():
                same = all(lib.fe1r_decode_acc(x, len(x), bound, q, n, None) == r for x, r in zip(pl['ops'], n1s))
                require(same, 'cross-build n1 mismatch %s %s' % (tag, kind))

        core = max(orig_aff)
        os.sched_setaffinity(0, {core})
        timing = {}
        try:
            def tp(lib, pl):
                t = time.thread_time_ns()
                s = lib.r659_stream(pl['blob'], pl['off'], pl['len'], POOL, bound, q, n, PASSES)
                el = time.thread_time_ns() - t
                require(s == PASSES * pl['sum'] and el > 0, 'timing stream sum mismatch')
                return el / (PASSES * POOL)
            for tag, lib in libs.items():
                if tag == BASE:
                    continue
                row = {}
                for kind, pl in pools.items():
                    tp(lib, pl)
                    tp(base, pl)
                    tc, tb = [], []
                    for r in range(ROUNDS):
                        if r % 2 == 0:
                            tc.append(tp(lib, pl))
                            tb.append(tp(base, pl))
                        else:
                            tb.append(tp(base, pl))
                            tc.append(tp(lib, pl))
                    d = [a - b for a, b in zip(tc, tb)]
                    md = statistics.median(d)
                    row[kind] = {'build_median_ns': round(statistics.median(tc), 2),
                                 'priced_median_ns': round(statistics.median(tb), 2),
                                 'paired_diff_median_ns': round(md, 3),
                                 'rounds_build_slower': sum(1 for x in d if x > 0),
                                 'excess_ns': round(max(0.0, 2 * md), 3)}
                timing[tag] = row
                log('timed %s vs %s: %s' % (tag, BASE, ' | '.join('%s %+.2f ns (excess %.2f)' % (
                    k, v['paired_diff_median_ns'], v['excess_ns']) for k, v in row.items())))
        finally:
            os.sched_setaffinity(0, orig_aff)

    exc = {'%s/%s' % (t, k): timing[t][k]['excess_ns'] for t in timing for k in timing[t]}
    worst_key = max(exc, key=exc.get)
    worst = exc[worst_key]
    U_ns = BIND_FROZEN_NS + worst
    U = F(str(round(U_ns, 3))) / anch
    c_req = max(r656.ceil_frac((r656.STAR + U) / r656.ALPHA_PUB), C_FE)
    zr = {'at_1602': r656.z3_exceeds(C_FE, U, BLOCK)[0], 'at_c_req': r656.z3_exceeds(c_req, U, BLOCK)[0]}
    require(zr['at_c_req'] == 'unsat', 'z3 overrun at C_req %s' % zr)
    require(zr['at_1602'] == ('unsat' if U <= u1602 else 'sat'), 'z3 disagrees with u_mix %s' % zr)
    bind_ps, budget_ps = 34975, int(round(U_MIX_NS * 1000))
    exc_ps = int(math.ceil(worst * 1000 - 1e-9))
    sv = z3.Solver()
    e = z3.Int('e')
    sv.add(e == exc_ps, bind_ps + e > budget_ps)
    zr['ps_headroom_overrun'] = str(sv.check())
    zr['excess_ps'] = exc_ps
    zr['s_max_excess_ps'] = budget_ps - bind_ps

    nonconf = [t for t in per if per[t]['lint_writable'] or per[t]['conformance'].get('mismatch', 0) != 0]
    if nonconf:
        verdict = 'TRIGGER_R659D_III_NONCONFORMING_' + '_'.join(t.upper().replace('-', '_') for t in nonconf)
    elif U > u1602:
        verdict = 'TRIGGER_R659D_I_REPRICE_%d' % c_req
    else:
        verdict = 'FREEZE_1602_HOLDS_CORE_HARDENED' + ('_AND_CLANG' if clang_tested else '_CLANG_UNTESTED')
    runtime = time.monotonic() - T0
    report = {
        'audit': 'Red-Team 0304-R659-F5: FE-1 1,602 WU vs Core-hardened and clang builds; 0 consensus bytes',
        'source_sha256': sha_file(__file__), 'r6_5_8_sha256': sha_file(R658P), 'r6_5_9_sha256': sha_file(R659P),
        'reference_kernel_sha256': kernel_sha,
        'clang': clang_info, 'clang_tested': clang_tested, 'build_failures': failed,
        'builds': per, 'pools': {k: {'operands': POOL, 'min_len': v['min_len'], 'max_len': v['max_len']}
                                 for k, v in pools.items()},
        'timing_vs_priced': timing, 'rounds': ROUNDS, 'passes': PASSES, 'core': core,
        'worst_excess': {'cell': worst_key, 'ns': worst},
        'bind_frozen_ns': BIND_FROZEN_NS, 'u_bind_ns': round(U_ns, 3), 'u_mix_1602_ns': round(u_ns, 3),
        'c_required_wu': c_req, 'z3': zr, 'z3_version': z3.get_version_string(),
        'verdict': verdict,
        'scope': ('One x86 host, one pinned core, warm pools. Hardening flags follow Core defaults; linker-only flags '
                  '(relro, now, pie) do not affect the kernel. ARM64/RISC-V remain with bounty T-FE1-PORT-01. '
                  'MSVC is not tested; Core Windows releases use mingw-w64 gcc.'),
        'status': 'PASS', 'runtime_s': round(runtime, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: 0304-R659-F5 | builds %s | clang %s | worst excess %s %.2f ns | U %.3f vs U_mix %.2f | C_req %d | %s | %.1f s' % (
        ','.join(per), 'tested' if clang_tested else 'untested', worst_key, worst, U_ns, u_ns, c_req, verdict, runtime))


if __name__ == '__main__':
    main()
