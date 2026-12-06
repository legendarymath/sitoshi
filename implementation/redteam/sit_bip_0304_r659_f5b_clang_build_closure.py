#!/usr/bin/env python3
'''Red-Team 0304-R659-F5b: close the clang gap that T1992 (0304-R659-F5) left open.

T1992 timed FE-1's frozen R6.5.8 kernel (fe1r_decode_acc) under Bitcoin Core's gcc hardening flags. The worst excess was
+0.72 ns (gcc -O3 hardened), U = 35.698 ns against U_mix(1,602) = 251.21 ns, so the gcc builds hold. Clang was NOT tested,
because the venv has no pip and F5's only fallback was "python -m pip install ziglang". Core builds its macOS release
binaries with clang. The kernel costs ~2,910 ns per operand, so a 2x median clang slowdown above 215.5 ns (a ~3.7% median
codegen gap) would fire R6.5.9 trigger (i).

F5b runs T1992's audit byte for byte. The only change is a broader clang search:
  1. clang / clang-N on PATH, /usr/lib/llvm-*/bin/clang
  2. ziglang importable by the venv or system python (zig cc is clang)
  3. system python3 -m pip install --target ziglang
  4. direct PyPI download of the ziglang manylinux x86_64 wheel, checked against PyPI's published sha256
  5. apt-get install clang (root only, last resort)
Each candidate must compile a probe shared object and report itself as clang. The verdict, timing rule (excess =
max(0, 2 x median paired slowdown)), integer Z3 pricing and trigger mapping are unchanged from F5.
This file exits 1 if clang is still untested, so the gap cannot be recorded as closed without a clang build.
'''
import contextlib
import glob
import hashlib
import importlib.util
import io
import json
import os
import shutil
import stat
import subprocess
import sys
import time
import urllib.request
import zipfile
from pathlib import Path

T0 = time.monotonic()
HERE = Path(__file__).resolve().parent
F5P = HERE / 'sit_bip_0304_r659_f5_core_hardened_clang_build_audit.py'
ATTEMPTS = []
T1992_U_NS = 35.698
U_MIX_NS = 251.21
BIND_NS = 34.975


def log(m):
    print('[rt-r659-f5b %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


def fail(m):
    print(json.dumps({'clang_attempts': ATTEMPTS}, indent=1))
    print('FAIL: ' + m)
    sys.exit(1)


def sha_file(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def load_f5():
    if not F5P.exists():
        fail('missing ' + str(F5P))
    spec = importlib.util.spec_from_file_location('r659f5_base', str(F5P))
    mod = importlib.util.module_from_spec(spec)
    sys.modules['r659f5_base'] = mod
    spec.loader.exec_module(mod)
    return mod


def works(cmd, env, tmp):
    src = os.path.join(tmp, 'f5b_probe.c')
    so = os.path.join(tmp, 'f5b_probe.so')
    with open(src, 'w') as f:
        f.write('int f5b_probe(int x){return x+1;}' + chr(10))
    try:
        p = subprocess.run(cmd + ['-O2', '-fPIC', '-shared', src, '-o', so], capture_output=True, text=True,
                           env=env, timeout=400)
    except Exception as e:
        return 'exc ' + repr(e)[:200]
    if p.returncode != 0:
        return 'rc %d %s' % (p.returncode, p.stderr[-200:])
    try:
        v = subprocess.run(cmd + ['--version'], capture_output=True, text=True, env=env, timeout=120)
    except Exception as e:
        return 'version exc ' + repr(e)[:200]
    txt = (v.stdout + v.stderr)
    if 'clang' not in txt.lower():
        return 'not clang: ' + txt[:120]
    return ''


def try_cand(name, cmd, env, tmp):
    r = works(cmd, env, tmp)
    ATTEMPTS.append({'source': name, 'result': r or 'ok'})
    log('clang candidate %s: %s' % (name, r or 'ok'))
    if not r:
        return {'cmd': cmd, 'env': env, 'source': name}
    return None


def pypi_wheel(tmp):
    with urllib.request.urlopen('https://pypi.org/pypi/ziglang/json', timeout=60) as r:
        meta = json.load(r)
    files = [u for u in meta['urls'] if u['filename'].endswith('.whl') and 'manylinux' in u['filename']
             and 'x86_64' in u['filename']]
    if not files:
        raise RuntimeError('no manylinux x86_64 wheel for ziglang %s' % meta['info']['version'])
    w = files[0]
    dst = os.path.join(tmp, w['filename'])
    h = hashlib.sha256()
    with urllib.request.urlopen(w['url'], timeout=600) as r, open(dst, 'wb') as f:
        while True:
            b = r.read(1 << 20)
            if not b:
                break
            h.update(b)
            f.write(b)
    if h.hexdigest() != w['digests']['sha256']:
        raise RuntimeError('wheel sha256 mismatch')
    tgt = os.path.join(tmp, 'zigwheel')
    with zipfile.ZipFile(dst) as z:
        z.extractall(tgt)
    zb = os.path.join(tgt, 'ziglang', 'zig')
    os.chmod(zb, os.stat(zb).st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    return zb, meta['info']['version'], w['filename'], h.hexdigest()


def find_clang_ext(tmp, f5):
    seen = set()
    paths = []
    for c in ['clang'] + ['clang-%d' % v for v in range(21, 9, -1)]:
        p = shutil.which(c)
        if p:
            paths.append(('path:' + c, p))
    for p in sorted(glob.glob('/usr/lib/llvm-*/bin/clang'), reverse=True) + sorted(glob.glob('/usr/local/*/bin/clang')):
        paths.append(('llvm-dir:' + p, p))
    for name, p in paths:
        rp = os.path.realpath(p)
        if rp in seen:
            continue
        seen.add(rp)
        got = try_cand(name, [p], None, tmp)
        if got:
            return got
    pys = [x for x in [sys.executable, '/usr/bin/python3', '/usr/local/bin/python3'] if os.path.exists(x)]
    for py in pys:
        q = subprocess.run([py, '-c', 'import ziglang'], capture_output=True, text=True)
        if q.returncode == 0:
            got = try_cand('ziglang-installed:' + py, [py, '-m', 'ziglang', 'cc'], f5.zig_env(tmp), tmp)
            if got:
                return got
    tgt = os.path.join(tmp, 'zigpkg_sys')
    for py in pys[1:]:
        try:
            p = subprocess.run([py, '-m', 'pip', 'install', '--quiet', '--disable-pip-version-check', '--target', tgt,
                                'ziglang'], capture_output=True, text=True, timeout=300)
        except Exception as e:
            ATTEMPTS.append({'source': 'pip-target:' + py, 'result': repr(e)[:200]})
            continue
        if p.returncode != 0:
            ATTEMPTS.append({'source': 'pip-target:' + py, 'result': 'rc %d %s' % (p.returncode, p.stderr[-200:])})
            continue
        zb = os.path.join(tgt, 'ziglang', 'zig')
        if os.path.exists(zb):
            os.chmod(zb, os.stat(zb).st_mode | stat.S_IXUSR)
            got = try_cand('ziglang-pip-target:' + py, [zb, 'cc'], f5.zig_env(tmp), tmp)
            if got:
                return got
    try:
        zb, ver, fn, digest = pypi_wheel(tmp)
        got = try_cand('ziglang-pypi-wheel:%s:%s' % (ver, digest[:16]), [zb, 'cc'], f5.zig_env(tmp), tmp)
        if got:
            got['wheel'] = {'version': ver, 'file': fn, 'sha256': digest}
            return got
    except Exception as e:
        ATTEMPTS.append({'source': 'ziglang-pypi-wheel', 'result': repr(e)[:300]})
        log('pypi wheel failed: %r' % (e,))
    if hasattr(os, 'geteuid') and os.geteuid() == 0 and shutil.which('apt-get'):
        env = dict(os.environ)
        env['DEBIAN_FRONTEND'] = 'noninteractive'
        try:
            subprocess.run(['apt-get', '-o', 'DPkg::Lock::Timeout=60', 'update', '-q'], capture_output=True,
                           text=True, env=env, timeout=300)
            a = subprocess.run(['apt-get', '-o', 'DPkg::Lock::Timeout=60', 'install', '-y', '-q',
                                '--no-install-recommends', 'clang'], capture_output=True, text=True, env=env,
                               timeout=900)
            ATTEMPTS.append({'source': 'apt-get', 'result': 'rc %d %s' % (a.returncode, a.stderr[-200:])})
        except Exception as e:
            ATTEMPTS.append({'source': 'apt-get', 'result': repr(e)[:200]})
        p = shutil.which('clang')
        if p:
            got = try_cand('apt:clang', [p], None, tmp)
            if got:
                return got
    return {'error': 'no working clang after %d attempts' % len(ATTEMPTS)}


def main():
    f5 = load_f5()
    f5.find_clang = lambda tmp: find_clang_ext(tmp, f5)
    buf = io.StringIO()
    code = 0
    try:
        with contextlib.redirect_stdout(buf):
            f5.main()
    except SystemExit as e:
        code = e.code if isinstance(e.code, int) else 1
    out = buf.getvalue()
    if code:
        print(out)
        fail('F5 base audit exited %s' % code)
    try:
        rep = json.loads(out[out.index('{'):out.rindex('}') + 1])
    except Exception as e:
        print(out)
        fail('cannot parse F5 report: %r' % (e,))
    builds = rep.get('builds', {})
    clang_tags = [t for t in builds if t.startswith('clang')]
    if not rep.get('clang_tested') or not clang_tags:
        fail('clang still untested; F5 clang info %s; failures %s' % (rep.get('clang'), rep.get('build_failures')))
    missing = sorted({'clang-O2', 'clang-O2-core-hardened'} - set(clang_tags))
    hd = builds.get('clang-O2-core-hardened', {}).get('kernel_disasm', {})
    canary_ok = (hd.get('fs_canary', 0) > 0 or hd.get('stack_chk_fail', 0) > 0)
    clang_rows = {t: rep['timing_vs_priced'].get(t) for t in clang_tags}
    clang_conf = {t: {'lint_writable': builds[t]['lint_writable'],
                      'mismatch': builds[t]['conformance'].get('mismatch'),
                      'dropped_flags': builds[t]['dropped_flags'], 'cc': builds[t]['cc']} for t in clang_tags}
    clang_exc = {'%s/%s' % (t, k): v['excess_ns'] for t, r in clang_rows.items() if r for k, v in r.items()}
    worst_clang = max(clang_exc.values()) if clang_exc else 0.0
    base_v = rep['verdict']
    if base_v.startswith('TRIGGER'):
        verdict = base_v
    else:
        verdict = 'FREEZE_1602_HOLDS_GCC_AND_CLANG'
        if missing:
            verdict += '_MISSING_' + '_'.join(m.upper().replace('-', '_') for m in missing)
        elif not canary_ok:
            verdict += '_CLANG_HARDENED_CANARY_NOT_EMITTED'
        else:
            verdict += '_CORE_HARDENED'
    summary = {
        'audit': 'Red-Team 0304-R659-F5b: clang closure of T1992; 0 consensus bytes',
        'source_sha256': sha_file(__file__), 'f5_sha256': sha_file(F5P),
        'clang_attempts': ATTEMPTS, 'clang': rep.get('clang'),
        'clang_builds': clang_conf, 'clang_timing_vs_priced_gcc': clang_rows,
        'clang_worst_excess_ns': worst_clang, 'clang_hardened_canary_present': canary_ok,
        'missing_clang_builds': missing,
        'overall_worst_excess': rep['worst_excess'], 'u_bind_ns': rep['u_bind_ns'],
        't1992_u_ns': T1992_U_NS, 'u_mix_1602_ns': rep['u_mix_1602_ns'],
        'headroom_excess_ns': round(U_MIX_NS - BIND_NS, 3),
        'c_required_wu': rep['c_required_wu'], 'z3': rep['z3'],
        'f5_verdict': base_v, 'verdict': verdict, 'status': 'PASS',
        'runtime_s': round(time.monotonic() - T0, 2),
    }
    print(json.dumps(summary, indent=1, sort_keys=True, default=str))
    print('PASS: 0304-R659-F5b | clang %s | builds %s | clang worst excess %.2f ns | overall worst %s %.2f ns | U %.3f vs U_mix %.2f | C_req %d | canary %s | %s | %.1f s' % (
        (rep.get('clang') or {}).get('source'), ','.join(builds), worst_clang, rep['worst_excess']['cell'],
        rep['worst_excess']['ns'], rep['u_bind_ns'], rep['u_mix_1602_ns'], rep['c_required_wu'],
        'yes' if canary_ok else 'no', verdict, time.monotonic() - T0))


if __name__ == '__main__':
    main()
