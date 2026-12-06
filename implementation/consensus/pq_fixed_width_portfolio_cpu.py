"""Measure the effect of signature framing on the T2317 independent-payment portfolio.

Run from the repository root. The payment template and Falcon comparator match
T2317. The signature vector does not transport payment bodies or public keys.
"""
import ctypes as ct
import hashlib
import json
import os
import platform
import random
import shlex
import shutil
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
E4 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_e4_frozen_charge_rtq3d_closure.py'
OUTPUT = ROOT / 'benchmarks/pq_fixed_width_portfolio_cpu.json'
SQI = 'SQIsign-p324-3'
FALCON = 'Falcon-padded-512'
N = 256
FALCON_N = 2719
PAYMENT_LIMIT = 3987924
VECTOR_LIMIT = 50000
LAYOUTS = ('lengths', 'known_suites', 'suite_nibbles')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    if n <= 4294967295:
        return b'\xfe' + n.to_bytes(4, 'little')
    return b'\xff' + n.to_bytes(8, 'little')


def profile_panel():
    import ast
    tree = ast.parse(E4.read_text())
    tables = []
    for node in tree.body:
        if isinstance(node, (ast.Assign, ast.AnnAssign)):
            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
            if any(isinstance(t, ast.Name) and t.id == 'FROZEN_REF' for t in targets):
                tables.append(ast.literal_eval(node.value))
    require(len(tables) == 1 and isinstance(tables[0], dict), 'E4 FROZEN_REF dictionary missing')
    names = sorted(tables[0])
    require(len(names) == 10 and 'QRUOV-1q127L3-aes' in names, 'unexpected E4 panel')
    require(not any('1q31' in name for name in names), 'unexpected q31 inclusion')
    names.append(SQI)
    enabled = set(oqs.get_enabled_sig_mechanisms())
    require(set(names + [FALCON]) <= enabled, 'required named suite unavailable')
    sizes = {}
    for name in names + [FALCON]:
        with oqs.Signature(name) as signer:
            pk = int(signer.details['length_public_key'])
            sig = int(signer.details['length_signature'])
        sizes[name] = {'pk_B': pk, 'sig_B': sig,
                       'payment_WU': 335 + pk + len(compact(pk)) + sig + len(compact(sig))}
    for name, expected in [('MAYO-2', 3506), ('QRUOV-1q127L3-aes', 24795),
                           (SQI, 620), (FALCON, 1904)]:
        require(sizes[name]['payment_WU'] == expected, 'T2317 template mismatch for ' + name)
    return names, sizes


def solve(layout, names, sizes):
    count = {name: z3.Int('n_' + str(i)) for i, name in enumerate(names)}
    prefix = len(compact(N)) + (N // 2 if layout == 'suite_nibbles' else 0)
    widths = {name: sizes[name]['sig_B'] for name in names}
    if layout == 'lengths':
        widths = {name: w + len(compact(w)) for name, w in widths.items()}
    wire = prefix + sum(widths[k] * count[k] for k in names)
    weight = sum(sizes[k]['payment_WU'] * count[k] for k in names)
    constraints = [n >= 0 for n in count.values()] + [sum(count.values()) == N,
                   wire <= VECTOR_LIMIT, weight <= PAYMENT_LIMIT]
    opt = z3.Optimize()
    opt.add(*constraints)
    opt.minimize(count[SQI])
    opt.minimize(wire)
    opt.minimize(weight)
    require(opt.check() == z3.sat, layout + ' has no feasible portfolio')
    model = opt.model()
    amounts = {k: model.eval(count[k]).as_long() for k in names}
    exclusion = z3.Solver()
    exclusion.add(*constraints, count[SQI] < amounts[SQI])
    require(exclusion.check() == z3.unsat, 'minimum SQIsign count not certified')
    return {'counts': amounts, 'minimum_sqisign': amounts[SQI],
            'fewer_sqisign': 'unsat', 'vector_B': model.eval(wire).as_long(),
            'modeled_payment_WU': model.eval(weight).as_long()}


def encode(layout, names, ordered):
    out = bytearray(compact(len(ordered)))
    if layout == 'suite_nibbles':
        tags = [names.index(row[0]) for row in ordered]
        out.extend((a << 4) | b for a, b in zip(tags[::2], tags[1::2]))
    for _, _, _, sig in ordered:
        if layout == 'lengths':
            out.extend(compact(len(sig)))
        out.extend(sig)
    return bytes(out)


def decode(layout, wire, names, expected, sizes):
    prefix = compact(N)
    require(len(expected) == N and wire.startswith(prefix), 'wrong vector count')
    pos = len(prefix)
    if layout == 'suite_nibbles':
        tags = wire[pos:pos + N // 2]
        decoded = [t for b in tags for t in (b >> 4, b & 15)]
        require(decoded == [names.index(k) for k in expected], 'suite differs from payment')
        pos += N // 2
    signatures = []
    for name in expected:
        width = sizes[name]['sig_B']
        if layout == 'lengths':
            tag = compact(width)
            require(wire[pos:pos + len(tag)] == tag, 'wrong signature length')
            pos += len(tag)
        end = pos + width
        require(end <= len(wire), 'truncated signature')
        signatures.append(wire[pos:end])
        pos = end
    require(pos == len(wire), 'extra vector bytes')
    return signatures


# Python makes one native call per batch. Verification order is identical for
# the full panel and its SQIsign subsequence. The Falcon reference uses its own
# shuffled order. All key, signature and message buffers outlive the native call.
C_SOURCE = '''
#include <stddef.h>
#include <oqs/oqs.h>
typedef struct {
    const OQS_SIG *suite;
    const unsigned char *pk, *message, *signature;
    size_t signature_len;
} Payment;
int verify_payments(const Payment *rows, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        const Payment *p = &rows[i];
        if (OQS_SIG_verify(p->suite, p->message, 32, p->signature,
                           p->signature_len, p->pk) != OQS_SUCCESS) return 0;
    }
    return 1;
}
'''


class Payment(ct.Structure):
    _fields_ = [('suite', ct.c_void_p), ('pk', ct.c_char_p), ('message', ct.c_char_p),
                ('signature', ct.c_char_p), ('signature_len', ct.c_size_t)]


def native_verifier(directory):
    library_paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        path = line.split(maxsplit=5)[-1]
        if path.startswith('/') and Path(path).name.startswith('liboqs.so'):
            library_paths.add(Path(path).resolve())
    require(len(library_paths) == 1, 'could not identify the liboqs loaded by Python')
    oqs_path = library_paths.pop()
    flags = []
    if shutil.which('pkg-config'):
        command = subprocess.run(['pkg-config', '--cflags', 'liboqs'], capture_output=True, text=True)
        if command.returncode == 0:
            flags = shlex.split(command.stdout)
    src = directory / 'verify.c'
    so = directory / 'verify.so'
    src.write_text(C_SOURCE)
    subprocess.run(['cc', '-std=c11', '-O2', '-fPIC', '-shared', *flags,
                    '-I' + str(oqs_path.parent.parent / 'include'), str(src), str(oqs_path),
                    '-Wl,-rpath,' + str(oqs_path.parent), '-o', str(so)], check=True)
    lib = ct.CDLL(str(oqs_path))
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ct.c_char_p
    wrapper = ct.CDLL(str(so))
    wrapper.verify_payments.argtypes = [ct.POINTER(Payment), ct.c_size_t]
    wrapper.verify_payments.restype = ct.c_int
    return lib, wrapper


def make_pool(name, total, sizes):
    rows = []
    for i in range(total):
        message = hashlib.sha256(b'Sitoshi/portfolio/v1\x00' + name.encode() + i.to_bytes(4, 'big')).digest()
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(message)
        require(len(pk) == sizes[name]['pk_B'] and len(sig) == sizes[name]['sig_B'],
                'fixed-width premise failed for ' + name)
        rows.append((name, pk, message, sig))
    require(len({r[1] for r in rows}) == total, 'duplicate public key for ' + name)
    return rows


def as_array(rows, handles):
    return (Payment * len(rows))(*(Payment(handles[k], pk, msg, sig, len(sig))
                                   for k, pk, msg, sig in rows))


def run():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    names, sizes = profile_panel()
    panels = {layout: solve(layout, names, sizes) for layout in LAYOUTS}
    require(panels['lengths']['minimum_sqisign'] == 90, 'T2317 minimum did not reproduce')
    require(panels['known_suites']['minimum_sqisign'] <= panels['suite_nibbles']['minimum_sqisign']
            <= panels['lengths']['minimum_sqisign'], 'unexpected framing order')
    pool = {k: make_pool(k, max(p['counts'][k] for p in panels.values()), sizes) for k in names}
    falcon = make_pool(FALCON, FALCON_N, sizes)
    workloads = {}
    for layout, panel in panels.items():
        rows = [r for name in names for r in pool[name][:panel['counts'][name]]]
        random.Random(2320).shuffle(rows)
        expected = [r[0] for r in rows]
        wire = encode(layout, names, rows)
        signatures = decode(layout, wire, names, expected, sizes)
        require(len(wire) == panel['vector_B'] and signatures == [r[3] for r in rows], 'wire replay mismatch')
        invalid = [wire[:-1], wire + b'\x00']
        if layout == 'suite_nibbles':
            pos = len(compact(N))
            invalid.append(wire[:pos] + b'\xff' + wire[pos + 1:])
        for bad in invalid:
            try:
                decode(layout, bad, names, expected, sizes)
            except ValueError:
                continue
            raise ValueError('invalid vector accepted')
        panel['wire_sha256'] = hashlib.sha256(wire).hexdigest()
        panel['rounds'] = []
        workloads[layout] = [(name, pk, msg, sig) for (name, pk, msg, _), sig in zip(rows, signatures)]
    with tempfile.TemporaryDirectory() as tmp:
        lib, wrapper = native_verifier(Path(tmp))
        handles = {k: lib.OQS_SIG_new(k.encode()) for k in names + [FALCON]}
        try:
            require(all(handles.values()), 'native suite unavailable')
            version = lib.OQS_version().decode()
            for name, examples in {**pool, FALCON: falcon}.items():
                if examples:
                    _, pk, msg, sig = examples[0]
                    require(wrapper.verify_payments(as_array(examples[:1], handles), 1) == 1, 'valid control failed')
                    wrong = bytes([msg[0] ^ 1]) + msg[1:]
                    bad = as_array([(name, pk, wrong, sig)], handles)
                    require(wrapper.verify_payments(bad, 1) == 0, 'wrong message accepted')
            for rnd in range(7):
                layout_order = list(LAYOUTS)
                random.Random(6100 + rnd).shuffle(layout_order)
                for layout in layout_order:
                    rows = workloads[layout][:]
                    control = falcon[:]
                    random.Random(7200 + rnd).shuffle(rows)
                    random.Random(8300 + rnd).shuffle(control)
                    jobs = {'full': rows, 'sqisign_only': [r for r in rows if r[0] == SQI], 'falcon': control}
                    arrays = {k: as_array(v, handles) for k, v in jobs.items()}
                    order = list(jobs)
                    random.Random(9400 + rnd + LAYOUTS.index(layout) * 100).shuffle(order)
                    sample = {'order': order}
                    for k in order:
                        arr = arrays[k]
                        start = time.thread_time_ns()
                        ok = wrapper.verify_payments(arr, len(arr))
                        elapsed = time.thread_time_ns() - start
                        require(ok == 1, 'batch signature check failed')
                        sample[k + '_ns'] = elapsed
                    panels[layout]['rounds'].append(sample)
        finally:
            for handle in handles.values():
                if handle:
                    lib.OQS_SIG_free(handle)
    summary = {}
    for layout, panel in panels.items():
        summary[layout] = {k: panel[k] for k in ('minimum_sqisign', 'vector_B', 'modeled_payment_WU')}
        for work in ('full', 'sqisign_only'):
            pairs = [(r[work + '_ns'], r['falcon_ns']) for r in panel['rounds']]
            summary[layout][work + '_paired_median_ratio'] = statistics.median(a / b for a, b in pairs)
            summary[layout][work + '_rounds_over_1p2'] = sum(5 * a > 6 * b for a, b in pairs)
    return {'status': 'PASS', 'cpu': cpu, 'machine': platform.machine(), 'liboqs': version,
            'z3': z3.get_version_string(), 'e4_source_sha256': hashlib.sha256(E4.read_bytes()).hexdigest(),
            'suite_order': names, 'profiles': sizes, 'payments': N, 'falcon_checks': FALCON_N,
            'vector_limit_B': VECTOR_LIMIT, 'payment_limit_WU': PAYMENT_LIMIT, 'panels': panels,
            'summary': summary, 'scope': 'Exact minima for the named fixed-width profiles and T2317 serialization model. Messages are synthetic. Known-suite decoding assumes an authenticated suite per slot. The four-bit manifest is checked against those assignments. Signature vectors exclude keys and transaction bodies. CPU samples cover native valid-signature verification on this host. The SQIsign-only timing is an isolated comparison. Consensus admission and block relay are outside this measurement.'}


if __name__ == '__main__':
    result = run()
    with tempfile.NamedTemporaryFile(mode='w', dir=OUTPUT.parent, delete=False, encoding='utf-8') as tmp:
        json.dump(result, tmp, indent=2, allow_nan=False)
        tmp.write('\n')
    os.replace(tmp.name, OUTPUT)
    print(json.dumps({'status': 'PASS', 'dataset': str(OUTPUT.relative_to(ROOT)), 'panels': result['summary']}))
