#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-H2: Falcon compact key body -- consensus witness form or relay-only?

T2355/T2362/T2365 showed a Falcon-padded-512 public key fits a canonical
870-byte body (1-byte tag + 870 = 871 B vs 897 B) decodable with 64-bit
integer arithmetic. H2 decides where that body may appear.

A consensus witness form would save 26 WU per first disclosure but adds a
decode that every validating node must run, so it needs a CPU charge c_dec.
H2 times the unchanged T2365 pair-carry decoder, Falcon-padded-512 verify on
the decoded keys, and ML-DSA-44 verify in one pinned C binary. It prices c_dec
against the frozen Falcon (1,471 WU) and ML-DSA-44 (3,907 WU) charges using the
worst round, keeps the CHEAPER of the two prices (most favourable to the
consensus form), and compares it with the 26 WU byte saving.

  net = 26 - c_dec <= 0 -> H2_RELAY_ONLY. Rule Q1.6: the body is an optional,
       negotiated, off-by-default relay codec under the Q1 fault rule
       (non-canonical body or wtxid mismatch ends the connection). Weight,
       txid, wtxid and key commitments stay over the canonical 897-byte key.
       0 consensus bytes.
  net > 0               -> H2_CONSENSUS_CANDIDATE. Handed to Red-Team; this
       file makes no consensus change.
No R6.5 price is read or changed.
'''
import hashlib, importlib.util, json, math, os, statistics, subprocess, sys, tempfile, time
from pathlib import Path
import oqs

ROOT = Path(__file__).resolve().parents[2]
CODEC_PATH = ROOT / 'implementation' / 'consensus' / 'falcon_pair_carry_relay.py'
FALCON = 'Falcon-padded-512'
MLDSA = 'ML-DSA-44'
K = 128
ROUNDS = 21
FALCON_WU = 1471
ML_WU = 3907
KEY_B = 897
SIG_B = 666
ML_PK_B = 1312
ML_SIG_B = 2420
RELAY_DECODE_BUDGET = 0.2
PAYMENTS = 256
T0 = time.time()
failures = []
checks = [0]


def check(cond, msg):
    checks[0] += 1
    if not cond:
        failures.append(msg)
    return bool(cond)


def load_codec():
    spec = importlib.util.spec_from_file_location('falcon_pair_carry_relay', CODEC_PATH)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


HARNESS_HEAD = r'''#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <oqs/oqs.h>
'''

HARNESS_MAIN = r'''
static unsigned char *slurp(const char *dir, const char *name, size_t want) {
    char p[4096];
    snprintf(p, sizeof p, "%s/%s", dir, name);
    FILE *f = fopen(p, "rb");
    if (!f) return NULL;
    unsigned char *b = malloc(want ? want : 1);
    size_t r = b ? fread(b, 1, want, f) : 0;
    fclose(f);
    if (!b || r != want) { free(b); return NULL; }
    return b;
}
static long long tns(void) {
    struct timespec t;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
    return (long long)t.tv_sec * 1000000000LL + t.tv_nsec;
}
int main(int argc, char **argv) {
    if (argc != 4) return 2;
    const char *d = argv[1];
    size_t k = (size_t)atoi(argv[2]);
    int rounds = atoi(argv[3]);
    size_t body = (init_plan() + 7) / 8;
    unsigned char *bod = slurp(d, "bodies.bin", k * body), *fpk = slurp(d, "fpk.bin", k * 897),
        *fmsg = slurp(d, "fmsg.bin", k * 32), *fsig = slurp(d, "fsig.bin", k * 666),
        *mpk = slurp(d, "mpk.bin", k * 1312), *mmsg = slurp(d, "mmsg.bin", k * 32),
        *msig = slurp(d, "msig.bin", k * 2420);
    unsigned char *keys = malloc(k * 897);
    if (!bod || !fpk || !fmsg || !fsig || !mpk || !mmsg || !msig || !keys) return 3;
    OQS_SIG *fal = OQS_SIG_new("Falcon-padded-512"), *ml = OQS_SIG_new("ML-DSA-44");
    if (!fal || !ml) return 4;
    int bad = 0;
    printf("{\"body_B\":%zu,\"rounds\":[", body);
    for (int r = 0; r < rounds; r++) {
        long long t[3] = {0, 0, 0};
        for (int s = 0; s < 3; s++) {
            int ph = (r + s) % 3;
            long long a = tns();
            if (ph == 0) {
                if (!convert(1, 1, bod, k * body, keys, k * 897)) bad++;
            } else if (ph == 1) {
                for (size_t i = 0; i < k; i++)
                    if (OQS_SIG_verify(fal, fmsg + 32 * i, 32, fsig + 666 * i, 666, keys + 897 * i) != OQS_SUCCESS) bad++;
            } else {
                for (size_t i = 0; i < k; i++)
                    if (OQS_SIG_verify(ml, mmsg + 32 * i, 32, msig + 2420 * i, 2420, mpk + 1312 * i) != OQS_SUCCESS) bad++;
            }
            t[ph] = tns() - a;
            if (ph == 0 && memcmp(keys, fpk, k * 897)) bad++;
        }
        printf("%s[%lld,%lld,%lld]", r ? "," : "", t[0], t[1], t[2]);
    }
    printf("],\"bad\":%d}\n", bad);
    OQS_SIG_free(fal);
    OQS_SIG_free(ml);
    return bad ? 5 : 0;
}
'''


def fixtures():
    fal, ml = [], []
    for i in range(K):
        msg = hashlib.sha256(b'SIT-BIP-0002 H2 falcon\x00' + i.to_bytes(4, 'big')).digest()
        with oqs.Signature(FALCON) as s:
            pk = s.generate_keypair()
            sig = s.sign(msg)
        fal.append((pk, msg, sig))
        msg2 = hashlib.sha256(b'SIT-BIP-0002 H2 mldsa\x00' + i.to_bytes(4, 'big')).digest()
        with oqs.Signature(MLDSA) as s:
            pk2 = s.generate_keypair()
            sig2 = s.sign(msg2)
        ml.append((pk2, msg2, sig2))
    return fal, ml


def compile_harness(td, codec_src):
    src, exe = td / 'h2.c', td / 'h2'
    src.write_text(HARNESS_HEAD + codec_src + HARNESS_MAIN)
    pre = os.environ.get('LIBOQS_PREFIX', '/usr/local')
    inc = ['-I%s/include' % pre, '-I/usr/local/include']
    err = ''
    for tail in (['-L%s/lib' % pre, '-L%s/lib64' % pre, '-Wl,-rpath,%s/lib' % pre,
                  '-Wl,-rpath,%s/lib64' % pre, '-loqs', '-lcrypto', '-pthread'],
                 ['-L%s/lib' % pre, '-Wl,-rpath,%s/lib' % pre, '-loqs', '-pthread'],
                 ['-loqs', '-lcrypto', '-pthread']):
        cp = subprocess.run(['cc', '-O3', '-std=gnu11', '-o', str(exe), str(src)] + inc + tail,
                            capture_output=True, text=True, timeout=180)
        if cp.returncode == 0:
            return exe, ' '.join(['-O3', '-std=gnu11'] + tail)
        err = cp.stderr[-800:]
    return None, err


def finish(report):
    report['checks_passed'] = checks[0] - len(failures)
    report['checks_total'] = checks[0]
    report['failures'] = failures
    report['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(report, indent=1))
    tok = report.get('token', 'H2_INCOMPLETE')
    cdec = report.get('c_dec_WU')
    net = report.get('net_consensus_saving_WU')
    npass = report['checks_passed']
    ntot = report['checks_total']
    if failures:
        print(f'FAIL: SIT-BIP-0002 R6.5-H2 | {tok} | {len(failures)} failures: {failures[:3]}')
        sys.exit(1)
    print(f'PASS: SIT-BIP-0002 R6.5-H2 | {tok} | c_dec={cdec} WU | net={net} WU | {npass}/{ntot} checks')


def main():
    report = {'spec': 'SIT-BIP-0002 R6.5-H2', 'suite': FALCON, 'keys': K, 'timed_rounds': ROUNDS}
    if not check(CODEC_PATH.exists(), 'missing T2365 codec file'):
        return finish(report)
    report['codec_source_sha256'] = hashlib.sha256(CODEC_PATH.read_bytes()).hexdigest()
    mod = load_codec()
    widths, states, peak = mod.schedule()
    bits = sum(widths) + (states - 1).bit_length()
    body_b = (bits + 7) // 8
    minimum = ((mod.Q ** mod.N - 1).bit_length() + 7) // 8
    check(body_b == 870 and minimum == 870 and peak <= 64, f'body {body_b} min {minimum} peak {peak}')
    saved_wu = KEY_B - (1 + body_b)
    check(saved_wu == 26, f'byte saving {saved_wu} != 26')
    report.update({'body_B': body_b, 'full_domain_minimum_B': minimum, 'stream_bits': bits,
                   'max_intermediate_bits': peak, 'tagged_wire_B': 1 + body_b,
                   'saved_WU_per_disclosure': saved_wu,
                   'relay_saved_B_per_256_payments': saved_wu * PAYMENTS})
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    report['cpu_affinity'] = cpu
    fal, ml = fixtures()
    check(all(len(p) == KEY_B and len(s) == SIG_B for p, _, s in fal), 'falcon sizes')
    check(all(len(p) == ML_PK_B and len(s) == ML_SIG_B for p, _, s in ml), 'ml-dsa sizes')
    check(len({p for p, _, _ in fal}) == K, 'repeated falcon key')
    raw = b''.join(r[0] for r in fal)
    with tempfile.TemporaryDirectory() as tmp:
        td = Path(tmp)
        native, compiler = mod.build(td)
        check(native.init_plan() == bits, 'native plan disagrees with schedule')
        bodies = mod.invoke(native, mod.CARRY, False, raw, K * body_b)
        restored = mod.invoke(native, mod.CARRY, True, bodies, len(raw))
        check(restored == raw, 'batch roundtrip')
        oracle_ok = verify_ok = tamper_rej = 0
        with oqs.Signature(FALCON) as v:
            for i, (pk, msg, sig) in enumerate(fal):
                part = bodies[i * body_b:(i + 1) * body_b]
                key = mod.oracle(part, mod.CARRY, widths, states)
                oracle_ok += key == pk
                verify_ok += bool(v.verify(msg, sig, key))
                tamper_rej += not v.verify(bytes([msg[0] ^ 1]) + msg[1:], sig, key)
        check(oracle_ok == K, f'oracle {oracle_ok}/{K}')
        check(verify_ok == K, f'verify on decoded key {verify_ok}/{K}')
        check(tamper_rej == K, f'tampered payment rejected {tamper_rej}/{K}')
        rejects = 0
        bad_inputs = ((1 << bits).to_bytes(body_b, 'little'),
                      (states << sum(widths)).to_bytes(body_b, 'little'),
                      ((states << sum(widths)) - 1).to_bytes(body_b, 'little'),
                      bodies[:body_b - 1], bodies[:body_b + 1])
        for bad in bad_inputs:
            try:
                mod.invoke(native, mod.CARRY, True, bad, KEY_B, False)
                rejects += 1
            except RuntimeError:
                pass
        check(rejects == len(bad_inputs), f'non-canonical rejects {rejects}/{len(bad_inputs)}')
        report.update({'roundtrip_keys': K, 'oracle_keys': oracle_ok, 'verified_on_decoded_key': verify_ok,
                       'tamper_rejected': tamper_rej, 'noncanonical_rejected': rejects,
                       'codec_compiler': compiler.get('version')})
        for name, data in (('bodies.bin', bodies), ('fpk.bin', raw),
                           ('fmsg.bin', b''.join(r[1] for r in fal)), ('fsig.bin', b''.join(r[2] for r in fal)),
                           ('mpk.bin', b''.join(r[0] for r in ml)), ('mmsg.bin', b''.join(r[1] for r in ml)),
                           ('msig.bin', b''.join(r[2] for r in ml))):
            (td / name).write_bytes(data)
        exe, flags = compile_harness(td, mod.C_SOURCE)
        if not check(exe is not None, 'harness compile: ' + str(flags)):
            return finish(report)
        report['harness_flags'] = flags
        try:
            cp = subprocess.run([str(exe), str(td), str(K), str(ROUNDS + 1)],
                                capture_output=True, text=True, timeout=150)
        except subprocess.TimeoutExpired:
            check(False, 'harness timed out')
            return finish(report)
        if not check(cp.returncode == 0, f'harness rc={cp.returncode} err={cp.stderr[-300:]}'):
            return finish(report)
        data = json.loads(cp.stdout)
    check(data.get('bad') == 0 and data.get('body_B') == body_b, 'harness correctness')
    rounds = data['rounds'][1:]
    check(len(rounds) == ROUNDS and all(x > 0 for r in rounds for x in r), 'timing rounds')
    dec = [r[0] / K for r in rounds]
    fv = [r[1] / K for r in rounds]
    mv = [r[2] / K for r in rounds]
    r_fal = [r[0] / r[1] for r in rounds]
    r_ml = [r[0] / r[2] for r in rounds]
    c_fal = math.ceil(FALCON_WU * max(r_fal))
    c_ml = math.ceil(ML_WU * max(r_ml))
    c_dec = min(c_fal, c_ml)
    net = saved_wu - c_dec
    relay_ratio = statistics.median(r_fal)
    relay_ok = relay_ratio <= RELAY_DECODE_BUDGET
    needed_ns = saved_wu / FALCON_WU * statistics.median(fv)
    if net > 0:
        token = 'H2_CONSENSUS_CANDIDATE'
    elif relay_ok:
        token = 'H2_RELAY_ONLY'
    else:
        token = 'H2_RELAY_DECODE_OVER_BUDGET'
    report.update({
        'median_decode_ns_per_key': round(statistics.median(dec), 1),
        'median_falcon_verify_ns': round(statistics.median(fv), 1),
        'median_mldsa44_verify_ns': round(statistics.median(mv), 1),
        'max_decode_over_falcon_verify': round(max(r_fal), 5),
        'max_decode_over_mldsa44_verify': round(max(r_ml), 5),
        'c_dec_vs_falcon_charge_WU': c_fal,
        'c_dec_vs_mldsa44_charge_WU': c_ml,
        'c_dec_WU': c_dec,
        'net_consensus_saving_WU': net,
        'break_even_decode_over_falcon_verify': round(saved_wu / FALCON_WU, 5),
        'decode_ns_needed_for_break_even': round(needed_ns, 1),
        'relay_decode_over_verify_median': round(relay_ratio, 5),
        'relay_decode_budget': RELAY_DECODE_BUDGET,
        'token': token,
        'rule': ('Q1.6: Falcon-padded-512 key body (870 B, T2365 pair-carry, 1-byte tag) is an optional negotiated '
                 'relay codec, off by default, under the Q1 fault rule. Weight/txid/wtxid/commitments over the '
                 'canonical 897 B key. 0 consensus bytes.') if token == 'H2_RELAY_ONLY' else
                ('Consensus form saves net WU on this host; hand to Red-Team. No consensus change made.'
                 if token == 'H2_CONSENSUS_CANDIDATE' else
                 'Decode exceeds 20% of verify; neither consensus nor default relay admission.'),
        'scope': 'One host, one pinned core, thread CPU time, liboqs C verify. Decode charge priced at the worst of 21 '
                 'rounds against frozen v1.2 charges; cheaper calibration kept. No R6.5 price read or changed.'})
    finish(report)


if __name__ == '__main__':
    main()
