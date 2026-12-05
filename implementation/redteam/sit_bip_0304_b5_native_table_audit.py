#!/usr/bin/env python3
'''Red-Team B5: does a native FE-1 disclosure table reject repeated disclosures exactly as SIT-BIP-0304 R2 does?

Turn 1096 opened B5: the only native FE-1 key table (Turn 1089) accepted a repeated
0xc4 disclosure, while R2 FE-1.4.2 makes a repeated (leaf_version, commitment)
disclosure invalidate the transaction. Turn 1107's benchmark plan described a table
that silently keeps the first entry. A node that keeps the first entry accepts a
transaction that R2 nodes reject: a consensus split, not a pricing issue.

This audit compiles a native typed table on top of the unmodified Turn 1094 kernel
(only `main` renamed, as in Turn 1109) and replays every R2 enumeration transaction
(16 candidates per input, 1-3 inputs, 4,368 transactions, real liboqs
Falcon-padded-512 keys and signatures) through six table semantics:
  0 reference_insert_or_reject   (R2 FE-1.4.1-FE-1.4.4)
  1 keep_first_silent            (duplicate verified, first entry kept, no reject)
  2 overwrite                    (duplicate verified, entry replaced)
  3 untyped_commitment_key       (slot keyed by commitment only)
  4 table_persists_across_tx     (table not cleared between transactions)
  5 c4_ref_falls_back_to_c2      (0xc4 reference may resolve a 0xc2 slot)
Mode 0 must match r2_validate on verdict, failing input index and reason for all
4,368 transactions. Each mutant must flip at least one verdict, or the corpus is too
weak to certify B5. 0xc2 disclosures are checked natively (tagged key_id with
OpenSSL, signature with stock liboqs). 0xc4 openings (FE-1.2) are evaluated by R2's
Python fe1_open and passed in as (ok, E). 0xc4 references are verified natively by
the Turn 1094 evaluation-domain kernel against the stored E.
'''
import hashlib
import importlib.util
import itertools
import json
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
T1094 = ROOT / 'implementation' / 'consensus' / 'fe1_cached_evaluation_reference_cost.py'
R2 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r2_typed_reference_namespace.py'
T1109 = ROOT / 'implementation' / 'redteam' / 'sit_bip_0304_eval_reference_closure_audit.py'
MAIN_MARKER = 'int main(int argc, char** argv) try {'
MODES = ['reference_insert_or_reject', 'keep_first_silent', 'overwrite', 'untyped_commitment_key',
         'table_persists_across_tx', 'c4_ref_falls_back_to_c2']
INPUTS_MAX = 3
WALL_LIMIT_S = 165

HARNESS = r'''
#include <map>
#include <string>
#include <cstring>
#include <utility>

namespace b5 {
struct Oqs;
typedef Oqs* (*NewFn)(const char*);
typedef void (*FreeFn)(Oqs*);
typedef int (*VerifyFn)(const Oqs*, const Byte*, size_t, const Byte*, size_t, const Byte*);
constexpr int NMODES = 6;

struct Cand {
    int ver = 0, kind = 0, ptype = 0, open_ok = 0;
    std::string commit;
    Msg msg; Sig sig; Pk pk; Poly E;
};
struct Entry { int type = 0; Pk pk; Poly E; };

double wall() {
    timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return double(ts.tv_sec) + 1e-9 * double(ts.tv_nsec);
}
void progress(const char* what, double t0) {
    std::fprintf(stderr, "[b5] %s at %.1fs\n", what, wall() - t0);
    std::fflush(stderr);
}
void rd(FILE* f, void* p, size_t n) { need(std::fread(p, 1, n, f) == n, "short fixture read"); }
unsigned rd8(FILE* f) { unsigned char b = 0; rd(f, &b, 1); return b; }
unsigned rd16(FILE* f) { unsigned char b[2]; rd(f, b, 2); return unsigned(b[0]) | (unsigned(b[1]) << 8); }
unsigned rd32(FILE* f) { unsigned lo = rd16(f); unsigned hi = rd16(f); return lo | (hi << 16); }

std::string key_id(const Pk& pk) {
    const char tag[] = "SitoshiPQKey/v0";
    unsigned char th[32], out[32];
    unsigned int l = 0;
    need(EVP_Digest(tag, sizeof(tag) - 1, th, &l, EVP_sha256(), nullptr) == 1 && l == 32, "tag hash");
    std::vector<unsigned char> buf(th, th + 32);
    buf.insert(buf.end(), th, th + 32);
    buf.push_back(0x02);
    buf.insert(buf.end(), pk.begin(), pk.end());
    need(EVP_Digest(buf.data(), buf.size(), out, &l, EVP_sha256(), nullptr) == 1 && l == 32, "key id");
    return std::string(reinterpret_cast<const char*>(out), 32);
}
}  // namespace b5

int main(int argc, char** argv) try {
    using namespace b5;
    const double t0 = wall();
    need(argc == 3, "usage: liboqs fixture");
    void* lib = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    need(lib != nullptr, "dlopen liboqs");
    auto mk = symbol<NewFn>(lib, "OQS_SIG_new");
    auto fr = symbol<FreeFn>(lib, "OQS_SIG_free");
    auto vf = symbol<VerifyFn>(lib, "OQS_SIG_verify");
    Oqs* alg = mk("Falcon-padded-512");
    need(alg != nullptr, "Falcon-padded-512 unavailable");
    Ring ring;
    FILE* f = std::fopen(argv[2], "rb");
    need(f != nullptr, "fixture open");
    char magic[8];
    rd(f, magic, 8);
    need(std::memcmp(magic, "SITB5v01", 8) == 0, "fixture magic");
    const int P = int(rd16(f)), C = int(rd16(f));
    std::vector<std::vector<Cand> > cand(P, std::vector<Cand>(C));
    for (int p = 0; p < P; ++p)
        for (int c = 0; c < C; ++c) {
            Cand& x = cand[p][c];
            x.ver = int(rd8(f)); x.kind = int(rd8(f)); x.ptype = int(rd8(f)); x.open_ok = int(rd8(f));
            char cm[32];
            rd(f, cm, 32);
            x.commit.assign(cm, 32);
            rd(f, x.msg.data(), 32);
            rd(f, x.sig.data(), 666);
            rd(f, x.pk.data(), 897);
            for (int i = 0; i < N; ++i) x.E[i] = int(rd16(f));
        }
    const unsigned T = rd32(f);
    std::vector<std::vector<int> > txs(T);
    for (unsigned t = 0; t < T; ++t) {
        const unsigned L = rd8(f);
        need(L >= 1 && int(L) <= P, "tx length");
        for (unsigned i = 0; i < L; ++i) {
            const int j = int(rd8(f));
            need(j < C, "candidate index");
            txs[t].push_back(j);
        }
    }
    std::fclose(f);
    progress("fixture loaded", t0);

    auto stock = [&](const Pk& pk, const Msg& m, const Sig& s) {
        return vf(alg, m.data(), 32, s.data(), 666, pk.data()) == 0;
    };
    std::map<std::pair<int, std::string>, Entry> D;
    for (int mode = 0; mode < NMODES; ++mode) {
        D.clear();
        for (unsigned t = 0; t < T; ++t) {
            if (mode != 4) D.clear();
            int bad = -1;
            const char* why = "";
            const std::vector<int>& tx = txs[t];
            for (size_t i = 0; i < tx.size(); ++i) {
                const Cand& x = cand[i][tx[i]];
                if (x.ver != 0xc2 && x.ver != 0xc4) { bad = int(i); why = "leaf_version"; break; }
                const std::pair<int, std::string> slot(mode == 3 ? 0 : x.ver, x.commit);
                if (x.kind == 0) {
                    const bool dup = D.count(slot) != 0;
                    if (dup && mode != 1 && mode != 2) { bad = int(i); why = "redundant_disclosure"; break; }
                    Entry e = Entry();
                    if (x.ver == 0xc2) {
                        need(x.ptype == 1, "0xc2 disclosure payload");
                        if (key_id(x.pk) != x.commit) { bad = int(i); why = "key_mismatch"; break; }
                        if (!stock(x.pk, x.msg, x.sig)) { bad = int(i); why = "bad_signature"; break; }
                        e.type = 2; e.pk = x.pk;
                    } else {
                        need(x.ptype == 2, "0xc4 disclosure payload");
                        if (!x.open_ok) { bad = int(i); why = "fe1"; break; }
                        e.type = 4; e.E = x.E;
                    }
                    if (!dup) need(D.emplace(slot, e).second, "insert-or-reject emplace");
                    else if (mode == 2) D[slot] = e;
                    continue;
                }
                auto it = D.find(slot);
                if (it == D.end() && mode == 5 && x.ver == 0xc4) it = D.find(std::make_pair(0xc2, x.commit));
                if (it == D.end()) { bad = int(i); why = "missing_disclosure"; break; }
                const Entry& e = it->second;
                const bool ok = e.type == 2 ? stock(e.pk, x.msg, x.sig) : cached_verify(ring, e.E, x.msg, x.sig);
                if (!ok) { bad = int(i); why = "bad_signature"; break; }
            }
            std::printf("%d %u %c %d %s\n", mode, t, bad < 0 ? 'A' : 'R', bad, bad < 0 ? "-" : why);
        }
        progress("mode done", t0);
    }
    std::fflush(stdout);
    fr(alg);
    progress("done", t0);
    return 0;
} catch (const std::exception& e) { std::fprintf(stderr, "%s\n", e.what()); return 1; }
'''


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sha_file(p):
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None


def log(msg, t0):
    print('[driver] %s at %.1fs' % (msg, time.monotonic() - t0), file=sys.stderr, flush=True)


def norm(v):
    kind, idx, why = v
    if kind == 'accept':
        return ('A', -1, '-')
    if why.startswith('fe1_'):
        why = 'fe1'
    return ('R', idx, why)


def main():
    t0 = time.monotonic()
    k94 = load(T1094, 't1094_kernel')
    r2 = load(R2, 'r2_validator')
    native = k94.NATIVE
    require(native.count(MAIN_MARKER) == 1, 'T1094 NATIVE main signature changed')
    source = native.replace(MAIN_MARKER, 'int t1094_main(int argc, char** argv) try {') + HARNESS
    library = str(k94.loaded_oqs())
    rt, t = r2.rt, r2.t
    C2, C4 = r2.C2, r2.C4
    log('modules loaded', t0)

    msgs = [hashlib.sha256(b'SIT-BIP-0304 B5 native table audit sighash ' + bytes([i])).digest()
            for i in range(INPUTS_MAX)]
    keys = []
    for name in ('A', 'B'):
        with oqs.Signature(r2.SCHEME) as s:
            pk = s.generate_keypair()
            sigs = [s.sign(m) for m in msgs]
        require(len(pk) == 897 and all(len(x) == 666 for x in sigs), 'Falcon-padded-512 sizes')
        E = tuple(t.evals(t.key_from_pk(pk)))
        KE = t.eval_commitment(list(E))
        k2 = r2.key_id(pk)
        require(len(KE) == 32 and len(k2) == 32 and KE != k2, 'commitment shapes')
        ops = []
        for m, sg in zip(msgs, sigs):
            require(rt.falcon_ok(m, sg, pk), 'stock verify of honest signature')
            op = rt.build_op(pk, m, sg, E)
            r = r2.fe1_open(KE, m, sg, op)
            require(not isinstance(r, str) and tuple(r) == E, 'FE-1 operand opens K_E')
            ops.append(op)
        keys.append({'n': name, 'pk': pk, 'E': E, 'KE': KE, 'k2': k2, 'sig': sigs, 'op': ops})
    A, B = keys
    log('keys, signatures and FE-1 operands built', t0)

    def cands(i):
        out = []
        for Kk in keys:
            O = B if Kk is A else A
            s, m, n = Kk['sig'][i], msgs[i], Kk['n']
            base = [
                ('c2_disc', C2, 'disc', Kk['k2'], Kk['pk'], s),
                ('c2_ref', C2, 'ref', Kk['k2'], None, s),
                ('c4_disc', C4, 'disc', Kk['KE'], Kk['op'][i], s),
                ('c4_ref', C4, 'ref', Kk['KE'], None, s),
                ('x_c2_ref_to_KE', C2, 'ref', Kk['KE'], None, s),
                ('x_c4_ref_to_k2', C4, 'ref', Kk['k2'], None, s),
                ('c4_disc_under_k2', C4, 'disc', Kk['k2'], Kk['op'][i], s),
                ('c4_ref_foreign_sig', C4, 'ref', Kk['KE'], None, O['sig'][i]),
            ]
            for lab, ver, kind, com, pay, sg in base:
                out.append({'name': lab + '_' + n, 'ver': ver, 'kind': kind, 'commit': com,
                            'payload': pay, 'sig': sg, 'm': m})
        return out

    C = [cands(i) for i in range(INPUTS_MAX)]
    ncand = len(C[0])
    require(ncand == 16, 'R2 candidate set size')
    idx_list = []
    for L in range(1, INPUTS_MAX + 1):
        idx_list.extend(itertools.product(range(ncand), repeat=L))
    txs = [tuple(C[i][j] for i, j in enumerate(idx)) for idx in idx_list]
    require(len(txs) == 16 + 256 + 4096, 'R2 enumeration size')

    ref = [norm(r2.r2_validate(tx)) for tx in txs]
    log('R2 verdicts computed', t0)

    buf = bytearray(b'SITB5v01')
    buf += struct.pack('<HH', INPUTS_MAX, ncand)
    for i in range(INPUTS_MAX):
        for x in C[i]:
            disc = x['kind'] == 'disc'
            ptype, ok, pk, E = 0, 0, bytes(897), (0,) * 512
            if disc and x['ver'] == C2:
                ptype, pk = 1, x['payload']
                require(len(pk) == 897, '0xc2 payload length')
            if disc and x['ver'] == C4:
                ptype = 2
                r = r2.fe1_open(x['commit'], x['m'], x['sig'], x['payload'])
                if not isinstance(r, str):
                    ok, E = 1, tuple(r)
            require(len(x['commit']) == 32 and len(x['m']) == 32 and len(x['sig']) == 666, 'candidate shapes')
            buf += struct.pack('<BBBB', x['ver'], 0 if disc else 1, ptype, ok)
            buf += x['commit'] + x['m'] + x['sig'] + pk
            buf += struct.pack('<512H', *E)
    buf += struct.pack('<I', len(idx_list))
    for idx in idx_list:
        buf += bytes([len(idx)] + list(idx))

    with tempfile.TemporaryDirectory() as tmp:
        cpp = Path(tmp) / 'b5_table.cpp'
        binary = Path(tmp) / 'b5_table'
        fx = Path(tmp) / 'fixture.bin'
        cpp.write_text(source)
        fx.write_bytes(bytes(buf))
        subprocess.run(['g++', '-O3', '-std=c++11', str(cpp), '-o', str(binary), '-lcrypto', '-ldl'],
                       check=True, timeout=120)
        log('compiled', t0)
        remaining = WALL_LIMIT_S - (time.monotonic() - t0)
        require(remaining > 15, 'not enough wall time left after compile')
        try:
            run = subprocess.run([str(binary), library, str(fx)], stdin=subprocess.DEVNULL,
                                 stdout=subprocess.PIPE, timeout=remaining)
        except subprocess.TimeoutExpired:
            raise SystemExit('FAIL: native table exceeded %.0f s (see [b5] progress lines)' % remaining)
        require(run.returncode == 0, 'native table exit code %d' % run.returncode)
    log('native replay done', t0)

    got = [[None] * len(txs) for _ in MODES]
    for line in run.stdout.decode().splitlines():
        p = line.split()
        require(len(p) == 5, 'native line: ' + line)
        got[int(p[0])][int(p[1])] = (p[2], int(p[3]), p[4])
    require(all(v is not None for row in got for v in row), 'native output complete')

    def names(ti):
        return [x['name'] for x in txs[ti]]

    r2_accepts = sum(1 for v in ref if v[0] == 'A')
    results = {}
    for mi, mname in enumerate(MODES):
        dis = [ti for ti in range(len(txs)) if got[mi][ti] != ref[ti]]
        flips = [ti for ti in dis if got[mi][ti][0] != ref[ti][0]]
        first = None
        if flips or dis:
            ti = (flips or dis)[0]
            first = {'tx': names(ti), 'r2': list(ref[ti]), 'native': list(got[mi][ti])}
        results[mname] = {
            'accepts': sum(1 for v in got[mi] if v[0] == 'A'),
            'disagreements': len(dis),
            'verdict_flips': len(flips),
            'accepted_where_r2_rejects': sum(1 for ti in flips if got[mi][ti][0] == 'A'),
            'first_counterexample': first,
        }
    refm = results[MODES[0]]
    require(refm['disagreements'] == 0, 'native insert-or-reject table vs R2: ' + json.dumps(refm['first_counterexample']))
    require(refm['accepts'] == r2_accepts and r2_accepts > 0, 'accept counts')
    undetected = [m for m in MODES[1:] if results[m]['verdict_flips'] == 0]
    require(not undetected, 'corpus fails to detect mutant table semantics: ' + json.dumps(undetected))

    redundant = [ti for ti in range(len(txs)) if ref[ti][2] == 'redundant_disclosure']
    require(redundant, 'corpus contains repeated disclosures')
    pos = {(i, x['name']): j for i in range(INPUTS_MAX) for j, x in enumerate(C[i])}
    tix = {idx: n for n, idx in enumerate(idx_list)}

    def find(seq):
        return tix[tuple(pos[(i, nm)] for i, nm in enumerate(seq))]

    honest = {'c2_disc+c2_ref': ('c2_disc_A', 'c2_ref_A'),
              'c4_disc+c4_ref+c4_ref': ('c4_disc_A', 'c4_ref_A', 'c4_ref_A'),
              'c2_disc_A+c4_disc_A_same_key': ('c2_disc_A', 'c4_disc_A')}
    attacks = {'duplicate_c4_disclosure': ('c4_disc_A', 'c4_disc_A'),
               'duplicate_c2_disclosure': ('c2_disc_A', 'c2_disc_A'),
               'duplicate_c4_then_ref': ('c4_disc_A', 'c4_disc_A', 'c4_ref_A'),
               'T_B_c4_disc_then_c2_ref_to_K_E': ('c4_disc_A', 'x_c2_ref_to_KE_A'),
               'T_A_c2_disc_then_c4_ref_to_k2': ('c2_disc_A', 'x_c4_ref_to_k2_A')}
    named = {}
    for label, seq in list(honest.items()) + list(attacks.items()):
        ti = find(seq)
        named[label] = {'r2': list(ref[ti]), 'native': {m: got[mi][ti][0] for mi, m in enumerate(MODES)}}
    require(all(named[k]['r2'][0] == 'A' and named[k]['native'][MODES[0]] == 'A' for k in honest), 'honest pattern rejected')
    require(all(named[k]['r2'][0] == 'R' and named[k]['native'][MODES[0]] == 'R' for k in attacks), 'attack pattern accepted')

    out = {
        'status': 'PASS',
        'audit': 'SIT-BIP-0304 B5: native typed FE-1 disclosure table (insert-or-reject) vs R2 r2_validate, with five mutant table semantics',
        'imports': {'t1094_sha256': sha_file(T1094), 'r2_sha256': sha_file(R2), 't1109_sha256': sha_file(T1109),
                    'native_source_sha256': hashlib.sha256(source.encode()).hexdigest()},
        'corpus': {'transactions': len(txs), 'candidates_per_input': ncand, 'r2_accepts': r2_accepts,
                   'r2_redundant_disclosure_rejects': len(redundant),
                   'redundant_txs_accepted_by_keep_first': sum(1 for ti in redundant if got[1][ti][0] == 'A')},
        'modes': results,
        'named_cases': named,
        'verdict': {'b5_closed_by_native_table': True,
                    'b4_closed_at_turn_1109': True},
        'blockers': {'R3': 'SIT-BIP-0304 R3 rule text was reverted at Turn 1106 (timeout). It must make the evaluation-domain reference path (T1094 kernel over stored E) and this insert-or-reject table the normative reference, with a passing verify_cmd.'},
        'scope': ('Native table over the unmodified T1094 kernel; 0xc2 key_id and signatures checked natively; 0xc4 FE-1 openings '
                  'evaluated by R2 Python fe1_open and passed as (ok, E); stand-in sighashes; no block replay or Core relay.'),
        'elapsed_s': round(time.monotonic() - t0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))


if __name__ == '__main__':
    main()
