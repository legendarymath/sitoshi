"""Research-only Falcon public-key disclosure. Run from any directory on the Core pod."""
import argparse
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import tempfile
import time

import z3

ROOT = Path(__file__).resolve().parents[2]
Q = 12289
TOP = 3**17
LOW = (1 << 204) - 1
PUBLIC = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
TITLE = '= Falcon first disclosure with a fixed 870-byte encoding'


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def prove():
    results = {}

    def query(name, expected, *terms):
        solver = z3.Solver()
        solver.add(*terms)
        got = solver.check()
        check(got == expected, f'{name}: {got}')
        results[name] = str(got)

    slot, high, rank, digit, rest = z3.Ints('slot high rank digit rest')
    query('escape_header_overflow', z3.unsat, slot >= 0, slot < 17, high >= 0, high < 2**16,
          TOP + slot * 2**16 + high >= 2**27)
    header = slot * 2**16 + high
    query('escape_header_inverse', z3.unsat, slot >= 0, slot < 17, high >= 0, high < 2**16,
          z3.Or(header / 2**16 != slot, header % 2**16 != high))
    query('four_residues_fit_55_bits', z3.unsat, rank >= 0, rank < Q**4, rank >= 2**55)
    for radix in (3, Q):
        packed = digit + radix * rest
        query(f'radix_{radix}_inverse', z3.unsat, digit >= 0, digit < radix, rest >= 0,
              z3.Or(packed % radix != digit, packed / radix != rest))
    query('869_bytes_insufficient_for_full_coefficient_domain', z3.sat,
          rank == Q**512 - 1, rank >= 2**(869 * 8))
    query('870_bytes_cover_layout', z3.unsat, rank >= 0, rank < 2**(30 * 231 + 28), rank >= 2**(870 * 8))
    # Reproduce the arithmetic bound for the original SIT-BIP-0002 Falcon floor.
    # This checks the floor alone. Timing a research codec cannot authorize a new row.
    checks, charged = z3.Ints('checks charged')
    for extra, expected in ((0, z3.sat), (1, z3.unsat)):
        query(f'falcon_floor_capacity_plus_{extra}', expected, checks == 4000000 // 1446 + extra,
              charged >= 1446 * checks, charged <= 4000000)
    return results


def escape_group(slot, residual):
    # Removing the first exceptional coefficient leaves four exact radix-q ranks.
    limbs = [sum(residual[i+j] * Q**j for j in range(4)) for i in range(0, 16, 4)]
    body = sum(v << (55*i) for i, v in enumerate(limbs))
    header = TOP + (slot << 16) + (body >> 204)
    return header | ((body & LOW) << 27)


def group(values):
    if Q-1 in values:
        slot = values.index(Q-1)
        return escape_group(slot, values[:slot] + values[slot+1:])
    header = sum((v >> 12) * 3**i for i, v in enumerate(values))
    body = sum((v & 4095) << (12*i) for i, v in enumerate(values))
    return header | (body << 27)


def encode(values):
    check(len(values) == 512 and all(0 <= v < Q for v in values), 'coefficient domain')
    bits = sum(group(values[i:i+17]) << (231*(i//17)) for i in range(0, 510, 17))
    bits |= (values[510] | (values[511] << 14)) << 6930
    return bits.to_bytes(870, 'little')


def stock_key(values):
    value = 0
    for coeff in values:
        value = (value << 14) | coeff
    return b'\x09' + value.to_bytes(896, 'big')


def stock_coefficients(pk):
    check(len(pk) == 897 and pk[0] == 9, 'unexpected stock key')
    n = int.from_bytes(pk[1:], 'big')
    return [(n >> (14*i)) & 16383 for i in reversed(range(512))]


NATIVE = r'''
#include <cstddef>
#include <cstdint>
#include <cstring>
using Byte = unsigned char;
using U64 = std::uint64_t;
constexpr unsigned q = 12289, top = 129140163;
struct Reader {
    const Byte *p; U64 pending = 0; unsigned bits = 0;
    U64 get(unsigned n) {
        while (bits < n) { pending |= U64(*p++) << bits; bits += 8; }
        U64 value = pending & ((U64(1) << n)-1);
        bits -= n; pending >>= n; return value;
    }
};
struct TritTable {
    Byte digit[243][5];
    TritTable() {
        for (unsigned i=0; i<243; ++i) {
            unsigned v=i;
            for (unsigned j=0; j<5; ++j) { digit[i][j]=v%3; v/=3; }
        }
    }
};
static const TritTable trits;
extern "C" int decode(const Byte *wire, std::size_t len, Byte *pk) {
    if (len != 870 || (wire[869] & 192)) return 0;
    Reader r{wire};
    unsigned values[512];
    for (unsigned base=0; base<510; base+=17) {
        unsigned h=r.get(27);
        if (h < top) {
            for (unsigned i=0; i<17; i+=5) {
                const Byte *digits=trits.digit[h%243]; h/=243;
                for (unsigned j=0; j<5 && i+j<17; ++j)
                    values[base+i+j]=unsigned(r.get(12))+(unsigned(digits[j])<<12);
            }
        } else {
            const unsigned payload=h-top, slot=payload>>16;
            if (slot>=17) return 0;
            unsigned residual[16];
            for (unsigned i=0; i<4; ++i) {
                U64 v=i==3 ? r.get(39) | (U64(payload&65535)<<39) : r.get(55);
                if (v>=U64(q)*q*q*q) return 0;
                for (unsigned j=0; j<4; ++j) { residual[i*4+j]=v%q; v/=q; }
            }
            unsigned cursor=0;
            for (unsigned j=0; j<17; ++j) {
                if (j==slot) values[base+j]=q-1;
                else {
                    unsigned v=residual[cursor++];
                    if (j<slot && v==q-1) return 0;
                    values[base+j]=v;
                }
            }
        }
    }
    for (unsigned i=510; i<512; ++i) {
        values[i]=r.get(14); if (values[i]>=q) return 0;
    }
    // Serialize the Falcon public key in standard big-endian mod-q format.
    pk[0]=9; unsigned acc=0, n=0, out=1;
    for (unsigned v : values) {
        acc=(acc<<14)|v; n+=14;
        while (n>=8) { n-=8; pk[out++]=Byte(acc>>n); }
    }
    return out==897 && n==0;
}
using Verify = int (*)(const void*,const Byte*,std::size_t,const Byte*,std::size_t,const Byte*);
extern "C" int panel(const void *alg, Verify verify, const Byte *records, unsigned count,
                     unsigned repeat, int compact) {
    constexpr unsigned stride=897+870+32+666;
    Byte restored[897];
    for (unsigned k=0; k<repeat; ++k) for (unsigned i=0; i<count; ++i) {
        const Byte *record=records+i*stride, *key=record, *msg=record+897+870;
        if (compact) { if (!decode(record+897,870,restored)) return 0; key=restored; }
        if (verify(alg,msg,32,msg+32,666,key)!=0) return 0;
    }
    return 1;
}
'''


def decoder_controls(native):
    out = ct.create_string_buffer(897)
    def matches(values):
        wire = encode(values)
        check(native.decode(wire, len(wire), out) == 1 and out.raw == stock_key(values), 'native round trip')
    base = [(1231*i + 29) % (Q-1) for i in range(512)]
    for i in range(512):
        v = base.copy(); v[i] = Q-1; matches(v)
    for v in (base, [0]*512, [Q-1]*512, [Q-2]*512, [Q-1 if i%3 else 0 for i in range(512)]):
        matches(v)
    # First group aliases, unused headers, invalid radix limbs, both tail positions,
    # both padding bits and framing lengths are independently exercised.
    malformed = [TOP + (17 << 16), escape_group(1, [Q-1]+[0]*15),
                 TOP | (Q**4 << 27), Q << 6930, Q << 6944, 1 << 6958, 1 << 6959]
    wires = [x.to_bytes(870, 'little') for x in malformed] + [bytes(869), bytes(871)]
    for wire in wires:
        check(native.decode(wire, len(wire), out) == 0, 'noncanonical input accepted')
    return {'single_exception_positions': 512, 'whole_key_controls': 5, 'invalid_encodings': len(wires)}


def measure(native):
    import oqs
    name = 'Falcon-padded-512'
    # Resolve the library already loaded by the signing binding.
    mapped = {line.split()[-1] for line in Path('/proc/self/maps').read_text().splitlines()
              if '/liboqs.so' in line and line.split()[-1].startswith('/')}
    check(len(mapped) == 1, f'ambiguous loaded liboqs: {mapped}')
    lib = ct.CDLL(mapped.pop())
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]; lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]; lib.OQS_SIG_free.restype = None
    native.panel.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_char_p, ct.c_uint, ct.c_uint, ct.c_int]
    native.panel.restype = ct.c_int
    classes = {'ordinary_groups': [], 'at_least_one_escape_group': []}
    decoder_out = ct.create_string_buffer(897)
    for attempt in range(2048):
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair(); v = stock_coefficients(pk)
            cohort = classes['at_least_one_escape_group' if Q-1 in v[:510] else 'ordinary_groups']
            if len(cohort) == 12:
                continue
            msg = hashlib.sha256(b'falcon-tagless-disclosure' + attempt.to_bytes(4, 'big')).digest()
            sig = signer.sign(msg); wire = encode(v)
            check(len(sig) == 666 and native.decode(wire, 870, decoder_out) and decoder_out.raw == pk, 'key reconstruction')
            check(signer.verify(msg, sig, decoder_out.raw), 'funded-key signature')
            check(not signer.verify(bytes(32), sig, decoder_out.raw), 'changed payment accepted')
            cohort.append(pk + wire + msg + sig)
        if all(len(rows) == 12 for rows in classes.values()):
            break
    check(all(len(rows) == 12 for rows in classes.values()), 'stratified fixture quota')
    ctx = lib.OQS_SIG_new(name.encode()); check(ctx, 'native algorithm')
    results = {}
    try:
        for label, records in classes.items():
            blob = b''.join(records); count = len(records); verify = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
            def run(mode, repeats):
                start = time.thread_time_ns()
                ok = native.panel(ctx, verify, blob, count, repeats, mode)
                elapsed = time.thread_time_ns() - start
                check(ok == 1, 'native verification failed')
                return elapsed
            run(0, 2); run(1, 2)
            pairs = []
            for i in range(15):
                row = [0, 0]
                for mode in ((0, 1) if i%2 == 0 else (1, 0)):
                    row[mode] = run(mode, 8)
                pairs.append(row)
            results[label] = {'keys': count, 'checks_per_timed_call': count*8, 'fixture_sha256': hashlib.sha256(blob).hexdigest(),
                              'stock_compact_thread_ns': pairs, 'paired_compact_over_stock': statistics.median(b/a for a,b in pairs)}
    finally:
        lib.OQS_SIG_free(ctx)
    return results, oqs.oqs_version()


def public_hashes():
    folder = ROOT/'specs/releases'; manifest = (folder/'SHA256SUMS.txt').read_text()
    pdfs = sorted(folder.glob('Sitoshi-PQ-BTC-v*.pdf')); check(pdfs, 'missing public PDFs')
    for pdf in pdfs:
        digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
        check(any(pdf.name in line and digest in line.lower() for line in manifest.splitlines()), pdf.name)
    check(hashlib.sha256((folder/'Sitoshi-PQ-BTC-v0.7.pdf').read_bytes()).hexdigest() == PUBLIC, 'public v0.7 digest')
    return len(pdfs)


def archive(results):
    draft = ROOT/'specs/drafts/SIT-BIP-0001.typ'; old = draft.read_bytes()
    if TITLE.encode() in old:
        return 'existing entry retained'
    a = results['ordinary_groups']['paired_compact_over_stock']; b = results['at_least_one_escape_group']['paired_compact_over_stock']
    entry = f'''\n\n{TITLE}\n\nThe research decoder reconstructs the stock 897-byte Falcon public key from 870 bytes. The surrounding protocol must identify the encoding. A Bitcoin CompactSize prefix brings the key item to 873 bytes. Thirty groups each carry 17 coefficients in 231 bits. The final two coefficients use 28 bits. The decoder checks the two padding bits and requires each exceptional group to name the first occurrence of 12,288.\n\nOn one pinned Core pod CPU, decoding plus stock verification took {a:.4f}× ordinary verification for 12 keys with no exceptional group and {b:.4f}× for 12 keys with at least one. Each ratio is the median of 15 paired rounds with one disclosure per verification. The two panels deliberately have equal size. Their average would not estimate a wallet population. The checks cover public-key encoding and verification. Falcon signer memory, physical leakage and cross-CPU pricing remain open. SIT-BIP-0002 R6.26 retains its frozen charges.\n'''
    with tempfile.TemporaryDirectory(dir=draft.parent) as temp:
        candidate = Path(temp)/draft.name
        # Keep the Typst source beside the real draft so relative includes resolve.
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as f:
            src = Path(f.name); f.write(old + entry.encode())
        try:
            subprocess.run(['typst','compile','--root',str(ROOT),str(src),str(candidate.with_suffix('.pdf'))], cwd=ROOT, check=True)
            check(old == draft.read_bytes(), 'archival draft changed during compile')
            shutil.copymode(draft, src); os.replace(src, draft)
        finally:
            src.unlink(missing_ok=True)
    return 'added after private compile'


def main():
    parser = argparse.ArgumentParser(); parser.add_argument('--archive', action='store_true'); args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0)); os.sched_setaffinity(0, {cpu})
    proofs = prove(); pdfs = public_hashes()
    with tempfile.TemporaryDirectory() as temp:
        src = Path(temp)/'decoder.cpp'; so = src.with_suffix('.so'); src.write_text(NATIVE)
        subprocess.run(['g++','-std=c++14','-O3','-shared','-fPIC',str(src),'-o',str(so)], check=True)
        native = ct.CDLL(str(so)); native.decode.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_void_p]; native.decode.restype = ct.c_int
        controls = decoder_controls(native); results, version = measure(native)
    print(json.dumps({'status':'PASS','cpu':cpu,'liboqs':version,'z3_version':z3.get_version_string(),'z3':proofs,
                      'controls':controls,'panels':results,'payload_bytes':870,'framed_key_bytes':873,
                      'public_pdfs_verified':pdfs,'public_v07_sha256':PUBLIC,'archive':archive(results) if args.archive else 'replay only'}, sort_keys=True))


if __name__ == '__main__':
    main()
