"""Prove and measure an experimental ML-DSA-44 relay encoding. Run from repo root.

A stock signature has 2,336 leading bytes followed by an 84-byte hint. Flatten
its four rows into strictly increasing positions in [0,1023]. Encode the gaps
before those positions, excluding the positions themselves. Each gap is 8q+r.
Both modes send q zero bits and a one. Mode 0 sends r in three bits. Mode 1
uses lengths 2,2,3,3,4,4,4,4. Use mode 1 only when strictly shorter. Fields
are LSB-first and the last byte is zero-padded. Counts 77..80 use a one bit
and a two-bit offset. All other counts use a zero bit and seven count bits.
One mode bit follows. No length field or change to the stock signature.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import statistics
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
PREFIX = 2336
MARK = '// release-mldsa44-two-rice-hints-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def proofs():
    k, small, middle, large, q, rem = z3.Ints('k small middle large q rem')
    # q and rem are sums of individual quotients and remainders. Every legal
    # sequence satisfies these constraints, even when its last position <1023.
    domain = [k >= 0, k <= 80, small >= 0, middle >= 0, large >= 0,
              small + middle + large == k, q >= 0, rem >= 2*middle + 4*large,
              8*q + rem <= 1024-k]
    delta = large-small
    bits = z3.If(k >= 77, 4, 9) + 4*k + q + z3.If(delta < 0, delta, 0)
    def exclude(facts, counterexample, label):
        solver = z3.Solver()
        solver.add(*facts, counterexample)
        require(solver.check() == z3.unsat, label)
    exclude(domain, bits > 422, 'field exceeds 422 bits')
    exclude(domain + [k < 77], bits > 412, 'long count branch exceeds 412 bits')
    gap, prev = z3.Ints('gap prev')
    exclude([gap >= 0, prev >= -1, prev+gap+1 < 1024],
            z3.Or(prev+1+8*(gap/8)+gap%8 != prev+1+gap,
                  prev+1+gap <= prev), 'gap inverse or strict ordering')
    for r in range(8):
        value, width = low_code(r, True)
        for suffix in range(1 << (4-width)):
            word = value | (suffix << width)
            tag = word & 3
            decoded = tag if tag < 2 else (2+(word >> 2 & 1) if tag == 2 else 4+(word >> 2 & 3))
            require(decoded == r, 'low prefix ambiguity')


def low_code(r, adaptive):
    if not adaptive:
        return r, 3
    if r < 2:
        return r, 2
    if r < 4:
        return 2 + 4*(r-2), 3
    return 3 + 4*(r-4), 4


def encode(positions, flip=False):
    k = len(positions)
    require(k <= 80 and positions == sorted(set(positions)) and
            all(0 <= p < 1024 for p in positions), 'invalid positions')
    gaps = [p-last-1 for p, last in zip(positions, [-1]+positions)]
    residues = [g % 8 for g in gaps]
    adaptive = (sum(r >= 4 for r in residues) < sum(r < 2 for r in residues)) ^ flip
    word = 0
    used = 0
    def put(value, width):
        nonlocal word, used
        word |= value << used
        used += width
    put(int(k >= 77), 1)
    put(k-77 if k >= 77 else k, 2 if k >= 77 else 7)
    put(int(adaptive), 1)
    for g in gaps:
        quotient, r = divmod(g, 8)
        put(1 << quotient, quotient+1)
        put(*low_code(r, adaptive))
    return word.to_bytes((used+7)//8, 'little'), used


def stock_hint(positions):
    raw = bytearray(84)
    for i, p in enumerate(positions):
        raw[i] = p % 256
        raw[80+p//256] += 1
    for i in range(81, 84):
        raw[i] += raw[i-1]
    return bytes(raw)


def read_hint(raw):
    points = []
    start = 0
    for row, end in enumerate(raw[80:]):
        require(start <= end <= 80, 'stock row boundary')
        points.extend(256*row+p for p in raw[start:end])
        start = end
    require(points == sorted(set(points)) and stock_hint(points) == raw, 'stock canonical form')
    return points


def fixtures(folder):
    records, payments, labels = [], [], []
    def add(label, points):
        wire, bits = encode(points)
        other, _ = encode(points, flip=True)
        require(bits <= 422 and len(wire) <= 53, 'encoder exceeded proof')
        records.append(f'{wire.hex()} {other.hex()} {stock_hint(points).hex()} {bits}')
        labels.append(label)
        return len(records)-1
    for k in range(81):
        add(f'front/{k}', list(range(k)))
        add(f'back/{k}', list(range(1024-k, 1024)))
        add(f'spread/{k}', [i*1023//max(1,k-1) for i in range(k)])
        # Every remainder is 2, so the two modes tie. Put all available
        # quotient units into the first gap to exercise a long unary run.
        shift = 8*((1024-3*k)//8)
        points = [shift+3*i+2 for i in range(k)]
        add(f'long_quotient/{k}', points)
        if k == 80:
            require(points[-1] == 1023 and encode(points)[1] == 422, 'missing tight witness')
    signed_bytes = 0
    corpus = hashlib.sha256()
    for key_number in range(4):
        with oqs.Signature('ML-DSA-44') as signer:
            pk = signer.generate_keypair()
            for i in range(24):
                msg = hashlib.sha256(f'Sitoshi/two-rice/{key_number}/{i}'.encode()).digest()
                sig = signer.sign(msg)
                require(len(pk) == 1312 and len(sig) == 2420, 'stock dimensions')
                points = read_hint(sig[PREFIX:])
                index = add(f'signed/{key_number}/{i}', points)
                signed_bytes += PREFIX+len(encode(points)[0])
                corpus.update(pk+msg+sig)
                payments.append(f'{index} {pk.hex()} {msg.hex()} {sig.hex()}')
    (folder/'records').write_text('\n'.join(records)+'\n')
    (folder/'payments').write_text('\n'.join(payments)+'\n')
    return labels, signed_bytes, corpus.hexdigest()


NATIVE = r'''#include <oqs/oqs.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <memory>
#include <numeric>
#include <random>
#include <string>
#include <time.h>
#include <vector>
using B = uint8_t;
using Bytes = std::vector<B>;
static void check(bool ok, const char *why) {
    if (!ok) { std::fprintf(stderr, "%s\n", why); std::exit(1); }
}
static Bytes hex(const std::string &s) {
    check(s.size()%2 == 0, "odd hex length");
    Bytes out;
    for (size_t i=0; i<s.size(); i+=2) out.push_back(std::stoul(s.substr(i,2), nullptr, 16));
    return out;
}
static uint32_t peek(const B *buf, unsigned bit) {
    uint64_t word;
    std::memcpy(&word, buf+bit/8, sizeof(word));
#if __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
    word = __builtin_bswap64(word);
#endif
    return uint32_t(word >> (bit%8));
}
// Return consumed bytes, or zero on failure. Caller may pass the following
// record in the same span. Eight internal guard bytes make every load bounded.
__attribute__((noinline)) static unsigned decode(const B *src, size_t available, B *out) {
    B buf[53+8] = {};
    const unsigned n = std::min<size_t>(53,available);
    if (!n) return 0;
    std::memcpy(buf,src,n);
    uint32_t head = peek(buf,0);
    bool high = head & 1;
    unsigned k = high ? 77+((head>>1)&3) : ((head>>1)&127);
    if (!high && k>=77) return 0;
    unsigned bit = high ? 3 : 8;
    bool adaptive = (head >> bit++) & 1;
    int last = -1, delta = 0;
    std::memset(out,0,84);
    for (unsigned i=0; i<k; ++i) {
        unsigned q = 0;
        uint32_t word;
        for (;;) {
            if (bit >= 8*n) return 0;
            word = peek(buf,bit);
            if (word) break;
            q += 32; bit += 32;
            if (q > 127) return 0;
        }
        unsigned zeros = __builtin_ctz(word);
        q += zeros; bit += zeros+1;
        if (bit >= 8*n) return 0;
        word = peek(buf,bit);
        unsigned r = word & 7, width = 3;
        if (adaptive) {
            unsigned tag = word & 3;
            if (tag < 2) { r=tag; width=2; }
            else if (tag == 2) { r=2+((word>>2)&1); }
            else { r=4+((word>>2)&3); width=4; }
        }
        bit += width;
        last += 1+int(8*q+r);
        if (last >= 1024) return 0;
        delta += int(r>=4)-int(r<2);
        out[i] = B(last); ++out[80+last/256];
    }
    if (bit>8*n || adaptive!=(delta<0)) return 0;
    if ((bit%8) && (buf[bit/8] >> (bit%8))) return 0;
    for (unsigned row=1; row<4; ++row) out[80+row]+=out[79+row];
    return (bit+7)/8;
}
struct Record { Bytes stream, hint; unsigned length; };
struct Payment { Bytes pk,msg,sig; };
static uint64_t now() {
    timespec t; check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"CPU clock");
    return uint64_t(t.tv_sec)*1000000000+t.tv_nsec;
}
int main(int argc, char **argv) {
    check(argc==3,"records and payments required");
    std::ifstream records(argv[1]), payments(argv[2]);
    std::vector<Record> cases;
    std::vector<Payment> signed_cases;
    std::string a,b,c; unsigned bits,index;
    B out[84];
    while (records >> a >> b >> c >> bits) {
        Bytes wire=hex(a), other=hex(b), expected=hex(c);
        unsigned n=wire.size();
        check(expected.size()==84 && n==(bits+7)/8,"fixture dimensions");
        check(decode(wire.data(),n,out)==n && !std::memcmp(out,expected.data(),84),"isolated field");
        check(!decode(wire.data(),n-1,out),"truncation accepted");
        check(!decode(other.data(),other.size(),out),"alternate mode accepted");
        if (bits%8) {
            wire.back() ^= 128;
            check(!decode(wire.data(),n,out),"nonzero padding accepted");
            wire.back() ^= 128;
        }
        wire.resize(n+53,0xff);
        check(decode(wire.data(),wire.size(),out)==n && !std::memcmp(out,expected.data(),84),"field boundary");
        cases.push_back({wire,expected,n});
    }
    auto alg=std::unique_ptr<OQS_SIG,decltype(&OQS_SIG_free)>(OQS_SIG_new("ML-DSA-44"),OQS_SIG_free);
    check(bool(alg) && alg->length_public_key==1312 && alg->length_signature==2420,"liboqs ML-DSA-44");
    while (payments >> index >> a >> b >> c) {
        Payment p{hex(a),hex(b),hex(c)};
        check(p.pk.size()==1312 && p.sig.size()==2420 && p.msg.size()==32,"payment dimensions");
        const auto &r=cases.at(index);
        Bytes restored(p.sig.begin(),p.sig.begin()+2336);
        check(decode(r.stream.data(),r.stream.size(),out)==r.length,"signed field length");
        restored.insert(restored.end(),out,out+84);
        check(restored==p.sig,"restored signature");
        auto verify=[&]() { return OQS_SIG_verify(alg.get(),p.msg.data(),32,restored.data(),2420,p.pk.data()); };
        check(verify()==OQS_SUCCESS,"stock verification");
        p.msg[0]^=1; check(verify()!=OQS_SUCCESS,"changed message"); p.msg[0]^=1;
        signed_cases.push_back(std::move(p));
    }
    check(cases.size()==420 && signed_cases.size()==96,"corpus size");
    std::vector<unsigned> order(cases.size()); std::iota(order.begin(),order.end(),0);
    std::mt19937 shuffle(2467);
    auto time_stock=[&](unsigned round) {
        uint64_t start=now();
        for (unsigned i=0;i<192;++i) {
            const auto &p=signed_cases[(i+round)%signed_cases.size()];
            check(OQS_SIG_verify(alg.get(),p.msg.data(),32,p.sig.data(),2420,p.pk.data())==OQS_SUCCESS,"timed stock");
        }
        auto elapsed=now()-start;
        std::printf("V %u %.9f\n",round,double(elapsed)/192);
    };
    for (unsigned round=0;round<9;++round) {
        std::shuffle(order.begin(),order.end(),shuffle);
        if (!(round%2)) time_stock(round);
        for (auto j:order) {
            auto &r=cases[j]; unsigned sum=0;
            uint64_t start=now();
            for (unsigned rep=0;rep<512;++rep) {
                asm volatile("" ::: "memory");
                sum+=decode(r.stream.data(),r.stream.size(),out);
            }
            auto elapsed=now()-start;
            check(sum==512*r.length && !std::memcmp(out,r.hint.data(),84),"timed decode");
            std::printf("D %u %u %.9f\n",round,j,double(elapsed)/512);
        }
        if (round%2) time_stock(round);
    }
}
'''


def native(folder, labels):
    cpp, exe = folder/'measure.cpp', folder/'measure'
    cpp.write_text(NATIVE)
    try:
        flags = shlex.split(subprocess.check_output(['pkg-config','--cflags','--libs','liboqs'], text=True))
    except (FileNotFoundError, subprocess.CalledProcessError):
        flags = ['-loqs']
    subprocess.run(['g++','-std=c++17','-O3',str(cpp),'-o',str(exe),*flags,'-lcrypto','-lm','-pthread'], check=True)
    output = subprocess.check_output([str(exe),str(folder/'records'),str(folder/'payments')], text=True)
    stock, times = {}, {label:{} for label in labels}
    for line in output.splitlines():
        parts = line.split()
        if parts[0] == 'V':
            stock[int(parts[1])] = float(parts[2])
        else:
            require(parts[0] == 'D', 'unexpected timing line')
            times[labels[int(parts[2])]][int(parts[1])] = float(parts[3])
    rounds = set(range(9))
    require(set(stock) == rounds and all(set(v) == rounds for v in times.values()), 'missing timing rounds')
    require(min(stock.values()) > 0 and all(min(v.values()) > 0 for v in times.values()), 'invalid CPU time')
    medians = {label:statistics.median(v.values()) for label,v in times.items()}
    worst = max(medians, key=medians.get)
    baseline = statistics.median(stock.values())
    ratio = medians[worst]/baseline
    return {'slowest_fixture':worst, 'slowest_median_ns':medians[worst], 'stock_median_ns':baseline,
            'decode_share':ratio, 'within_tested_budget':ratio <= 0.05,
            'stock_rounds_ns':stock, 'slowest_fixture_rounds_ns':times[worst]}


def archive_checks():
    replay = ROOT/'specs/drafts/sit_bip_0002_r7_2_self_delimiting_ef_record.py'
    run = subprocess.run([sys.executable,str(replay)], cwd=ROOT, text=True, capture_output=True)
    require(run.returncode == 0, 'R7.2 replay failed: '+(run.stdout+run.stderr)[-1500:])
    lines = [s for s in run.stdout.splitlines() if 'PASS: SIT-BIP-0002 R7.2' in s]
    require(any(all(x in s for x in ('2393','288','96','20/20')) for s in lines), 'R7.2 receipt mismatch')
    releases = ROOT/'specs/releases'
    checked = {}
    for line in (releases/'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        name = re.search(r'Sitoshi-PQ-BTC-v\d+\.\d+\.pdf\b',line)
        digest = re.search(r'\b[0-9a-fA-F]{64}\b',line)
        require(name and digest, 'unrecognized manifest entry')
        name = name.group()
        actual = hashlib.sha256((releases/name).read_bytes()).hexdigest()
        require(actual == digest.group().lower() and name not in checked, 'manifest mismatch '+name)
        checked[name] = actual
    require(set(checked) == {p.name for p in releases.glob('*.pdf')}, 'manifest coverage')
    require(checked.get('Sitoshi-PQ-BTC-v1.3.pdf') == '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8', 'v1.3 digest')
    return lines[-1], len(checked)


def update_draft(t, signed_bytes, corpus):
    draft = ROOT/'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    if MARK.encode() in original:
        return 'first verified run already archived'
    disposition = 'met' if t['within_tested_budget'] else 'exceeded'
    entry = f'''\n\n{MARK}
== ML-DSA-44 relay coding with two Rice remainder codes

The proposed record carries 2,336 stock signature bytes and a self-delimiting hint field. An encoder selects the shorter of two remainder codes and uses the fixed-width code on ties. Z3 bounded the field at 422 bits. An 80-hint fixture reached the bound, giving a maximum record of 2,389 bytes. R7.2 replayed at 2,393 bytes. The Turn 2467 rank-subtracted Elias–Fano experiment reached 2,391 bytes. These alternatives affect relay serialization only.

On one pinned core, the decoder restored all 96 signed records byte for byte. Their combined relay size was {signed_bytes:,} bytes. Across 324 constructed layouts and 96 signed fields, the slowest median was {t['slowest_median_ns']:.2f} ns. Stock signature verification took {t['stock_median_ns']:.2f} ns at the median. The resulting {100*t['decode_share']:.2f}% share {disposition} the 5% budget on the tested inputs. The Z3 bound covers every legal hint. The timing sample covers the measured layouts and host. Corpus SHA-256: #raw("{corpus}").

For verifier memory accounting, RT-TMS.1 measured the Turn 2464 schedule at 300,032 bytes of caller-visible polynomial storage for 32 payments. Its sequential control used 29,696 bytes. Turn 2469 removed the 1,024-byte matrix coefficient buffer and measured a paired median saving of 49,564 ns at 32 payments against its buffered kernel. Total live storage for the direct schedule requires separate accounting.
'''
    with tempfile.TemporaryDirectory(dir=draft.parent) as stage:
        # Put the Typst input alongside the draft so relative includes resolve.
        fd, temp = tempfile.mkstemp(dir=draft.parent, suffix='.typ')
        tmp = Path(temp)
        try:
            with os.fdopen(fd,'wb') as f:
                f.write(original+entry.encode('utf-8'))
            subprocess.run(['typst','compile','--root',str(ROOT),str(tmp),str(Path(stage)/'preview.pdf')], cwd=ROOT, check=True)
            tmp.chmod(draft.stat().st_mode)
            require(draft.read_bytes() == original, 'archival draft changed during compilation')
            os.replace(tmp,draft)
        finally:
            tmp.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0,{core})
    proofs()
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        labels, signed_bytes, corpus = fixtures(folder)
        timing = native(folder,labels)
    replay, count = archive_checks()
    draft = update_draft(timing,signed_bytes,corpus) if args.archive else 'verification only'
    print(json.dumps({'status':'PASS','core':core,'max_bits':422,'max_record_bytes':2389,
                      'constructed_layouts':324,'stock_signatures_restored':96,'changed_messages_rejected':96,
                      'signed_stream_bytes':signed_bytes,'corpus_sha256':corpus,'timing':timing,
                      'original_replay':replay,'public_pdfs_verified':count,'draft':draft}))


if __name__ == '__main__':
    main()
