"""Measure the decoder omitted from the T2223 radix-8 charge model.

Run from the repository root. The default invocation creates a receipt after
checking the native outputs. --replay checks its public fixtures in a new
native process. This is a decoder benchmark, not a full 0414 verifier.
"""
import argparse
import functools
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import tempfile


DATA = Path('benchmarks/winternitz_0414_native_unrank_cost.json')
SOURCE = Path(__file__).resolve()
N = 256
L = 100
CAP = 7
DEFICIT = 159
LIMIT = 1 << 240
REPEATS = 3
MODES = ('linear', 'prefix', 'mldsa44')
ORDERS = list(itertools.permutations(MODES))
TAG = hashlib.sha256(b'SIT0414/enc').digest()
FLAGS = ['-std=c++11', '-O3', '-I/usr/local/include', '-L/usr/local/lib', '-loqs', '-lcrypto', '-lm', '-pthread']


NATIVE = r'''
#include <oqs/oqs.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <time.h>
#include <vector>

namespace {
const int L = 100, D = 159, N = 256, reps = 3;
struct Word { uint64_t limb[4]; };
Word ways[L][D+1], cumulative[L][D+1];
static_assert(sizeof(Word) == 32, "unexpected word layout");
using Digits = std::array<uint8_t,L>;
void need(bool ok, const char* reason) { if (!ok) throw std::runtime_error(reason); }
int cmp(const Word& a, const Word& b) {
    for (int i=3; i>=0; --i) {
        if (a.limb[i] < b.limb[i]) return -1;
        if (a.limb[i] > b.limb[i]) return 1;
    }
    return 0;
}
Word add(const Word& a, const Word& b) {
    Word out{};
    uint64_t carry = 0;
    for (int i=0; i<4; ++i) {
        __uint128_t sum = (__uint128_t)a.limb[i] + b.limb[i] + carry;
        out.limb[i] = (uint64_t)sum;
        carry = (uint64_t)(sum >> 64);
    }
    need(!carry, "coefficient overflow");
    return out;
}
Word sub(const Word& a, const Word& b) {
    Word out{};
    uint64_t borrow = 0;
    for (int i=0; i<4; ++i) {
        out.limb[i] = a.limb[i] - b.limb[i] - borrow;
        borrow = a.limb[i] < b.limb[i] || (borrow && a.limb[i] == b.limb[i]);
    }
    need(!borrow, "rank underflow");
    return out;
}
void init() {
    ways[0][0].limb[0] = 1;
    for (int n=0; n<L; ++n) {
        Word prefix{};
        for (int k=0; k<=D; ++k) {
            if (n) for (int v=0; v<=std::min(7,k); ++v)
                ways[n][k] = add(ways[n][k], ways[n-1][k-v]);
            prefix = add(prefix, ways[n][k]);
            cumulative[n][k] = prefix;
        }
    }
}
// In ascending digit order the child deficits are k-7,...,k.
// A cumulative row allows one offset addition and a first-greater search.
__attribute__((noinline)) Digits decode(Word rank, bool binary) {
    Digits digits{};
    int k = D;
    for (int i=0; i<L; ++i) {
        const int n = L-1-i, first = k-7;
        int child = std::max(0, first);
        if (binary) {
            Word target = rank;
            if (child) target = add(target, cumulative[n][child-1]);
            int hi = k;
            while (child < hi) {
                int mid = child + (hi-child)/2;
                if (cmp(cumulative[n][mid], target) > 0) hi = mid;
                else child = mid+1;
            }
            need(cmp(cumulative[n][child], target)>0, "prefix rank outside layer");
            rank = child ? sub(target, cumulative[n][child-1]) : target;
        } else {
            while (child <= k && cmp(rank, ways[n][child]) >= 0) {
                rank = sub(rank, ways[n][child]);
                ++child;
            }
            need(child <= k, "linear rank outside layer");
        }
        digits[i] = uint8_t(child-first);
        k = child;
    }
    need(k==0 && cmp(rank, Word{})==0, "nonzero rank remainder");
    return digits;
}
void read_bytes(std::istream& in, uint8_t* dest, size_t size) {
    in.read(reinterpret_cast<char*>(dest), size);
    need(bool(in), "truncated public fixture");
}
struct Case { Word rank; Digits expected; };
Case read_case(std::istream& in) {
    Case c{};
    std::array<uint8_t,30> be;
    read_bytes(in, be.data(), be.size());
    for (int i=0; i<30; ++i) c.rank.limb[i/8] |= uint64_t(be[29-i]) << (8*(i%8));
    read_bytes(in, c.expected.data(), L);
    need(decode(c.rank,false)==c.expected && decode(c.rank,true)==c.expected, "digit oracle mismatch");
    return c;
}
struct Payment { Case c; std::array<uint8_t,32> msg; std::array<uint8_t,1312> pk; std::array<uint8_t,2420> sig; };
bool verify(const OQS_SIG* ctx, const Payment& p) {
    return OQS_SIG_verify(ctx,p.msg.data(),p.msg.size(),p.sig.data(),p.sig.size(),p.pk.data()) == OQS_SUCCESS;
}
uint64_t now() {
    timespec t{};
    need(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0, "thread CPU clock");
    return uint64_t(t.tv_sec)*1000000000ULL + t.tv_nsec;
}
void run(const char* file, int edges) {
    init();
    OQS_SIG* ctx = OQS_SIG_new("ML-DSA-44");
    need(ctx && ctx->length_public_key==1312 && ctx->length_signature==2420, "ML-DSA-44 ABI");
    std::ifstream in(file,std::ios::binary);
    std::vector<Payment> payments(N);
    for (auto& p : payments) {
        p.c = read_case(in);
        read_bytes(in,p.msg.data(),p.msg.size());
        read_bytes(in,p.pk.data(),p.pk.size());
        read_bytes(in,p.sig.data(),p.sig.size());
        need(verify(ctx,p), "positive signature control");
        p.msg[0] ^= 1;
        need(!verify(ctx,p), "changed-payment control");
        p.msg[0] ^= 1;
    }
    for (int i=0; i<edges; ++i) read_case(in);
    need(in.peek()==std::char_traits<char>::eof(), "trailing public fixture");
    std::array<int,3> order{{0,1,2}};
    const char* names[] = {"linear", "prefix", "mldsa44"};
    unsigned round = 0;
    do {
        for (int mode : order) {
            uint64_t check=0, expected=0;
            const uint64_t start=now();
            for (int r=0; r<reps; ++r) for (int j=0; j<N; ++j) {
                const Payment& p = payments[(j+round*31+r*17)%N];
                if (mode==2) check += verify(ctx,p);
                else check += decode(p.c.rank,mode==1)[(j+r)%L];
            }
            const uint64_t elapsed=now()-start;
            for (int r=0; r<reps; ++r) for (int j=0; j<N; ++j)
                expected += mode==2 ? 1 : payments[(j+round*31+r*17)%N].c.expected[(j+r)%L];
            need(check==expected && elapsed>0, "timed checksum");
            std::cout << round << ' ' << names[mode] << ' ' << elapsed << '\n';
        }
        ++round;
    } while (std::next_permutation(order.begin(),order.end()));
    std::cout << "OQS " << OQS_version() << "\nTABLE " << sizeof(ways) << ' ' << sizeof(cumulative) << '\n';
    OQS_SIG_free(ctx);
}
}
int main(int argc, char** argv) {
    try { need(argc==3,"arguments"); run(argv[1],std::stoi(argv[2])); }
    catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
    return 0;
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


@functools.lru_cache(None)
def count(n, deficit):
    """Independent coefficient via inclusion-exclusion, using Python integers."""
    if deficit < 0 or deficit > CAP * n:
        return 0
    if n == 0:
        return int(deficit == 0)
    return sum((-1)**j * math.comb(n, j) * math.comb(deficit-8*j+n-1, n-1)
               for j in range(min(n, deficit//8)+1))


def oracle(rank):
    k = DEFICIT
    original = rank
    digits = []
    for n in reversed(range(L)):
        for digit in range(8):
            child = k-CAP+digit
            size = count(n, child)
            if rank < size:
                digits.append(digit)
                k = child
                break
            rank -= size
        else:
            raise ValueError('rank outside layer')
    require(k == rank == 0 and sum(digits) == L*CAP-DEFICIT, 'oracle terminal state')
    k = DEFICIT
    recovered = 0
    for i, digit in enumerate(digits):
        recovered += sum(count(L-i-1, k-CAP+d) for d in range(digit))
        k -= CAP-digit
    require(recovered == original, 'inverse rank')
    return bytes(digits)


def boundary_ranks():
    values = {0, 1, LIMIT-1}
    for bit in (64, 128, 192, 239):
        values.update((1 << bit)+d for d in (-1, 0, 1))
    # Straddle every first- and second-digit branch inside the 240-bit domain.
    offset = 0
    for a, b in itertools.product(range(8), repeat=2):
        offset += count(L-2, DEFICIT-2*CAP+a+b)
        values.update(x for x in (offset-1, offset, offset+1) if 0 <= x < LIMIT)
    require(offset == count(L, DEFICIT) >= LIMIT, 'rank capacity')
    return sorted(values)


def make_payments():
    import oqs
    rows = []
    for i in range(N):
        msg = hashlib.sha256(b'Sitoshi/decoder/payment/' + i.to_bytes(4, 'big')).digest()
        with oqs.Signature('ML-DSA-44') as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
        # A fixture for the 32-byte root input. No 0414 signing key is needed.
        root = hashlib.sha256(b'Sitoshi/decoder/root/' + pk).digest()
        rows.append([msg.hex(), root.hex(), pk.hex(), sig.hex()])
    return rows


def fixture(rows):
    require(len(rows) == N, 'wrong number of payments')
    require(len({r[0] for r in rows}) == len({r[2] for r in rows}) == N, 'duplicate digest or key')
    raw = bytearray()
    for i, row in enumerate(rows):
        msg, root, pk, sig = map(bytes.fromhex, row)
        require(msg == hashlib.sha256(b'Sitoshi/decoder/payment/' + i.to_bytes(4, 'big')).digest(), 'digest')
        require(root == hashlib.sha256(b'Sitoshi/decoder/root/' + pk).digest(), 'fixture root')
        require((len(pk), len(sig)) == (1312, 2420), 'wire lengths')
        rank = hashlib.sha256(TAG + TAG + root + msg).digest()[:30]
        raw.extend(rank + oracle(int.from_bytes(rank, 'big')) + msg + pk + sig)
    edges = boundary_ranks()
    for rank in edges:
        raw.extend(rank.to_bytes(30, 'big') + oracle(rank))
    return raw, edges


def summarize(samples):
    require(len(samples) == len(ORDERS), 'round count')
    for row, order in zip(samples, ORDERS):
        require(row['order'] == list(order), 'timing order')
        times = row['batch_thread_ns']
        require(set(times) == set(MODES) and all(type(v) is int and v > 0 for v in times.values()), 'timing data')
    return {mode: {'median_us_per_payment': statistics.median(r['batch_thread_ns'][mode] for r in samples)/(1000*N*REPEATS),
                   'median_paired_ratio_to_mldsa44': statistics.median(r['batch_thread_ns'][mode]/r['batch_thread_ns']['mldsa44'] for r in samples)} for mode in MODES}


def run_native(raw, edges):
    compiler = shutil.which('g++')
    require(compiler, 'g++ unavailable')
    with tempfile.TemporaryDirectory() as directory:
        base = Path(directory)
        src, binary, inputs = (base / x for x in ('decode.cpp', 'decode', 'public.bin'))
        src.write_text(NATIVE, encoding='utf-8')
        inputs.write_bytes(raw)
        subprocess.run([compiler, str(src), '-o', str(binary), *FLAGS], check=True, timeout=60)
        proc = subprocess.run([str(binary), str(inputs), str(len(edges))], check=True, stdout=subprocess.PIPE, text=True, timeout=90)
    lines = proc.stdout.splitlines()
    require(len(lines) == 3*len(ORDERS)+2, 'incomplete native receipt')
    samples = []
    for i, order in enumerate(ORDERS):
        times = {}
        for j, mode in enumerate(order):
            number, name, duration = lines[3*i+j].split()
            require((int(number), name) == (i, mode), 'native mode/order mismatch')
            times[mode] = int(duration)
        samples.append({'order': list(order), 'batch_thread_ns': times})
    require(lines[-2].startswith('OQS ') and lines[-1] == 'TABLE 512000 512000', 'native metadata')
    return samples, lines[-2][4:], subprocess.check_output([compiler, '--version'], text=True).splitlines()[0]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'affinity')
    source_hash = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    if args.replay:
        saved = json.loads(DATA.read_text(encoding='utf-8'))
        require(saved['source_sha256'] == source_hash and saved['summary'] == summarize(saved['rounds']), 'archived source or summary mismatch')
        rows = saved['payments_msg_root_pk_sig_hex']
    else:
        rows = make_payments()
    raw, edges = fixture(rows)
    fingerprint = hashlib.sha256(raw).hexdigest()
    if args.replay:
        require(saved['public_fixture_sha256'] == fingerprint and saved['boundary_ranks'] == [str(r) for r in edges], 'archived fixture mismatch')
    samples, oqs_version, compiler = run_native(raw, edges)
    summary = summarize(samples)
    if not args.replay:
        receipt = {'schema': 1, 'source_sha256': source_hash, 'public_fixture_sha256': fingerprint,
                   'payments_msg_root_pk_sig_hex': rows, 'boundary_ranks': [str(r) for r in edges],
                   'profile': {'radix': 8, 'openings': L, 'digit_sum': L*CAP-DEFICIT, 'rank_bits': 240},
                   'clock': 'CLOCK_THREAD_CPUTIME_ID', 'logical_cpu': cpu, 'platform': platform.platform(),
                   'cpu_model': next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), 'unreported'),
                   'compiler': compiler, 'flags': FLAGS, 'liboqs': oqs_version,
                   'payments_per_round_per_mode': N*REPEATS, 'lookup_bytes_per_decoder': 512000,
                   'rounds': samples, 'summary': summary,
                   'scope': 'Warm native rank decoding and full ML-DSA-44 verification. Rank inputs use synthetic roots. Decoder timings exclude the key-bound hash, Winternitz chains, commitment check and table initialization. Each decoder reads its own table. Both tables reside in the process. No Core execution or WU repricing.',
                   'replay_cmd': 'python3 implementation/consensus/winternitz_0414_native_unrank_cost.py --replay'}
        DATA.parent.mkdir(exist_ok=True)
        with tempfile.NamedTemporaryFile('w', dir=DATA.parent, delete=False, encoding='utf-8') as out:
            pending = Path(out.name)
            try:
                json.dump(receipt, out, separators=(',', ':'), allow_nan=False)
                out.write('\n')
            except BaseException:
                out.close()
                pending.unlink(missing_ok=True)
                raise
        try:
            require(json.loads(pending.read_text(encoding='utf-8')) == receipt, 'dataset serialization')
            os.replace(pending, DATA)
        finally:
            pending.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'replay': args.replay, 'public_fixture_sha256': fingerprint,
                      'dataset': str(DATA), 'dataset_sha256': hashlib.sha256(DATA.read_bytes()).hexdigest(),
                      'positive_controls': N, 'changed_digest_rejections': N, 'boundary_ranks': len(edges),
                      'summary_this_run': summary}, sort_keys=True))


if __name__ == '__main__':
    main()
