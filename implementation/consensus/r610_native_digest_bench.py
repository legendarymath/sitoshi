"""Native BIP341 and SIT-BIP-0002 R6.10 digest differential. Run with --receipt PATH to archive a passing run."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shlex
import statistics
import struct
import subprocess
import tempfile

import oqs


CPP = r'''
#include <openssl/sha.h>
#include <oqs/oqs.h>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <memory>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Bytes = std::vector<unsigned char>;
using Clock = std::chrono::steady_clock;
void check(bool ok, const char* why) { if (!ok) throw std::runtime_error(why); }
void append(Bytes& dst, const Bytes& v) { dst.insert(dst.end(), v.begin(), v.end()); }
void le(Bytes& dst, uint64_t n, unsigned width) {
    for (unsigned i = 0; i < width; ++i) { dst.push_back(n & 255); n >>= 8; }
}
int digit(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    throw std::runtime_error("hex_digit");
}
Bytes unhex(const std::string& s) {
    if (s == "-") return {};
    check(s.size() % 2 == 0, "hex_length");
    Bytes v;
    for (size_t i = 0; i < s.size(); i += 2) v.push_back((digit(s[i]) << 4) | digit(s[i+1]));
    return v;
}
std::string hex(const Bytes& b) {
    static const char d[] = "0123456789abcdef";
    std::string s;
    for (auto c : b) { s += d[c >> 4]; s += d[c & 15]; }
    return s;
}
Bytes sha(const Bytes& b) {
    Bytes out(SHA256_DIGEST_LENGTH);
    SHA256(b.data(), b.size(), out.data());
    return out;
}
struct Reader {
    const Bytes& b;
    size_t pos = 0;
    size_t left() const { return b.size() - pos; }
    Bytes take(size_t n) {
        check(n <= left(), "truncated");
        auto first = b.begin() + pos;
        pos += n;
        return Bytes(first, first + n);
    }
    uint64_t count() {
        check(left() > 0, "truncated");
        unsigned prefix = b[pos++];
        if (prefix < 253) return prefix;
        unsigned width = prefix == 253 ? 2 : prefix == 254 ? 4 : 8;
        check(left() >= width, "truncated");
        uint64_t v = 0;
        for (unsigned i = 0; i < width; ++i) v |= uint64_t(b[pos++]) << (8*i);
        check(v >= (width == 2 ? 253ULL : width == 4 ? 65536ULL : 4294967296ULL), "noncanonical_size");
        return v;
    }
    Bytes script() {
        size_t start = pos;
        uint64_t n = count();
        check(n <= left(), "truncated");
        pos += static_cast<size_t>(n);
        return Bytes(b.begin() + start, b.begin() + pos);
    }
};
struct Input { Bytes point, seq, amount, script; };
struct Context {
    Bytes tx, coins, annex, leaf, commitment, pub, sig;
    uint32_t index, codesep;
    unsigned ht, alg;
};
Bytes digest(const Context& c) {
    check(c.ht == 0 || (c.ht >= 1 && c.ht <= 3) || (c.ht >= 129 && c.ht <= 131), "hash_type");
    bool pq = !c.leaf.empty();
    check(pq ? c.leaf.size() == 32 && c.commitment.size() == 32 && c.alg <= 255 : c.commitment.empty(), "extension");
    check(c.annex.empty() || c.annex.front() == 0x50, "annex_prefix");
    Reader tx{c.tx}, coins{c.coins};
    Bytes version = tx.take(4);
    uint64_t ni = tx.count();
    check(ni && ni <= tx.left()/41 && c.index < ni, "input_index_or_count");
    check(coins.count() == ni, "spent_count");
    std::vector<Input> ins;
    Bytes points, amounts, scripts, sequences;
    for (uint64_t i = 0; i < ni; ++i) {
        Input in;
        in.point = tx.take(36);
        tx.script();
        in.seq = tx.take(4);
        in.amount = coins.take(8);
        in.script = coins.script();
        append(points, in.point); append(amounts, in.amount);
        append(scripts, in.script); append(sequences, in.seq);
        ins.push_back(std::move(in));
    }
    check(coins.left() == 0, "spent_trailing");
    uint64_t no = tx.count();
    check(no <= tx.left()/9, "output_count");
    Bytes outputs, selected;
    for (uint64_t i = 0; i < no; ++i) {
        Bytes out = tx.take(8);
        append(out, tx.script());
        if (i == c.index) selected = out;
        append(outputs, out);
    }
    Bytes lock = tx.take(4);
    check(tx.left() == 0, "tx_trailing");
    static const Bytes tag = sha(Bytes{'T','a','p','S','i','g','h','a','s','h'});
    Bytes msg = tag;
    append(msg, tag);
    msg.push_back(0); msg.push_back(c.ht);
    append(msg, version); append(msg, lock);
    const bool acp = c.ht & 128;
    const unsigned base = c.ht == 0 ? 1 : c.ht & 3;
    if (!acp) {
        append(msg, sha(points)); append(msg, sha(amounts));
        append(msg, sha(scripts)); append(msg, sha(sequences));
    }
    if (base == 1) append(msg, sha(outputs));
    msg.push_back((pq ? 4 : 0) + !c.annex.empty());
    if (acp) {
        const auto& in = ins[c.index];
        append(msg, in.point); append(msg, in.amount); append(msg, in.script); append(msg, in.seq);
    } else le(msg, c.index, 4);
    if (!c.annex.empty()) {
        Bytes ann;
        uint64_t n = c.annex.size();
        if (n < 253) le(ann, n, 1);
        else {
            unsigned width = n <= 65535 ? 2 : n <= UINT32_MAX ? 4 : 8;
            ann.push_back(width == 2 ? 253 : width == 4 ? 254 : 255);
            le(ann, n, width);
        }
        append(ann, c.annex); append(msg, sha(ann));
    }
    if (base == 3) { check(c.index < no, "single_no_output"); append(msg, sha(selected)); }
    if (pq) {
        append(msg, c.leaf); msg.push_back(0); le(msg, c.codesep, 4);
        msg.push_back(c.alg); append(msg, c.commitment);
    }
    return sha(msg);
}
int main() {
    std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)> verifier(OQS_SIG_new("ML-DSA-44"), OQS_SIG_free);
    if (!verifier) { std::cerr << "ML-DSA-44 unavailable\n"; return 2; }
    std::string line;
    while (std::getline(std::cin, line)) {
        try {
            std::istringstream row(line);
            std::string tx, coins, annex, leaf, commitment, pub, sig, extra;
            Context c{};
            unsigned reps;
            check(bool(row >> tx >> coins >> c.index >> c.ht >> annex >> leaf >> c.codesep >> c.alg >> commitment >> pub >> sig >> reps) && !(row >> extra), "record");
            check(reps > 0 && reps <= 10000, "repetitions");
            c.tx=unhex(tx); c.coins=unhex(coins); c.annex=unhex(annex); c.leaf=unhex(leaf);
            c.commitment=unhex(commitment); c.pub=unhex(pub); c.sig=unhex(sig);
            bool verify = !c.pub.empty();
            check(verify ? c.pub.size() == verifier->length_public_key && c.sig.size() == verifier->length_signature : c.sig.empty(), "signature_shape");
            Bytes d;
            int good = -1;
            auto start = Clock::now();
            for (unsigned i = 0; i < reps; ++i) {
                d = digest(c);
                if (verify) good = OQS_SIG_verify(verifier.get(), d.data(), d.size(), c.sig.data(), c.sig.size(), c.pub.data()) == OQS_SUCCESS;
            }
            auto ns = std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now()-start).count();
            std::cout << hex(d) << ' ' << good << ' ' << ns << '\n';
        } catch (const std::exception& e) { std::cout << "error " << e.what() << '\n'; }
    }
}
'''


def h(data):
    return hashlib.sha256(data).digest()


def u32(n):
    return struct.pack('<I', n)


def cs(n):
    if n < 253:
        return bytes([n])
    for ceiling, prefix, fmt in [(65535, 253, '<H'), (2**32-1, 254, '<I'), (2**64-1, 255, '<Q')]:
        if n <= ceiling:
            return bytes([prefix]) + struct.pack(fmt, n)
    raise ValueError(n)


def field(b):
    return cs(len(b)) + b


# The oracle starts with typed fixture fields. The C++ implementation receives only wire bytes.
POINTS = tuple(h(bytes([i])) + u32(17+i) for i in range(3))
SEQS = tuple(u32(0xfffffffc+i) for i in range(3))
SCRIPTS = (b'\x51', b'\x51\x20'+h(b'receive'), b'\x61'*253)
AMOUNTS = (31000, 32001, 33002)
OUTS = (struct.pack('<Q', 40000)+field(b'\x51'), struct.pack('<Q', 52000)+field(b'\x51\x20'+h(b'change')))
LEAF, COMMIT = h(b'fixture leaf'), h(b'fixture commitment')
VERSION, LOCK = u32(2), u32(501)
TAPTAG = h(b'TapSighash') * 2


def serialize(amounts, outs):
    inputs = [p + field(b'') + s for p, s in zip(POINTS, SEQS)]
    tx = VERSION + cs(len(inputs)) + b''.join(inputs) + cs(len(outs)) + b''.join(outs) + LOCK
    coins = cs(len(amounts)) + b''.join(struct.pack('<Q', a)+field(s) for a, s in zip(amounts, SCRIPTS))
    return tx, coins


def oracle(ht, annex, pq, amounts, outs, index=1, codesep=19):
    kind = (ht & 3) or 1
    acp = bool(ht & 128)
    values = tuple(struct.pack('<Q', a) for a in amounts)
    scripts = tuple(map(field, SCRIPTS))
    parts = [TAPTAG, bytes([0, ht]), VERSION, LOCK]
    if not acp:
        parts.extend(h(b''.join(group)) for group in (POINTS, values, scripts, SEQS))
    if kind == 1:
        parts.append(h(b''.join(outs)))
    parts.append(bytes([4*int(pq) + int(bool(annex))]))
    if acp:
        parts.extend(group[index] for group in (POINTS, values, scripts, SEQS))
    else:
        parts.append(u32(index))
    if annex:
        parts.append(h(field(annex)))
    if kind == 3:
        parts.append(h(outs[index]))
    if pq:
        parts.extend([LEAF, b'\0', u32(codesep), b'\x01', COMMIT])
    return h(b''.join(parts))


def build(directory):
    compiler = shlex.split(os.environ.get('CXX', 'g++'))
    for flag in ('-std=c++20', '-std=c++2a'):
        probe = subprocess.run(compiler+[flag, '-x', 'c++', '-fsyntax-only', '-'], input='int main() {}', text=True, capture_output=True)
        if probe.returncode == 0:
            break
    else:
        raise RuntimeError('No C++20 compiler mode: '+probe.stderr)
    # Match the library that generated the signature, including non-system liboqs installs.
    paths = [line.split(maxsplit=5)[-1].strip() for line in Path('/proc/self/maps').read_text().splitlines() if '/liboqs.so' in line]
    libs = sorted({Path(p).resolve() for p in paths if Path(p).is_file()})
    if len(libs) != 1:
        raise RuntimeError(f'Expected one mapped liboqs shared library, found {libs}')
    lib = libs[0]
    src, exe = directory/'native.cpp', directory/'native'
    src.write_text(CPP)
    includes = [str(d/'include') for d in lib.parents if (d/'include/oqs/oqs.h').is_file()]
    cmd = compiler+[flag, '-O2'] + ['-I'+p for p in includes] + [str(src), str(lib), '-lcrypto', '-Wl,-rpath,'+str(lib.parent), '-o', str(exe)]
    subprocess.run(cmd, check=True)
    version = subprocess.check_output(compiler+['--version'], text=True).splitlines()[0]
    return exe, {'compiler': version, 'standard_flag': flag, 'optimization': '-O2', 'liboqs_file': lib.name, 'liboqs_sha256': h(lib.read_bytes()).hex()}


def run(exe, signer, pk):
    requests, expected, samples = [], [], {}
    tx, coins = serialize(AMOUNTS, OUTS)

    def add(name, wire, spent, ht=0, annex=b'', pq=True, index=1, codesep=19, sig=b'', want=None, verdict=-1, error=None, group=None):
        reps = 64 if group else 1
        raw = [wire.hex(), spent.hex(), index, ht, annex.hex() or '-', LEAF.hex() if pq else '-', codesep, 1, COMMIT.hex() if pq else '-', pk.hex() if sig else '-', sig.hex() or '-', reps]
        requests.append(' '.join(map(str, raw)))
        expected.append((name, want, verdict, error, group, reps))

    for ht in (0, 1, 2, 3, 129, 130, 131):
        for annex in (b'', b'\x50'+bytes(range(252))):
            keypath = oracle(ht, annex, False, AMOUNTS, OUTS)
            base = oracle(ht, annex, True, AMOUNTS, OUTS)
            if keypath == base:
                raise RuntimeError('Digest domains coincide')
            sig = signer.sign(base)
            add('keypath', tx, coins, ht, annex, False, want=keypath)
            add('signed_pq', tx, coins, ht, annex, sig=sig, want=base, verdict=1)
            add('wrong_domain', tx, coins, ht, annex, False, sig=sig, want=keypath, verdict=0)
            for label, amounts, outs, pos in [
                ('other_amount', (31001, 32001, 33002), OUTS, 19),
                ('own_amount', (31000, 32002, 33002), OUTS, 19),
                ('other_output', AMOUNTS, (OUTS[0][:-1]+b'\x52', OUTS[1]), 19),
                ('own_output', AMOUNTS, (OUTS[0], OUTS[1][:-1]+bytes([OUTS[1][-1]^1])), 19),
                ('codesep', AMOUNTS, OUTS, 20)]:
                raw, spent = serialize(amounts, outs)
                changed = oracle(ht, annex, True, amounts, outs, codesep=pos)
                add(label, raw, spent, ht, annex, codesep=pos, sig=sig, want=changed, verdict=int(changed == base))
    for label, raw, spent, ht, ann, idx, err in [
        ('bad_hash_type', tx, coins, 128, b'', 1, 'hash_type'),
        ('single_missing', tx, coins, 3, b'', 2, 'single_no_output'),
        ('bad_annex', tx, coins, 0, b'\x51', 1, 'annex_prefix'),
        ('missing_prevout', tx, b'\x02'+coins[1:], 0, b'', 1, 'spent_count'),
        ('nonminimal_count', tx[:4]+b'\xfd\x03\x00'+tx[5:], coins, 0, b'', 1, 'noncanonical_size'),
        ('trailing_tx', tx+b'\0', coins, 0, b'', 1, 'tx_trailing'),
        ('truncated_locktime', tx[:-1], coins, 0, b'', 1, 'truncated')]:
        add(label, raw, spent, ht, ann, index=idx, error=err)
    base = oracle(0, b'', True, AMOUNTS, OUTS)
    keypath = oracle(0, b'', False, AMOUNTS, OUTS)
    sig = signer.sign(base)
    for _ in range(11):
        add('timed', tx, coins, pq=False, want=keypath, group='bip341_parse_digest')
        add('timed', tx, coins, want=base, group='r610_parse_digest')
        add('timed', tx, coins, want=base, sig=sig, verdict=1, group='r610_parse_digest_mldsa44_verify')
    proc = subprocess.run([str(exe)], input='\n'.join(requests)+'\n', text=True, capture_output=True, check=True)
    lines = proc.stdout.splitlines()
    if len(lines) != len(expected):
        raise RuntimeError(f'Native response count {len(lines)} != {len(expected)}')
    counts = {'digest_only': 0, 'valid_signature': 0, 'invalid_signature': 0, 'structural_reject': 0}
    for i, (line, (name, want, verdict, error, group, reps)) in enumerate(zip(lines, expected)):
        if error:
            if line != 'error '+error:
                raise RuntimeError(f'{i} {name}: expected {error}, got {line}')
            counts['structural_reject'] += 1
            continue
        fields = line.split()
        if len(fields) != 3 or fields[:2] != [want.hex(), str(verdict)]:
            raise RuntimeError(f'{i} {name}: expected {want.hex()} {verdict}, got {line}')
        if group:
            elapsed = int(fields[2])
            if elapsed <= 0:
                raise RuntimeError('Invalid native clock sample')
            samples.setdefault(group, []).append(elapsed/reps)
        else:
            counts[{-1:'digest_only', 0:'invalid_signature', 1:'valid_signature'}[verdict]] += 1
    return {'conformance_cases': counts, 'native_default_pq_digest': base.hex(), 'native_default_keypath_digest': keypath.hex(), 'unsigned_tx_hex': tx.hex(), 'spent_outputs_hex': coins.hex(), 'timing': {'unit':'ns per call', 'calls_per_sample':64, 'input_index':1, 'hash_type':0, 'annex':False, 'shared_sighash_cache':False, 'signature_and_public_key_reused':True, 'samples':samples, 'medians':{k:statistics.median(v) for k,v in samples.items()}}, 'scope':'Synthetic transaction contexts. Tapleaf hash and key commitment are supplied by the caller. The native verifier checks the raw ML-DSA signature on the computed digest. Control-block authentication, key lookup, signature framing and charged weight are outside this receipt.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--receipt', type=Path)
    args = parser.parse_args()
    with oqs.Signature('ML-DSA-44') as signer, tempfile.TemporaryDirectory() as tmp:
        pk = signer.generate_keypair()
        exe, build_info = build(Path(tmp))
        result = run(exe, signer, pk)
    result.update({'schema':1, 'build':build_info, 'machine':platform.machine(), 'kernel':platform.release(), 'source_sha256':h(Path(__file__).read_bytes()).hex(), 'official_r610_vectors_replayed':0})
    data = json.dumps(result, sort_keys=True, indent=2)+'\n'
    if args.receipt:
        args.receipt.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=args.receipt.parent, delete=False) as f:
            temp = Path(f.name)
            f.write(data)
        try:
            os.replace(temp, args.receipt)
        finally:
            if temp.exists():
                temp.unlink()
    print(data, end='')


if __name__ == '__main__':
    main()
