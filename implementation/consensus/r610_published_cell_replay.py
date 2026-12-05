"""Replay the pinned Turn 292 signing-field fixture with an independent C++ encoder.

Run from any directory. A receipt is published only after both controls pass.
The corpus generator supplies two anchor transcripts. No held-out transcript
or expected digest goes to the native process. Extension bytes are fixture data.
"""
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
GEN = Path('implementation/redteam/r610_cell_coverage_mutants.py')
GEN_PIN = 'a5f59cb9ec7a7ed4a1213b681d8b5ed3c1fde0648072e802de0c0ce743b1d440'
SUP_PIN = '15864f3f6a8e60df39554cb223d1e97412b82e285a2ed4583381df20391cf27c'
SHA = hashlib.sha256
MODES = (0, 1, 2, 3, 129, 130, 131)
CELLS = {(m, a) for m in MODES for a in (0, 1)}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


CPP = r'''#include <openssl/sha.h>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Bytes = std::vector<unsigned char>;
struct Input { Bytes point, amount, script, sequence; };
struct Output { Bytes amount, script; };
void append(Bytes& dst, const Bytes& src) { dst.insert(dst.end(), src.begin(), src.end()); }
Bytes le(uint64_t x, unsigned n) {
    Bytes out;
    for (unsigned i=0; i<n; ++i) { out.push_back(x & 255); x >>= 8; }
    return out;
}
Bytes varbytes(const Bytes& b) {
    Bytes result;
    if (b.size()<253) result.push_back(b.size());
    else {
        unsigned n=b.size()<=65535 ? 2 : (b.size()<=UINT32_MAX ? 4 : 8);
        result.push_back(n==2 ? 253 : (n==4 ? 254 : 255));
        append(result, le(b.size(),n));
    }
    append(result,b);
    return result;
}
Bytes sha(const Bytes& b) {
    Bytes out(SHA256_DIGEST_LENGTH);
    SHA256(b.data(),b.size(),out.data());
    return out;
}
Bytes field(int width=-1) {
    std::string s;
    if (!(std::cin>>s)) throw std::runtime_error("missing field");
    if (s=="-") s.clear();
    if (s.size()%2 || s.find_first_not_of("0123456789abcdef")!=std::string::npos)
        throw std::runtime_error("invalid hex");
    Bytes out;
    for (size_t i=0;i<s.size();i+=2) out.push_back(std::stoul(s.substr(i,2),nullptr,16));
    if (width>=0 && out.size()!=static_cast<size_t>(width)) throw std::runtime_error("field width");
    return out;
}
Bytes txout(const Output& o) { Bytes b=o.amount; append(b,varbytes(o.script)); return b; }
int main() {
    try {
        Bytes version=field(4), lock=field(4), extension=field(70), annex=field();
        unsigned index, ni, no;
        if (!(std::cin>>index>>ni>>no) || ni==0 || ni>100000 || no>100000 || index>=ni || index>=no)
            throw std::runtime_error("fixture dimensions or missing SINGLE output");
        if (annex.empty() || annex.front()!=0x50) throw std::runtime_error("annex prefix");
        std::vector<Input> in;
        std::vector<Output> out;
        Bytes points, amounts, scripts, sequences, outputs;
        for (unsigned i=0;i<ni;++i) {
            Input v{field(36),field(8),field(),field(4)};
            append(points,v.point); append(amounts,v.amount);
            append(scripts,varbytes(v.script)); append(sequences,v.sequence); in.push_back(v);
        }
        for (unsigned i=0;i<no;++i) {
            Output v{field(8),field()}; append(outputs,txout(v)); out.push_back(v);
        }
        std::string trailing;
        if (std::cin>>trailing) throw std::runtime_error("trailing field");
        std::string tag="TapSighash";
        Bytes prefix=sha(Bytes(tag.begin(),tag.end())); Bytes taghash=prefix; append(prefix,taghash);
        for (unsigned mode : {0u,1u,2u,3u,129u,130u,131u}) {
            bool acp=(mode & 128)!=0;
            unsigned base=mode & 3;
            for (unsigned a : {0u,1u}) {
                Bytes b=prefix;
                b.push_back(0); b.push_back(mode); append(b,version); append(b,lock);
                if (!acp) {
                    append(b,sha(points)); append(b,sha(amounts));
                    append(b,sha(scripts)); append(b,sha(sequences));
                }
                if (base==0 || base==1) append(b,sha(outputs));
                b.push_back(4+a);
                if (acp) {
                    const Input& v=in[index]; append(b,v.point); append(b,v.amount);
                    append(b,varbytes(v.script)); append(b,v.sequence);
                } else append(b,le(index,4));
                if (a) append(b,sha(varbytes(annex)));
                if (base==3) append(b,sha(txout(out[index])));
                append(b,extension);
                std::cout<<mode<<' '<<a<<' ';
                const char *digits="0123456789abcdef";
                for (unsigned char c : sha(b)) std::cout<<digits[c>>4]<<digits[c&15];
                std::cout<<'\n';
            }
        }
    } catch (const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; }
}
'''


def capture(work):
    require(SHA((ROOT / GEN).read_bytes()).hexdigest() == GEN_PIN, 'Turn 292 generator pin changed')
    tree = work / 'repo'
    tree.mkdir()
    for name in ('implementation', 'specs', 'benchmarks', 'tests', 'test_vectors', 'vectors'):
        if (ROOT / name).is_dir():
            shutil.copytree(ROOT / name, tree / name, ignore=shutil.ignore_patterns('__pycache__', 'target', '.venv'))
    blobs = {}

    class RecordingHash:
        name, block_size, digest_size = 'sha256', 64, 32

        def __init__(self, data=b'', **kwargs):
            self.data = bytearray(data)
            self.h = SHA(data, **kwargs)

        def update(self, data):
            self.h.update(data)
            self.data.extend(data)

        def copy(self):
            return RecordingHash(self.data)

        def digest(self):
            d = self.h.digest()
            blobs[d] = bytes(self.data)
            return d

        def hexdigest(self):
            return self.digest().hex()

    cwd, argv, search = Path.cwd(), sys.argv[:], sys.path[:]
    try:
        os.chdir(tree)
        sys.argv = [str(tree / GEN)]
        sys.path[:0] = [str((tree / GEN).parent), str(tree)]
        hashlib.sha256 = RecordingHash
        with contextlib.redirect_stdout(io.StringIO()):
            try:
                runpy.run_path(sys.argv[0], run_name='__main__')
            except SystemExit as ex:
                if ex.code not in (None, 0):
                    raise
    finally:
        hashlib.sha256 = SHA
        os.chdir(cwd)
        sys.argv, sys.path[:] = argv, search
    supplement = blobs.get(bytes.fromhex(SUP_PIN))
    if supplement is None:
        for p in tree.rglob('*.json'):
            raw = p.read_bytes()
            if SHA(raw).hexdigest() == SUP_PIN:
                supplement = raw
                break
    require(supplement is not None, 'pinned supplement was neither emitted nor found in the fixture tree')
    json.loads(supplement)
    return blobs, set(re.findall(rb'(?<![0-9a-f])[0-9a-f]{64}(?![0-9a-f])', supplement.lower()))


def published(blobs, mentioned):
    tag = SHA(b'TapSighash').digest() * 2
    rows = {}
    for digest, payload in blobs.items():
        if digest.hex().encode() not in mentioned or not payload.startswith(tag):
            continue
        msg = payload[len(tag):]
        if len(msg) < 11 or msg[0] != 0 or msg[1] not in MODES:
            continue
        mode = msg[1]
        offset = 10 + (0 if mode & 128 else 128) + (32 if (mode & 3) in (0, 1) else 0)
        if len(msg) <= offset or msg[offset] not in (4, 5):
            continue
        cell = mode, msg[offset] - 4
        require(cell not in rows, f'ambiguous published digest for {cell}')
        rows[cell] = digest, msg
    require(set(rows) == CELLS, f'published per-cell digests missing: {sorted(CELLS - rows.keys())}')
    return rows


class Reader:
    def __init__(self, b):
        self.b, self.pos = b, 0

    def take(self, n):
        end = self.pos + n
        require(end <= len(self.b), 'short fixture component')
        result = self.b[self.pos:end]
        self.pos = end
        return result

    def varbytes(self):
        n = self.take(1)[0]
        if n >= 253:
            size, lower = {253: (2, 253), 254: (4, 65536), 255: (8, 2**32)}[n]
            n = int.from_bytes(self.take(size), 'little')
            require(n >= lower, 'noncanonical CompactSize')
        return self.take(n)

    def done(self):
        return self.pos == len(self.b)


def fixture(blobs, plain, with_annex):
    require(len(plain) == 245 and len(with_annex) == 277, 'DEFAULT anchor widths')
    require(plain[:170] == with_annex[:170] and plain[171:175] == with_annex[171:175] and plain[175:] == with_annex[207:], 'anchors disagree on common fields')
    points, amounts, scripts, seqs, outs = [Reader(blobs[plain[i:i+32]]) for i in (10, 42, 74, 106, 138)]
    inputs, outputs = [], []
    while not points.done():
        inputs.append([points.take(36), amounts.take(8), scripts.varbytes(), seqs.take(4)])
    require(all(r.done() for r in (amounts, scripts, seqs)), 'input columns differ in length')
    while not outs.done():
        outputs.append([outs.take(8), outs.varbytes()])
    annex_reader = Reader(blobs[with_annex[175:207]])
    annex = annex_reader.varbytes()
    require(annex_reader.done() and annex[:1] == b'\x50', 'invalid annex anchor')
    return {'version': plain[2:6], 'lock': plain[6:10], 'extension': plain[175:], 'index': int.from_bytes(plain[171:175], 'little'), 'annex': annex, 'inputs': inputs, 'outputs': outputs}


def packet(f):
    def token(b):
        return b.hex() or '-'
    fields = [token(f[k]) for k in ('version', 'lock', 'extension', 'annex')]
    fields += [str(f['index']), str(len(f['inputs'])), str(len(f['outputs']))]
    for row in f['inputs'] + f['outputs']:
        fields.extend(token(b) for b in row)
    return ' '.join(fields) + '\n'


def replay(binary, f):
    p = subprocess.run([str(binary)], input=packet(f), text=True, capture_output=True, check=True)
    rows = {}
    for line in p.stdout.splitlines():
        m, a, d = line.split()
        k = int(m), int(a)
        require(k not in rows and re.fullmatch('[a-f0-9]{64}', d), 'bad native result')
        rows[k] = d
    require(set(rows) == CELLS, 'incomplete native result')
    return rows


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        blobs, mentioned = capture(work)
        rows = published(blobs, mentioned)
        f = fixture(blobs, rows[0, 0][1], rows[0, 1][1])
        source, binary = work / 'replay.cpp', work / 'replay'
        source.write_text(CPP)
        compiler = shutil.which('g++')
        require(compiler is not None, 'g++ missing')
        subprocess.run([compiler, '-O2', '-std=c++2a', str(source), '-lcrypto', '-o', str(binary)], check=True)
        native = replay(binary, f)
        bad = [k for k in sorted(CELLS) if native[k] != rows[k][0].hex()]
        require(not bad, f'published digest mismatch: {bad}')
        v = bytes([f['version'][0] ^ 1]) + f['version'][1:]
        changed_version = replay(binary, dict(f, version=v))
        changed_annex = replay(binary, dict(f, annex=f['annex'] + b'\x00'))
        vc = {k for k in CELLS if native[k] != changed_version[k]}
        ac = {k for k in CELLS if native[k] != changed_annex[k]}
        require(vc == CELLS and ac == {k for k in CELLS if k[1]}, 'mutation control failed')
        receipt = {'generator_sha256': GEN_PIN, 'supplement_sha256': SUP_PIN, 'runner_sha256': SHA(Path(__file__).read_bytes()).hexdigest(), 'native_source_sha256': SHA(CPP.encode()).hexdigest(), 'compiler': subprocess.check_output([compiler, '--version'], text=True).splitlines()[0], 'native_fixture_packet': packet(f).strip(), 'fixture_origin': 'Two DEFAULT hash transcripts and their serialized component preimages. The 70-byte extension is fixed fixture data.', 'scope': 'Digest construction from signing fields. Raw witness parsing, tapleaf authentication, extension derivation, and ML-DSA spend verdicts require separate checks.', 'cells': [{'hash_type': m, 'annex': bool(a), 'fixture_anchor': m == 0, 'expected': rows[m, a][0].hex(), 'native': native[m, a]} for m, a in sorted(CELLS)], 'held_out_matches': sum(m != 0 for m, a in native), 'version_changes': len(vc), 'annex_changes': len(ac)}
    dst = ROOT / 'benchmarks/r610_published_cell_replay.json'
    dst.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=dst.parent, delete=False) as out:
        json.dump(receipt, out, indent=2, sort_keys=True)
        out.write('\n')
        temp = out.name
    os.replace(temp, dst)
    print(json.dumps({'receipt': dst.name, 'receipt_sha256': SHA(dst.read_bytes()).hexdigest(), 'published_matches': len(native), 'held_out_matches': receipt['held_out_matches'], 'version_changes': len(vc), 'annex_changes': len(ac)}, sort_keys=True))


if __name__ == '__main__':
    main()
