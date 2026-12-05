'''Transparent FRI/STARK research fixture for ordered HORS-SHA256 authorizations.

Run with Python 3 and NumPy. --export DIR retains the two-input vector.
--verify STATEMENT TABLES PROOF verifies it without loading signing material.
The payment is an opaque digest supplied by the caller. A Bitcoin interpreter
would have to derive it and supply authenticated prevout owner commitments.
The deterministic keys are public test fixtures. Never fund these keys.
'''
import argparse
import hashlib
import json
import platform
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from functools import lru_cache
from pathlib import Path

import numpy as np

P = 2013265921
GEN = 31
EXPANSION = 16
QUERIES = 24
TERMINAL = 16
KSEL = 16
TABLE = 256 * 32
WIDTH = 11 * 32 + 6 * 3
MASK = (1 << 32) - 1
TAG = b'Sitoshi/HORS-SHA256/FRI/proto1\x00'
IV = tuple(int(x, 16) for x in '6a09e667 bb67ae85 3c6ef372 a54ff53a 510e527f 9b05688c 1f83d9ab 5be0cd19'.split())
K = tuple(int(x, 16) for x in '''428a2f98 71374491 b5c0fbcf e9b5dba5 3956c25b 59f111f1 923f82a4 ab1c5ed5
 d807aa98 12835b01 243185be 550c7dc3 72be5d74 80deb1fe 9bdc06a7 c19bf174
 e49b69c1 efbe4786 0fc19dc6 240ca1cc 2de92c6f 4a7484aa 5cb0a9dc 76f988da
 983e5152 a831c66d b00327c8 bf597fc7 c6e00bf3 d5a79147 06ca6351 14292967
 27b70a85 2e1b2138 4d2c6dfc 53380d13 650a7354 766a0abb 81c2c92e 92722c85
 a2bfe8a1 a81a664b c24b8b70 c76c51a3 d192e819 d6990624 f40e3585 106aa070
 19a4c116 1e376c08 2748774c 34b0bcb5 391c0cb3 4ed8aa4a 5b9cca4f 682e6ff3
 748f82ee 78a5636f 84c87814 8cc70208 90befffa a4506ceb bef9a3f7 c67178f2'''.split())
OFFSETS = (0, 1, 9, 14, 16)
BITS = np.arange(32, dtype=np.int64)
LIMB = 1 << np.arange(16, dtype=np.int64)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def h(data):
    return hashlib.sha256(data).digest()


def u32(x):
    return struct.pack('<I', x)


def fields(v):
    return np.asarray(v, dtype='<u4').tobytes()


def coins(seed, count):
    raw = hashlib.shake_256(seed).digest(8 * count)
    return (np.frombuffer(raw, dtype='<u8') % np.uint64(P)).astype(np.int64)


def indices(statement, owner):
    return h(TAG + b'sign' + statement + u32(owner))[:KSEL]


def inspect_statement(st, tables):
    check(len(st) >= 36, 'short statement')
    count = int.from_bytes(st[:4], 'little')
    check(count in (1, 2) and len(st) == 36 + 68 * count, 'unsupported statement')
    check(len(tables) == TABLE * count, 'key table length')
    seen = set()
    targets = []
    for i in range(count):
        entry = st[36 + 68*i:36 + 68*(i+1)]
        outpoint = entry[:36]
        check(outpoint not in seen, 'duplicate outpoint')
        seen.add(outpoint)
        table = tables[i*TABLE:(i+1)*TABLE]
        check(h(TAG + b'owner' + table) == entry[36:], 'prevout owner mismatch')
        targets.extend(table[32*j:32*(j+1)] for j in indices(st, i))
    return targets


def fixture(count):
    secrets = [[h(TAG + b'fixture-secret' + u32(i) + u32(j)) for j in range(256)] for i in range(count)]
    tables = [b''.join(h(s) for s in row) for row in secrets]
    entries = [h(TAG + b'fixture-parent' + u32(i)) + u32(i) + h(TAG + b'owner' + t) for i, t in enumerate(tables)]
    st = u32(count) + h(TAG + b'fixture-payment') + b''.join(entries)
    signature = b''.join(secrets[i][j] for i in range(count) for j in indices(st, i))
    return st, b''.join(tables), signature


def direct(st, tables, sig):
    targets = inspect_statement(st, tables)
    check(len(sig) == 32 * len(targets), 'direct length')
    for i, target in enumerate(targets):
        check(h(sig[i*32:(i+1)*32]) == target, 'direct preimage mismatch')


@lru_cache(None)
def powers(base, n):
    out = np.empty(n, dtype=np.int64)
    x = 1
    for i in range(n):
        out[i] = x
        x = x * base % P
    return out


@lru_cache(None)
def rev(n):
    a = np.arange(n, dtype=np.int64)
    b = np.zeros(n, dtype=np.int64)
    for _ in range(n.bit_length()-1):
        b = (b << 1) | (a & 1)
        a >>= 1
    return b


def root(n):
    check(n > 0 and n & (n-1) == 0 and (P-1) % n == 0, 'domain size')
    return pow(GEN, (P-1)//n, P)


def ntt(matrix, inverse=False):
    n, width = matrix.shape
    a = matrix[rev(n)].copy()
    size = 2
    while size <= n:
        half = size//2
        r = root(size)
        if inverse:
            r = pow(r, -1, P)
        z = a.reshape(-1, size, width)
        left = z[:, :half].copy()
        right = z[:, half:] * powers(r, half)[None, :, None] % P
        z[:, :half] = (left + right) % P
        z[:, half:] = (left - right) % P
        size *= 2
    return a * pow(n, -1, P) % P if inverse else a


def extend(base):
    n, width = base.shape
    m = n * EXPANSION
    out = np.empty((m, width), dtype=np.int64)
    for j in range(0, width, 16):
        c = ntt(base[:, j:j+16], True)
        v = np.zeros((m, c.shape[1]), dtype=np.int64)
        v[:n] = c * powers(GEN, n)[:, None] % P
        out[:, j:j+16] = ntt(v)
    return out


def rot(x, k):
    return ((x >> k) | (x << (32-k))) & MASK


def halves(x):
    return [x & 65535, x >> 16]


def carry_pair(terms):
    low = sum(x & 65535 for x in terms) >> 16
    high = (sum(x >> 16 for x in terms) + low) >> 16
    return low, high


def private_trace(sig):
    check(len(sig) % 32 == 0, 'signature width')
    trace = np.zeros((len(sig)//32*64, WIDTH), dtype=np.int64)
    for block in range(len(sig)//32):
        msg = sig[block*32:(block+1)*32]
        w = list(struct.unpack('>16I', msg + b'\x80' + bytes(23) + (256).to_bytes(8, 'big')))
        wc = [(0, 0)] * 64
        for t in range(48):
            x, y = w[t+1], w[t+14]
            terms = [w[t], rot(x,7)^rot(x,18)^(x>>3), w[t+9], rot(y,17)^rot(y,19)^(y>>10)]
            w.append(sum(terms) & MASK)
            wc[t] = carry_pair(terms)
        state = IV
        for t in range(64):
            a,b,c,d,e,f,g,last = state
            common = [last, rot(e,6)^rot(e,11)^rot(e,25), (e&f)^((~e)&g), K[t], w[t]]
            at = common + [rot(a,2)^rot(a,13)^rot(a,22), (a&b)^(a&c)^(b&c)]
            et = common + [d]
            an, en = sum(at) & MASK, sum(et) & MASK
            row = trace[block*64+t]
            words = np.array((*state,w[t],an,en), dtype=np.int64)
            row[:352] = ((words[:, None] >> BITS) & 1).ravel()
            carries = np.array((*carry_pair(at), *carry_pair(et), *wc[t]), dtype=np.int64)
            row[352:] = ((carries[:, None] >> BITS[:3]) & 1).ravel()
            state = an,a,b,c,en,e,f,g
        digest = struct.pack('>8I', *((x+y)&MASK for x,y in zip(IV, state)))
        check(digest == h(msg), 'private SHA-256 implementation mismatch')
    return trace


def public_trace(targets):
    # first, last, schedule-active, pad-active, pad value, round K, final state
    base = np.zeros((len(targets)*64, 24), dtype=np.int64)
    for i, digest in enumerate(targets):
        block = base[64*i:64*(i+1)]
        block[0,0] = block[-1,1] = 1
        block[:48,2] = block[8:16,3] = 1
        block[8,4:6] = halves(0x80000000)
        block[15,4:6] = halves(256)
        block[:,6:8] = [halves(k) for k in K]
        for j, v in enumerate(struct.unpack('>8I', digest)):
            block[-1,8+2*j:10+2*j] = halves((v-IV[j]) & MASK)
    return base


def limbs(bits):
    return (bits.reshape(len(bits), 2, 16) @ LIMB) % P


def xor(x, y):
    return (x+y-2*(x*y % P)) % P


def sigma(x, a, b, c, shift=False):
    z = np.roll(x, -c, axis=1)
    if shift:
        z[:, -c:] = 0
    return xor(xor(np.roll(x,-a,axis=1), np.roll(x,-b,axis=1)), z)


def air(opened, pub, weights):
    here, following, plus9, plus14, plus16 = opened
    rows = len(here)
    acc = np.zeros(rows, dtype=np.int64)
    cursor = 0

    def enforce(v):
        nonlocal acc, cursor
        v = v.reshape(rows, -1) % P
        size = v.shape[1]
        acc = (acc + (v * weights[cursor:cursor+size] % P).sum(axis=1)) % P
        cursor += size

    enforce(here * (here-1) % P)
    words = here[:, :352].reshape(rows, 11, 32)
    a,b,c,d,e,f,g,last,w,an,en = (words[:,i] for i in range(11))
    carry = here[:,352:].reshape(rows,6,3) @ np.array([1,2,4], dtype=np.int64)
    carry %= P
    choose = (g + e*((f-g) % P)) % P
    maj = (a*b % P + c*xor(a,b) % P) % P
    common = limbs(last) + limbs(sigma(e,6,11,25)) + limbs(choose) + pub[:,6:8] + limbs(w)

    def addition(total, result, offset):
        residual = total - limbs(result) - 65536*carry[:,offset:offset+2]
        residual[:,1] += carry[:,offset]
        return residual % P

    enforce(addition(common + limbs(sigma(a,2,13,22)) + limbs(maj), an, 0))
    enforce(addition(common + limbs(d), en, 2))
    wn = following[:,256:288]
    wl = plus14[:,256:288]
    schedule = limbs(w) + limbs(sigma(wn,7,18,3,True)) + limbs(plus9[:,256:288]) + limbs(sigma(wl,17,19,10,True))
    enforce(addition(schedule, plus16[:,256:288], 4) * pub[:,2:3] % P)
    enforce(limbs(w) * pub[:,3:4] % P - pub[:,4:6])
    for j, post in enumerate((an,a,b,c,en,e,f,g)):
        cur = limbs(words[:,j])
        val = limbs(post)
        nxt = limbs(following[:,32*j:32*(j+1)])
        enforce((cur - halves(IV[j])) * pub[:,0:1] % P)
        enforce((nxt-val) * (1-pub[:,1:2]) % P)
        enforce(val * pub[:,1:2] % P - pub[:,8+2*j:10+2*j])
    return acc


def leaf(raw):
    return h(b'\x00' + raw)


def node(left, right):
    return h(b'\x01' + left + right)


class Tree:
    def __init__(self, matrix):
        wire = np.ascontiguousarray(matrix, dtype='<u4').reshape(len(matrix), -1)
        self.levels = [[leaf(row.tobytes()) for row in wire]]
        while len(self.levels[-1]) > 1:
            old = self.levels[-1]
            self.levels.append([node(old[i], old[i+1]) for i in range(0,len(old),2)])
        self.root = self.levels[-1][0]

    def path(self, index):
        out = bytearray()
        for level in self.levels[:-1]:
            out.extend(level[index^1])
            index >>= 1
        return out


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, n):
        check(self.pos+n <= len(self.data), 'truncated proof')
        raw = self.data[self.pos:self.pos+n]
        self.pos += n
        return raw

    def values(self, n):
        raw = self.take(4*n)
        a = np.frombuffer(raw, dtype='<u4').astype(np.int64)
        check(np.all(a < P), 'noncanonical field element')
        return raw, a


def authenticate(reader, rt, size, index, width):
    raw, a = reader.values(width)
    cur = leaf(raw)
    for _ in range(size.bit_length()-1):
        sib = reader.take(32)
        cur = node(sib,cur) if index & 1 else node(cur,sib)
        index >>= 1
    check(cur == rt, 'Merkle opening')
    return a


def beta(seed, rt):
    nxt = h(seed + rt)
    return nxt, int(coins(nxt + b'fold', 1)[0])


def fri_commit(v, seed):
    layers = []
    header = bytearray()
    shift = GEN
    inv2 = pow(2,-1,P)
    while len(v) > TERMINAL:
        m = len(v)
        half = m//2
        tree = Tree(v)
        layers.append((tree,v))
        header.extend(tree.root)
        seed, b = beta(seed, tree.root)
        invx = powers(pow(root(m),-1,P), half) * pow(shift,-1,P) % P
        lo, hi = v[:half], v[half:]
        odd = (lo-hi) % P * invx % P
        v = (lo + hi + odd*b % P) % P * inv2 % P
        shift = shift*shift % P
    tail = fields(v)
    header.extend(tail)
    return header, h(seed+tail), layers


def fri_header(reader, m, bound, seed):
    levels = []
    shift = GEN
    while m > TERMINAL:
        rt = reader.take(32)
        seed, b = beta(seed, rt)
        levels.append((m,rt,b,shift))
        m //= 2
        bound = (bound+1)//2
        shift = shift*shift % P
    raw, tail = reader.values(m)
    coeff = ntt(tail.reshape(-1,1), True).ravel()
    check(np.all(coeff[bound:] == 0), 'FRI terminal degree')
    return h(seed+raw), levels, tail


def fri_write(out, layers, idx):
    for tree, v in layers:
        half = len(v)//2
        idx %= half
        for k in (idx, idx+half):
            out.extend(fields(v[k]))
            out.extend(tree.path(k))


def fri_verify(reader, config, idx, expected):
    _, levels, tail = config
    inv2 = pow(2,-1,P)
    for m, rt, b, shift in levels:
        half = m//2
        j = idx % half
        lo, hi = (int(authenticate(reader, rt, m, k, 1)[0]) for k in (j, j+half))
        check(expected == (lo if idx < half else hi), 'FRI value mismatch')
        x = shift * pow(root(m),j,P) % P
        expected = (lo + hi + b*(lo-hi)*pow(x,-1,P))*inv2 % P
        idx = j
    check(expected == int(tail[idx]), 'FRI terminal mismatch')


def sample(seed, size):
    found = []
    counter = 0
    while len(found) < QUERIES:
        digest = h(seed + u32(counter))
        for (v,) in struct.iter_unpack('<I', digest):
            k = v % size
            if k not in found:
                found.append(k)
                if len(found) == QUERIES:
                    break
        counter += 1
    return found


def weights(seed):
    return coins(seed+b'constraints', 512), coins(seed+b'trace-columns', WIDTH)


def mixture(rows, wt):
    return (rows*wt % P).sum(axis=1) % P


def prove(st, tables, sig):
    targets = inspect_statement(st, tables)
    check(len(sig) == len(targets)*32, 'private signature length')
    base = private_trace(sig)
    public = public_trace(targets)
    n = len(base)
    m = n*EXPANSION
    ext = extend(base)
    tree = Tree(ext)
    seed = h(TAG + st + tree.root)
    wa, wt = weights(seed)
    rows = np.arange(n)
    residual = air([base[(rows+o)%n] for o in OFFSETS],public,wa)
    check(np.all(residual == 0), 'unsatisfied SHA-256 trace')
    pub = extend(public)
    q = np.empty(m, dtype=np.int64)
    # On the shifted domain x^n-1 has EXPANSION distinct nonzero values.
    den = np.array([pow((pow(GEN*pow(root(m),i,P)%P,n,P)-1)%P,-1,P) for i in range(EXPANSION)],dtype=np.int64)
    for j in range(0,m,256):
        ix = np.arange(j,min(m,j+256))
        opened = [ext[(ix+o*EXPANSION)%m] for o in OFFSETS]
        q[ix] = air(opened,pub[ix],wa)*den[ix%EXPANSION] % P
    th, td, tl = fri_commit(mixture(ext,wt),seed+b'T')
    qh, qd, ql = fri_commit(q,seed+b'Q')
    out = bytearray(b'SHF1'+tree.root+th+qh)
    for idx in sample(h(seed+td+qd),m):
        for o in OFFSETS:
            k = (idx+o*EXPANSION)%m
            out.extend(fields(ext[k]))
            out.extend(tree.path(k))
        fri_write(out,tl,idx)
        fri_write(out,ql,idx)
    return bytes(out)


def verify(st, tables, proof):
    # Independent verifier entry point. No signature, private trace, fixture
    # seed, prover output object or native SHA witness is available here.
    targets = inspect_statement(st,tables)
    n = len(targets)*64
    m = n*EXPANSION
    reader = Reader(proof)
    check(reader.take(4) == b'SHF1', 'protocol version')
    rt = reader.take(32)
    seed = h(TAG + st + rt)
    wa, wt = weights(seed)
    t = fri_header(reader,m,n,seed+b'T')
    # The highest SHA expression is cubic in trace values. A public mask
    # raises its degree by at most n-1. Division by X^n-1 leaves <3n.
    # Use the looser power-of-two bound 4n for the binary FRI schedule.
    q = fri_header(reader,m,4*n,seed+b'Q')
    public = extend(public_trace(targets))
    for i in sample(h(seed+t[0]+q[0]),m):
        opened = [authenticate(reader,rt,m,(i+o*EXPANSION)%m,WIDTH)[None,:] for o in OFFSETS]
        fri_verify(reader,t,i,int(mixture(opened[0],wt)[0]))
        z = (pow(GEN*pow(root(m),i,P)%P,n,P)-1) % P
        value = int(air(opened,public[i:i+1],wa)[0])*pow(z,-1,P) % P
        fri_verify(reader,q,i,value)
    check(reader.pos == len(proof), 'trailing proof bytes')


def must_reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError('negative control accepted')


def toggle(raw, index):
    a = bytearray(raw)
    a[index] ^= 1
    return bytes(a)


def save(directory, st, tables, proof):
    paths = [directory/name for name in ('statement.bin','owners.bin','proof.bin')]
    for path, data in zip(paths,(st,tables,proof)):
        path.write_bytes(data)
    return paths


def timed(fn,*args):
    begin = time.perf_counter_ns()
    result = fn(*args)
    return result,(time.perf_counter_ns()-begin)/1e6


def compact_size_length(n):
    return 1 if n < 253 else 3 if n <= 65535 else 5 if n <= 4294967295 else 9


def frame(items):
    return compact_size_length(len(items)) + sum(compact_size_length(len(v))+len(v) for v in items)


def bench(count, export):
    st,tables,sig = fixture(count)
    direct(st,tables,sig)
    must_reject(direct,st,tables,toggle(sig,0))
    proof, prover_ms = timed(prove,st,tables,sig)
    with tempfile.TemporaryDirectory() as tmp:
        paths = save(Path(tmp),st,tables,proof)
        proc = subprocess.run([sys.executable,__file__,'--verify',*map(str,paths)],check=True,capture_output=True,text=True)
        cold = json.loads(proc.stdout)
        check(cold['verified'] and cold['proof_sha256'] == h(proof).hex(),'standalone replay')
    verify_times = [timed(verify,st,tables,proof)[1] for _ in range(3)]
    direct_times = [timed(direct,st,tables,sig)[1] for _ in range(9)]
    must_reject(verify,toggle(st,4),tables,proof)
    must_reject(verify,toggle(st,36),tables,proof)
    must_reject(verify,st,toggle(tables,0),proof)
    must_reject(verify,st,tables,toggle(proof,len(proof)-1))
    must_reject(verify,st,tables,proof[:-1])
    must_reject(verify,st,tables,proof+b'\x00')
    if count == 2:
        swapped = st[:36] + st[104:] + st[36:104]
        must_reject(verify,swapped,tables[TABLE:]+tables[:TABLE],proof)
        reassigned = st[:72]+st[140:172]+st[104:140]+st[72:104]
        must_reject(verify,reassigned,tables[TABLE:]+tables[:TABLE],proof)
        # Replace a preimage while preserving the statement and key tables.
        # This checks SHA output constraints before any FRI proof is emitted.
        must_reject(prove,st,tables,toggle(sig,17))
        if export:
            export.mkdir(parents=True,exist_ok=True)
            save(export,st,tables,proof)
    key_items = [tables[j:j+TABLE] for j in range(0,len(tables),TABLE)]
    sig_items = [sig[j:j+KSEL*32] for j in range(0,len(sig),KSEL*32)]
    direct_wire = sum(frame([t,s]) for t,s in zip(key_items,sig_items))
    # Model the designated first input carrying the aggregate, each input
    # carrying its owner's table. No new Bitcoin wire rule is implied.
    agg_wire = frame([key_items[0],proof]) + sum(frame([t]) for t in key_items[1:])
    return dict(inputs=count, owners=count, selected_preimages=len(sig)//32, trace_rows=len(sig)//32*64,
                statement_bytes=len(st), owner_table_bytes=len(tables), direct_signature_bytes=len(sig),
                proof_bytes=len(proof), proof_sha256=h(proof).hex(), direct_framed_witness_bytes=direct_wire,
                aggregate_framed_witness_bytes=agg_wire, aggregate_minus_direct_bytes=agg_wire-direct_wire,
                prover_ms=prover_ms, standalone_verify_ms=cold['verify_ms'], warm_verify_ms=verify_times,
                median_warm_verify_ms=statistics.median(verify_times), direct_median_verify_ms=statistics.median(direct_times))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--verify',nargs=3,type=Path,metavar=('STATEMENT','TABLES','PROOF'))
    group.add_argument('--export',type=Path)
    args = parser.parse_args()
    if args.verify:
        st,tables,proof = (p.read_bytes() for p in args.verify)
        _,ms = timed(verify,st,tables,proof)
        print(json.dumps(dict(verified=True,verify_ms=ms,proof_sha256=h(proof).hex())))
        return
    # NTT and coset convention checked with an independently evaluated monomial.
    for n in (16,64):
        r = root(n)
        check(pow(r,n//2,P)==P-1,'root order')
        base = np.array([pow(r,3*i,P) for i in range(n)],dtype=np.int64)[:,None]
        domain = root(n*EXPANSION)
        expected = [pow(GEN*pow(domain,i,P)%P,3,P) for i in range(n*EXPANSION)]
        check(np.array_equal(extend(base).ravel(),expected),'coset polynomial evaluation')
    rows = [bench(c,args.export) for c in (1,2)]
    report = dict(schema=1, source_sha256=h(Path(__file__).read_bytes()).hex(), python=sys.version.split()[0],
                  numpy=np.__version__, machine=platform.machine(), field=P, extension_degree=1, expansion=EXPANSION,
                  queries=QUERIES, terminal=TERMINAL, trace_columns=WIDTH, verifier_preprocessing='public trace LDE included',
                  scope='Experimental unmasked HORS-SHA256 AIR. No zero-knowledge or production soundness claim. Small challenge field. Independent Merkle paths without multiproof compression. Full owner tables charged to both witnesses. CompactSize input witness framing only. Payment digest and prevout ownership supplied externally. No Bitcoin consensus integration or SLH-DSA equivalence.',
                  results=rows)
    print(json.dumps(report,sort_keys=True))
    print('PASS HORS-SHA256 FRI standalone replay | ' + ' | '.join(f"{r['inputs']} input(s): proof {r['proof_bytes']} B, framed delta {r['aggregate_minus_direct_bytes']:+d} B, fresh verify {r['standalone_verify_ms']:.3f} ms" for r in rows))


if __name__ == '__main__':
    main()
