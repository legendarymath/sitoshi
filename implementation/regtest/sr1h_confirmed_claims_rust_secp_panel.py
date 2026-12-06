"""Measure SR-1H public claim derivation beside the signatures on a confirmed spend.

Run from the repository root. Only the final public JSON survives the private regtest.
"""
import base64
import collections
import contextlib
import ctypes as ct
import hashlib
import http.client
import json
import os
from pathlib import Path
import random
import re
import shutil
import socket
import statistics
import struct
import subprocess
import tempfile
import time
from decimal import Decimal

N = 255
FIXTURES = 16
DEST = Path('benchmarks/sr1h_confirmed_claims_rust_secp_panel.json')
MANIFEST = '''[package]
name = "sitoshi_claim_panel"
version = "0.1.0"
edition = "2021"
[lib]
crate-type = ["cdylib"]
[dependencies]
secp256k1 = "=0.29.1"
'''
RUST = r'''
use secp256k1::{schnorr::Signature, Message, PublicKey, Scalar, Secp256k1, VerifyOnly, XOnlyPublicKey};
use std::{ffi::c_void, slice, sync::OnceLock};

#[link(name="crypto")]
extern "C" {
    fn EVP_sha512() -> *const c_void;
    fn HMAC(md: *const c_void, key: *const u8, kl: i32, msg: *const u8, ml: usize,
            out: *mut u8, len: *mut u32) -> *mut u8;
    fn SHA256(msg: *const u8, len: usize, out: *mut u8) -> *mut u8;
}
fn ctx() -> &'static Secp256k1<VerifyOnly> {
    static CTX: OnceLock<Secp256k1<VerifyOnly>> = OnceLock::new();
    CTX.get_or_init(Secp256k1::verification_only)
}
fn child(pk: &PublicKey, chain: &[u8], index: u32) -> Option<(PublicKey, [u8;32])> {
    if index >= (1 << 31) { return None; }
    let mut msg = [0u8;37];
    msg[..33].copy_from_slice(&pk.serialize());
    msg[33..].copy_from_slice(&index.to_be_bytes());
    let mut digest = [0u8;64];
    let mut len = 0;
    let result = unsafe { HMAC(EVP_sha512(), chain.as_ptr(), 32, msg.as_ptr(), msg.len(), digest.as_mut_ptr(), &mut len) };
    if result.is_null() || len != 64 { return None; }
    let tweak = Scalar::from_be_bytes(digest[..32].try_into().ok()?).ok()?;
    Some((pk.add_exp_tweak(ctx(), &tweak).ok()?, digest[32..].try_into().ok()?))
}
fn matches(branch: &(PublicKey,[u8;32]), row: &[u8], prefix: &[u8]) -> Option<bool> {
    let index = u32::from_le_bytes(row[..4].try_into().ok()?);
    let (pk, _) = child(&branch.0, &branch.1, index)?;
    let internal = pk.x_only_public_key().0;
    let mut msg = [0u8;96];
    msg[..64].copy_from_slice(prefix);
    msg[64..].copy_from_slice(&internal.serialize());
    let mut hash = [0u8;32];
    if unsafe { SHA256(msg.as_ptr(), msg.len(), hash.as_mut_ptr()) }.is_null() { return None; }
    let scalar = Scalar::from_be_bytes(hash).ok()?;
    let (out, _) = internal.add_tweak(ctx(), &scalar).ok()?;
    Some(row[4..6] == [0x51,0x20] && out.serialize()[..] == row[6..])
}
// Buffers come from the Python driver: account=65 B, prefix=64 B, rows=38*n B.
#[no_mangle]
pub unsafe extern "C" fn claims(account: *const u8, prefix: *const u8, rows: *const u8, n: usize) -> usize {
    let acct = slice::from_raw_parts(account,65);
    let prefix = slice::from_raw_parts(prefix,64);
    let pk = match PublicKey::from_slice(&acct[..33]) { Ok(v) => v, Err(_) => return 0 };
    let branch = match child(&pk,&acct[33..],0) { Some(v) => v, None => return 0 };
    slice::from_raw_parts(rows,n*38).chunks_exact(38).filter(|r| matches(&branch,r,prefix) == Some(true)).count()
}
fn signature_ok(row: &[u8]) -> Option<()> {
    let key = XOnlyPublicKey::from_slice(&row[..32]).ok()?;
    let msg = Message::from_digest_slice(&row[32..64]).ok()?;
    let sig = Signature::from_slice(&row[64..]).ok()?;
    ctx().verify_schnorr(&sig,&msg,&key).ok()
}
#[no_mangle]
pub unsafe extern "C" fn schnorr(rows: *const u8,n: usize) -> usize {
    slice::from_raw_parts(rows,n*128).chunks_exact(128).filter(|r| signature_ok(r).is_some()).count()
}
type Verify = unsafe extern "C" fn(*const c_void,*const u8,usize,*const u8,usize,*const u8) -> i32;
#[no_mangle]
pub unsafe extern "C" fn pq(f: Verify, alg: *const c_void, data: *const u8, pk: usize,
                            sig: usize, fixtures: usize, checks: usize) -> usize {
    let stride = 32+pk+sig;
    let mut passed = 0;
    for i in 0..checks {
        let row = data.add(stride*(i%fixtures));
        if f(alg,row,32,row.add(32+pk),sig,row.add(32)) == 0 { passed += 1; }
    }
    passed
}
'''


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(b):
    return hashlib.sha256(b).digest()


def file_hash(p):
    with open(p, 'rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def mapped(prefix):
    for line in Path('/proc/self/maps').read_text().splitlines():
        parts = line.split(None, 5)
        if len(parts) == 6:
            path = Path(parts[5])
            if path.name.startswith(prefix) and path.is_file():
                return path.resolve()
    raise RuntimeError('No loaded library matching ' + prefix)


def native(tmp):
    src = tmp / 'src'
    src.mkdir()
    (src / 'lib.rs').write_text(RUST)
    (tmp / 'Cargo.toml').write_text(MANIFEST)
    crypto = mapped('libcrypto.so')
    (tmp / 'libcrypto.so').symlink_to(crypto)
    env = dict(os.environ, CARGO_TARGET_DIR=str(tmp / 'target'))
    env['LIBRARY_PATH'] = str(tmp) + os.pathsep + env.get('LIBRARY_PATH', '')
    cmd = ['cargo', 'build', '--offline', '--release', '--manifest-path', str(tmp / 'Cargo.toml')]
    subprocess.run(cmd, check=True, env=env, timeout=180)
    so = tmp / 'target/release/libsitoshi_claim_panel.so'
    lib = ct.CDLL(str(so))
    b, z, p = ct.c_char_p, ct.c_size_t, ct.c_void_p
    for name, args in [('claims',[b,b,b,z]), ('schnorr',[b,z]), ('pq',[p,p,b,z,z,z,z])]:
        fn = getattr(lib, name)
        fn.argtypes, fn.restype = args, z
    meta = {'secp256k1_crate':'0.29.1', 'cargo_lock':(tmp/'Cargo.lock').read_text(),
            'rustc':subprocess.check_output(['rustc','-Vv'],text=True).strip(),
            'panel_sha256':file_hash(so), 'libcrypto':str(crypto), 'libcrypto_sha256':file_hash(crypto)}
    return lib, meta


@contextlib.contextmanager
def regtest(tmp):
    data = tmp / 'node'
    data.mkdir()
    with socket.socket() as sock:
        sock.bind(('127.0.0.1',0))
        port = sock.getsockname()[1]
    exe = shutil.which('bitcoind')
    need(exe, 'bitcoind is missing from PATH')
    log = tmp / 'core.log'
    with log.open('wb') as stream:
        proc = subprocess.Popen([exe, '-regtest', '-server', '-listen=0', '-dnsseed=0',
            '-fallbackfee=0.00010000', '-printtoconsole=1', '-datadir='+str(data),
            '-rpcport='+str(port)], stdout=stream, stderr=subprocess.STDOUT)
    def rpc(method, *params, wallet=False):
        cookie = (data/'regtest'/'.cookie').read_bytes().strip()
        conn = http.client.HTTPConnection('127.0.0.1',port,timeout=60)
        headers = {'Authorization':'Basic '+base64.b64encode(cookie).decode(), 'Content-Type':'application/json'}
        try:
            conn.request('POST','/wallet/panel' if wallet else '/',json.dumps({'id':1,'method':method,'params':params}),headers)
            res = json.loads(conn.getresponse().read(), parse_float=Decimal)
        finally:
            conn.close()
        need(res['error'] is None, method+' '+str(res['error']))
        return res['result']
    try:
        for _ in range(300):
            need(proc.poll() is None, 'bitcoind exited: '+log.read_text(errors='replace')[-1500:]) if proc.poll() is not None else None
            try:
                if rpc('getblockchaininfo')['chain'] == 'regtest':
                    break
            except (OSError, RuntimeError, ValueError, http.client.HTTPException):
                time.sleep(0.1)
        else:
            raise RuntimeError('private regtest startup timed out')
        yield rpc
    finally:
        if proc.poll() is None:
            proc.terminate()
            try:
                proc.wait(20)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()


def account_bytes(encoded):
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    n = 0
    for ch in encoded:
        n = n*58 + alphabet.index(ch)
    raw = b'\0'*(len(encoded)-len(encoded.lstrip('1'))) + n.to_bytes((n.bit_length()+7)//8,'big')
    need(len(raw)==82 and sha(sha(raw[:-4]))[:4]==raw[-4:], 'extended key checksum')
    need(raw[:5]==bytes.fromhex('043587cf03') and raw[9:13]==bytes.fromhex('80000000'), 'regtest account origin')
    return raw[45:78]+raw[13:45]


def sats(value):
    exact = Decimal(value)*100000000
    need(exact == int(exact), 'fractional satoshi')
    return int(exact)


def string_field(raw):
    need(len(raw)<253, 'fixture script needs multibyte CompactSize')
    return bytes([len(raw)])+raw


def make_spend(rpc):
    rpc('createwallet','panel')
    def w(method,*args):
        return rpc(method,*args,wallet=True)
    mine = w('getnewaddress','','bech32')
    rpc('generatetoaddress',101,mine)
    descriptors = [d['desc'] for d in w('listdescriptors')['descriptors'] if d.get('active') and not d.get('internal') and d['desc'].startswith('tr(')]
    need(len(descriptors)==1,'expected an active external tr descriptor')
    desc = descriptors[0]
    match = re.fullmatch(r"tr\(\[[0-9a-fA-F]{8}/86[h']/1[h']/0[h']\](tpub[1-9A-HJ-NP-Za-km-z]+)/0/\*\)#[a-z0-9]+",desc)
    need(match,'unexpected public BIP-86 descriptor: '+desc)
    acct = account_bytes(match.group(1))
    addresses = rpc('deriveaddresses',desc,[0,N-1])
    need(len(set(addresses))==N,'duplicate derived address')
    fund = w('sendmany','',{a:0.001 for a in addresses})
    block = rpc('generatetoaddress',1,mine)[0]
    tx = rpc('getrawtransaction',fund,True,block)
    outputs = {o['scriptPubKey'].get('address'):o for o in tx['vout']}
    order = list(range(N))
    random.Random(1865).shuffle(order)
    prev = []
    for index in order:
        o = outputs[addresses[index]]
        u = rpc('gettxout',fund,o['n'],False)
        spk = bytes.fromhex(o['scriptPubKey']['hex'])
        need(u and u['confirmations']>=1 and u['scriptPubKey']['hex']==spk.hex(), 'confirmed script mismatch')
        need(len(spk)==34 and spk[:2]==b'\x51\x20' and sats(u['value'])==sats(o['value'])==100000,'funding fixture')
        prev.append({'index':index,'txid':fund,'vout':o['n'],'amount_sat':100000,'script':spk.hex()})
    inputs = [{'txid':p['txid'],'vout':p['vout']} for p in prev]
    raw = rpc('createrawtransaction',inputs,{mine:float(Decimal(N*100000-50000)/100000000)})
    signed = w('signrawtransactionwithwallet',raw)
    need(signed['complete'],'wallet signing was incomplete')
    spend = rpc('sendrawtransaction',signed['hex'])
    mined = rpc('generatetoaddress',1,mine)[0]
    confirmed = rpc('getrawtransaction',spend,True,mined)
    vin = confirmed['vin']
    need([(v['txid'],v['vout']) for v in vin]==[(p['txid'],p['vout']) for p in prev],'confirmed input order')
    le32 = lambda n: struct.pack('<I',n)
    le64 = lambda n: struct.pack('<Q',n)
    outs = b''.join(le64(sats(o['value']))+string_field(bytes.fromhex(o['scriptPubKey']['hex'])) for o in confirmed['vout'])
    common = (b'\0\0'+struct.pack('<iI',confirmed['version'],confirmed['locktime'])
              +sha(b''.join(bytes.fromhex(v['txid'])[::-1]+le32(v['vout']) for v in vin))
              +sha(b''.join(le64(p['amount_sat']) for p in prev))
              +sha(b''.join(string_field(bytes.fromhex(p['script'])) for p in prev))
              +sha(b''.join(le32(v['sequence']) for v in vin))+sha(outs)+b'\0')
    prefix = sha(b'TapSighash')*2
    claims, sigs = [], []
    for pos,(v,p) in enumerate(zip(vin,prev,strict=True)):
        witness = v['txinwitness']
        need(v['scriptSig']['hex']=='' and len(witness)==1 and len(witness[0])==128,'expected default key-path signature')
        script = bytes.fromhex(p['script'])
        digest = sha(prefix+common+le32(pos))
        claims.append(le32(p['index'])+script)
        sigs.append(script[2:]+digest+bytes.fromhex(witness[0]))
        p['sighash'] = digest.hex()
    public = {'descriptor':desc,'funding_block':block,'funding_hex':tx['hex'],'spend_block':mined,
              'spend_hex':confirmed['hex'],'prevouts_in_spend_order':prev,'core':rpc('getnetworkinfo')['subversion']}
    return public, acct, b''.join(claims), b''.join(sigs)


def changed(data,offset):
    return data[:offset]+bytes([data[offset]^1])+data[offset+1:]


def pq_tasks(lib,stack):
    import oqs
    enabled = oqs.get_enabled_sig_mechanisms()
    def norm(s):
        return re.sub('[^A-Z0-9]','',s.upper())
    algs = [('MLDSA44',1024),('FALCONPADDED512',2306),('SLHDSAPURESHA2128S',496)]
    path = mapped('liboqs.so')
    oq = ct.CDLL(str(path))
    oq.OQS_SIG_new.argtypes, oq.OQS_SIG_new.restype = [ct.c_char_p],ct.c_void_p
    oq.OQS_SIG_free.argtypes, oq.OQS_SIG_free.restype = [ct.c_void_p],None
    verify = ct.cast(oq.OQS_SIG_verify,ct.c_void_p)
    tasks, fixtures = {}, {}
    for normalized,count in algs:
        names = [name for name in enabled if norm(name)==normalized or (normalized=='SLHDSAPURESHA2128S' and norm(name)=='SLHDSASHA2128S')]
        need(names,'missing stock algorithm '+normalized)
        name = names[0]
        alg = oq.OQS_SIG_new(name.encode())
        need(alg,'OQS_SIG_new '+name)
        stack.callback(oq.OQS_SIG_free,alg)
        records = []
        for i in range(FIXTURES):
            msg = sha(name.encode()+struct.pack('<I',i))
            with oqs.Signature(name) as signer:
                pk = signer.generate_keypair()
                sig = signer.sign(msg)
                need(signer.verify(msg,sig,pk),'stock positive fixture '+name)
            records.append((msg,pk,sig))
        kl,sl = len(records[0][1]),len(records[0][2])
        need(all((len(m),len(k),len(s))==(32,kl,sl) for m,k,s in records),'unexpected variable record width')
        blob = b''.join(m+k+s for m,k,s in records)
        def run(data=blob,checks=count,handle=alg,k=kl,s=sl):
            return lib.pq(verify,handle,data,k,s,FIXTURES,checks)
        need(run(changed(blob,0),FIXTURES)==FIXTURES-1,'stock changed-message control '+name)
        tasks[name]=(run,count)
        fixtures[name]={'public_key_bytes':kl,'signature_bytes':sl,'message_bytes':32,'records_hex':[ (m+k+s).hex() for m,k,s in records]}
    return tasks,fixtures,{'liboqs':str(path),'liboqs_sha256':file_hash(path)}


def main():
    need(DEST.parent.is_dir(),'run from the repository root')
    with tempfile.TemporaryDirectory(prefix='sitoshi-claims-rust-') as scratch, contextlib.ExitStack() as stack:
        tmp = Path(scratch)
        lib,meta = native(tmp)
        with regtest(tmp) as rpc:
            spend,acct,rows,sigs = make_spend(rpc)
        core = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0,{core})
        prefix = sha(b'TapTweak')*2
        tasks = {'recovery_claims':(lambda:lib.claims(acct,prefix,rows,N),N), 'confirmed_schnorr':(lambda:lib.schnorr(sigs,N),N)}
        need(lib.claims(acct,prefix,changed(rows,0),N)==N-1,'changed derivation index control')
        need(lib.claims(acct,prefix,changed(rows,6),N)==N-1,'changed prevout control')
        need(lib.schnorr(changed(sigs,32),N)==N-1,'changed Bitcoin digest control')
        extra,pq_public,pq_meta = pq_tasks(lib,stack)
        tasks.update(extra)
        meta.update(pq_meta)
        for name,(fn,count) in tasks.items():
            need(fn()==count,'warmup failed '+name)
        names = list(tasks)
        rounds = []
        for r in range(10):
            base = names if r<5 else names[::-1]
            order = base[r%5:]+base[:r%5]
            times = {}
            for name in order:
                fn,count = tasks[name]
                start = time.thread_time_ns()
                passed = fn()
                elapsed = time.thread_time_ns()-start
                need(passed==count and elapsed>0,'native timing validation '+name)
                times[name]=elapsed
            rounds.append({'order':order,'thread_cpu_ns':times})
        for name in names:
            positions = collections.Counter(r['order'].index(name) for r in rounds)
            need(positions==dict.fromkeys(range(5),2),'timing order imbalance')
        median = {n:statistics.median(r['thread_cpu_ns'][n] for r in rounds) for n in names}
        ratios = {n:statistics.median(r['thread_cpu_ns']['recovery_claims']/r['thread_cpu_ns'][n] for r in rounds) for n in names[1:]}
        result = {'status':'PASS','pinned_logical_cpu':core,'cpu_model':next((s.split(':',1)[1].strip() for s in Path('/proc/cpuinfo').read_text().splitlines() if s.startswith('model name')),'unknown'),
                  'libraries':meta,'driver_sha256':file_hash(__file__),'bitcoin_fixture':spend,'pq_fixtures':pq_public,
                  'checks_per_round':{n:v[1] for n,v in tasks.items()},'rounds':rounds,'median_thread_cpu_ns':median,
                  'median_paired_claim_time_over_reference':ratios,'scope':'Warm native verification on one logical CPU. Claim timing includes one external branch derivation, 255 child derivations, TapTweaks and script comparisons. Schnorr timing includes parsing fixed records and verifying confirmed signatures. Digest construction and Core validation run outside the timers. Each PQ panel cycles through 16 distinct valid records. These timings cover the public derivation part of SR-1H. Full proof reception and consumer-host qualification remain open.'}
        payload = json.dumps(result,indent=2,allow_nan=False)+'\n'
        with tempfile.NamedTemporaryFile(mode='w',dir=DEST.parent,prefix='.'+DEST.stem+'-',delete=False) as f:
            pending = Path(f.name)
            try:
                f.write(payload)
                f.flush()
                os.fsync(f.fileno())
            except BaseException:
                pending.unlink(missing_ok=True)
                raise
        try:
            need(json.loads(pending.read_text())==result,'dataset round trip failed')
            os.replace(pending,DEST)
        finally:
            pending.unlink(missing_ok=True)
        print(json.dumps({'status':'PASS','dataset':str(DEST),'sha256':file_hash(DEST),'median_thread_cpu_ns':median,'median_paired_claim_time_over_reference':ratios}))


if __name__=='__main__':
    main()
