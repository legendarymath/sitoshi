#define _GNU_SOURCE
#include <assert.h>
#include <errno.h>
#include <inttypes.h>
#include <openssl/sha.h>
#include <oqs/oqs.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <ucontext.h>
#include <unistd.h>

/* Research fixture for pure SLH-DSA-SHA2-128s with empty context. The
 * signer takes an expanded key, a 32-byte payment digest and a private
 * staging fd. Only the harness holds a contiguous signature. */
typedef unsigned char Byte;
enum { N=16, A=12, K=14, HP=9, D=7, LEN=35, SIG=7856, STACK=8192 };
enum { WOTS_HASH, WOTS_PK, XMSS_TREE, FORS_TREE, FORS_ROOTS, WOTS_PRF, FORS_PRF };
typedef struct { SHA256_CTX base; const Byte *sk; int fd; size_t written; } Signer;
typedef struct { unsigned layer, kp; uint64_t tree; } Position;
static void require(int ok, const char *what) {
    if (!ok) { fprintf(stderr, "failed: %s\n", what); exit(1); }
}
static void be32(Byte *b, uint32_t v) {
    for (int i=3; i>=0; --i) { b[i]=(Byte)v; v>>=8; }
}
static uint64_t integer(const Byte *p, unsigned len) {
    uint64_t x=0; while (len--) x=(x<<8)|*p++; return x;
}
static void address_hash(SHA256_CTX *out, const Signer *s, Position p,
                         unsigned type, unsigned field1, unsigned field2) {
    Byte a[22]; a[0]=(Byte)p.layer;
    be32(a+1,(uint32_t)(p.tree>>32)); be32(a+5,(uint32_t)p.tree);
    a[9]=(Byte)type; be32(a+10,p.kp); be32(a+14,field1); be32(a+18,field2);
    *out=s->base; SHA256_Update(out,a,sizeof a);
}
static void finish16(SHA256_CTX *hash, Byte out[N]) {
    Byte digest[32]; SHA256_Final(digest,hash); memcpy(out,digest,N);
}
static void tweak(const Signer *s, Position p, unsigned type, unsigned x,
                  unsigned y, const Byte *in, size_t len, Byte out[N]) {
    SHA256_CTX hash; address_hash(&hash,s,p,type,x,y);
    SHA256_Update(&hash,in,len); finish16(&hash,out);
}
static void write_all(int fd, const Byte *p, size_t n) {
    while (n) { ssize_t k=write(fd,p,n); if (k<0 && errno==EINTR) continue;
        require(k>0,"stage write"); p+=k; n-=(size_t)k; }
}
static void emit(Signer *s, const Byte *p, size_t n) {
    write_all(s->fd,p,n); s->written+=n;
}
/* Deterministic signing uses PK.seed as opt_rand. Pure mode prepends
 * the pure-mode octet and the empty-context length to the message. */
static void message_fields(const Byte sk[64], const Byte msg[32], Byte r[N], Byte md[30]) {
    Byte pad[64], inner[32], full[32], prefix[2]={0}, counter[4]={0};
    SHA256_CTX h;
    memset(pad,0x36,sizeof pad); for (unsigned i=0;i<N;i++) pad[i]^=sk[N+i];
    SHA256_Init(&h); SHA256_Update(&h,pad,64); SHA256_Update(&h,sk+2*N,N);
    SHA256_Update(&h,prefix,2); SHA256_Update(&h,msg,32); SHA256_Final(inner,&h);
    for (unsigned i=0;i<64;i++) pad[i]^=0x36^0x5c;
    SHA256_Init(&h); SHA256_Update(&h,pad,64); SHA256_Update(&h,inner,32); finish16(&h,r);
    SHA256_Init(&h); SHA256_Update(&h,r,N); SHA256_Update(&h,sk+2*N,2*N);
    SHA256_Update(&h,prefix,2); SHA256_Update(&h,msg,32); SHA256_Final(inner,&h);
    SHA256_Init(&h); SHA256_Update(&h,r,N); SHA256_Update(&h,sk+2*N,N);
    SHA256_Update(&h,inner,32); SHA256_Update(&h,counter,4); SHA256_Final(full,&h);
    memcpy(md,full,30);
}
static void wots_digits(const Byte msg[N], Byte digits[LEN]) {
    unsigned sum=0;
    for (unsigned i=0;i<N;i++) {
        digits[2*i]=msg[i]>>4; digits[2*i+1]=msg[i]&15;
        sum+=30-digits[2*i]-digits[2*i+1];
    }
    for (int i=LEN-1;i>=2*N;i--) { digits[i]=sum&15; sum>>=4; }
}
/* At the selected XMSS leaf, emit WOTS elements as the chains pass the
 * message digits. Every leaf still supplies its endpoints to T_len. */
static void wots_leaf(Signer *s, Position p, const Byte *digits, Byte out[N]) {
    SHA256_CTX endpoints; address_hash(&endpoints,s,p,WOTS_PK,0,0);
    for (unsigned chain=0;chain<LEN;chain++) {
        Byte value[N]; tweak(s,p,WOTS_PRF,chain,0,s->sk,N,value);
        for (unsigned j=0;;j++) {
            if (digits && digits[chain]==j) emit(s,value,N);
            if (j==15) break;
            tweak(s,p,WOTS_HASH,chain,j,value,N,value);
        }
        SHA256_Update(&endpoints,value,N);
    }
    finish16(&endpoints,out);
}
/* One live left sibling per height. Collect only the selected path. The
 * FORS tree index includes its forest offset at every level. */
static void tree(Signer *s, Position p, int fors, unsigned offset, unsigned target,
                 const Byte *digits, Byte root[N]) {
    unsigned height=fors?A:HP, leaves=1u<<height;
    Byte left[A][N], path[A][N], node[N], pair[2*N];
    for (unsigned j=0;j<leaves;j++) {
        unsigned idx=offset+j;
        if (fors) {
            Byte secret[N]; tweak(s,p,FORS_PRF,0,idx,s->sk,N,secret);
            if (j==target) emit(s,secret,N);
            tweak(s,p,FORS_TREE,0,idx,secret,N,node);
        } else {
            Position leaf=p; leaf.kp=j; wots_leaf(s,leaf,j==target?digits:NULL,node);
        }
        unsigned h=0;
        for (;;) {
            if (h==height) { memcpy(root,node,N); break; }
            if ((j>>h)==((target>>h)^1u)) memcpy(path[h],node,N);
            if (!(idx&1u)) { memcpy(left[h],node,N); break; }
            memcpy(pair,left[h],N); memcpy(pair+N,node,N); idx>>=1; h++;
            tweak(s,p,fors?FORS_TREE:XMSS_TREE,h,idx,pair,sizeof pair,node);
        }
    }
    emit(s,&path[0][0],height*N);
}
static void sign_to_fd(const Byte sk[64], const Byte msg[32], int fd) {
    Signer s={.sk=sk,.fd=fd}; Byte block[64]={0}, r[N], md[30], root[N];
    memcpy(block,sk+2*N,N); SHA256_Init(&s.base); SHA256_Update(&s.base,block,64);
    message_fields(sk,msg,r,md); emit(&s,r,N);
    uint64_t tree_id=integer(md+21,7)&((UINT64_C(1)<<54)-1);
    unsigned leaf=(unsigned)integer(md+28,2)&511;
    Position p={.tree=tree_id,.kp=leaf};
    SHA256_CTX roots; address_hash(&roots,&s,p,FORS_ROOTS,0,0);
    for (unsigned i=0;i<K;i++) {
        unsigned target=0;
        for (unsigned bit=A*i;bit<A*(i+1);bit++) target=(target<<1)|((md[bit/8]>>(7-bit%8))&1);
        tree(&s,p,1,i<<A,target,NULL,root); SHA256_Update(&roots,root,N);
    }
    finish16(&roots,root);
    for (unsigned layer=0;layer<D;layer++) {
        Byte digits[LEN]; wots_digits(root,digits);
        Position subtree={.layer=layer,.tree=tree_id,.kp=0};
        tree(&s,subtree,0,0,leaf,digits,root); leaf=(unsigned)(tree_id&511); tree_id>>=HP;
    }
    require(s.written==SIG && memcmp(root,sk+3*N,N)==0,"signature length or top root");
}

/* Isolated host harness. Deterministic RNG is installed for public test
 * fixtures only. Neither the signer nor the oracle uses production keys. */
static uint32_t rng_counter;
static void fixture_rng(Byte *out, size_t n) {
    while (n) {
        Byte seed[32]="Sitoshi SLH stack fixture", digest[32];
        be32(seed+28,rng_counter++); SHA256(seed,sizeof seed,digest);
        size_t take=n<sizeof digest?n:sizeof digest; memcpy(out,digest,take); out+=take; n-=take;
    }
}
static const Byte *job_sk,*job_msg;
static int job_fd;
static void entry(void) { sign_to_fd(job_sk,job_msg,job_fd); }
static uint64_t thread_ns(void) {
    struct timespec t; require(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock");
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
static int pin_cpu(void) {
    cpu_set_t allowed,one; require(sched_getaffinity(0,sizeof allowed,&allowed)==0,"affinity");
    for (int c=0;c<CPU_SETSIZE;c++) if (CPU_ISSET(c,&allowed)) {
        CPU_ZERO(&one); CPU_SET(c,&one); require(sched_setaffinity(0,sizeof one,&one)==0,"pin"); return c;
    }
    exit(1);
}
static void read_stage(FILE *f, Byte out[SIG]) {
    int fd=fileno(f); require(lseek(fd,0,SEEK_END)==SIG && lseek(fd,0,SEEK_SET)==0,"stage extent");
    size_t used=0;
    while (used<SIG) { ssize_t n=read(fd,out+used,SIG-used); if (n<0 && errno==EINTR) continue;
        require(n>0,"stage read"); used+=(size_t)n; }
}
int main(void) {
    int cpu=pin_cpu(); OQS_init(); OQS_randombytes_custom_algorithm(fixture_rng);
    OQS_SIG *alg=OQS_SIG_new("SLH_DSA_PURE_SHA2_128S");
    require(alg && alg->length_secret_key==64 && alg->length_public_key==32 && alg->length_signature==SIG,"liboqs mechanism");
    Byte sk[2][64], pk[2][32], msg[32], sig[SIG], previous[SIG];
    for (unsigned i=0;i<2;i++) require(OQS_SIG_keypair(alg,pk[i],sk[i])==OQS_SUCCESS,"fixture keygen");
    require(memcmp(pk[0],pk[1],32)!=0,"distinct keys");
    long page=sysconf(_SC_PAGESIZE); require(page>0 && STACK%page==0,"page alignment");
    size_t span=STACK+2*(size_t)page; Byte *area=mmap(NULL,span,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    require(area!=MAP_FAILED,"guard mapping"); Byte *stack=area+page;
    require(mprotect(stack,STACK,PROT_READ|PROT_WRITE)==0,"stack mapping");
    uint64_t cost[2][2],stock_cost[2]; size_t touched[2][2];
    for (unsigned k=0;k<2;k++) {
        for (unsigned j=0;j<32;j++) msg[j]=(Byte)(k*97+j);
        /* Stock timing includes staging the contiguous result. */
        FILE *f=tmpfile(); require(f!=NULL,"stock stage"); size_t size=0;
        uint64_t begin=thread_ns(); require(OQS_SIG_sign(alg,sig,&size,msg,32,sk[k])==OQS_SUCCESS && size==SIG,"stock sign");
        write_all(fileno(f),sig,size); stock_cost[k]=thread_ns()-begin;
        read_stage(f,sig); require(OQS_SIG_verify(alg,msg,32,sig,SIG,pk[k])==OQS_SUCCESS,"stock control"); fclose(f);
        for (unsigned pass=0;pass<2;pass++) {
            Byte fill=pass?0x5a:0xa5; memset(stack,fill,STACK);
            FILE *stage=tmpfile(); require(stage!=NULL,"stream stage"); job_fd=fileno(stage); job_msg=msg; job_sk=sk[k];
            ucontext_t caller,worker; require(getcontext(&worker)==0,"getcontext");
            worker.uc_stack.ss_sp=stack; worker.uc_stack.ss_size=STACK; worker.uc_stack.ss_flags=0; worker.uc_link=&caller;
            makecontext(&worker,entry,0); begin=thread_ns(); require(swapcontext(&caller,&worker)==0,"swapcontext");
            cost[k][pass]=thread_ns()-begin; size_t first=0;
            while (first<STACK && stack[first]==fill) first++;
            touched[k][pass]=STACK-first; read_stage(stage,sig); fclose(stage);
            require(OQS_SIG_verify(alg,msg,32,sig,SIG,pk[k])==OQS_SUCCESS,"independent verification");
            if (!pass) memcpy(previous,sig,SIG); else require(!memcmp(previous,sig,SIG),"deterministic replay");
            msg[0]^=1; require(OQS_SIG_verify(alg,msg,32,sig,SIG,pk[k])!=OQS_SUCCESS,"changed payment"); msg[0]^=1;
            require(OQS_SIG_verify(alg,msg,32,sig,SIG,pk[1-k])!=OQS_SUCCESS,"wrong key");
            require(OQS_SIG_verify(alg,msg,32,sig,SIG-1,pk[k])!=OQS_SUCCESS,"truncation");
            sig[SIG/2]^=1; require(OQS_SIG_verify(alg,msg,32,sig,SIG,pk[k])!=OQS_SUCCESS,"changed signature");
        }
    }
    require(munmap(area,span)==0,"unmap"); OQS_SIG_free(alg);
    printf("{\"status\":\"PASS\",\"liboqs\":\"%s\",\"cpu\":%d,\"signature_B\":%d,\"guarded_stack_B\":%d,\"rows\":[",OQS_version(),cpu,SIG,STACK);
    for (unsigned k=0;k<2;k++) printf("%s{\"fixture\":%u,\"stock_sign_and_stage_ns\":%" PRIu64 ",\"stream_sign_and_stage_ns\":[%" PRIu64 ",%" PRIu64 "],\"touched_stack_lower_bound_B\":[%zu,%zu]}",k?",":"",k,stock_cost[k],cost[k][0],cost[k][1],touched[k][0],touched[k][1]);
    puts("],\"scope\":\"Linux host, warm crypto library, deterministic streamed signing and randomized stock signing. CPU times include staging writes. Guard covers the signer call stack. Caller key, file storage, library globals and provider allocations are outside it. No physical-device or leakage measurement.\"}");
    OQS_destroy(); return 0;
}
