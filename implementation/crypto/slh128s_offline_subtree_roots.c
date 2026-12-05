#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <inttypes.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Public subtree roots retained by an offline SLH-DSA-SHA2-128s signer.
 * Only top-layer authentication-path construction is timed. The WOTS+
 * signature on the child root comes from the independent liboqs fixture.
 * Every cache is disposable and can be regenerated from the ordinary key. */
enum { N = 16, HEIGHT = 9, CHAINS = 35, PATH_BYTES = HEIGHT*N,
       SIG_BYTES = 7856, MAX_CACHE = 64*N, PROFILES = 3 };
typedef uint8_t Node[N];
typedef struct { SHA256_CTX prefix; Node secret, root; unsigned leaves; } Tree;
typedef struct { unsigned cut; size_t bytes; const uint8_t *data; } Cache;
typedef struct { Tree tree; uint8_t pk[32], sk[64], cap[PROFILES][MAX_CACHE]; } Wallet;
static const unsigned cuts[PROFILES] = {9,5,3};
static const unsigned orders[6][PROFILES] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};

static void check(int ok, const char *what) {
    if (!ok) { fprintf(stderr, "FAIL %s\n", what); exit(1); }
}
static uint64_t cpu_ns(void) {
    struct timespec t;
    check(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return (uint64_t)t.tv_sec*UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
static int pin_core(void) {
    cpu_set_t allowed, one;
    check(sched_getaffinity(0, sizeof allowed, &allowed) == 0, "read affinity");
    for (int i=0; i<CPU_SETSIZE; ++i) if (CPU_ISSET(i, &allowed)) {
        CPU_ZERO(&one); CPU_SET(i, &one);
        check(sched_setaffinity(0, sizeof one, &one) == 0, "pin core");
        return i;
    }
    check(0, "empty affinity"); return -1;
}
static void be32(uint8_t *p, uint32_t x) {
    p[0]=(uint8_t)(x>>24); p[1]=(uint8_t)(x>>16); p[2]=(uint8_t)(x>>8); p[3]=(uint8_t)x;
}
/* FIPS 205 compressed address, top layer 6, tree address zero. */
static void address_hash(const Tree *t, unsigned type, unsigned keypair,
                         unsigned word6, unsigned word7, const uint8_t *input,
                         size_t bytes, Node out) {
    uint8_t address[22]={6}, digest[SHA256_DIGEST_LENGTH];
    address[9]=(uint8_t)type; be32(address+10,keypair);
    be32(address+14,word6); be32(address+18,word7);
    SHA256_CTX h=t->prefix;
    SHA256_Update(&h,address,sizeof address); SHA256_Update(&h,input,bytes);
    SHA256_Final(digest,&h); memcpy(out,digest,N);
}
static void leaf(Tree *t, unsigned index, Node out) {
    uint8_t ends[CHAINS*N];
    ++t->leaves;
    for (unsigned i=0; i<CHAINS; ++i) {
        uint8_t *x=ends+i*N;
        address_hash(t,5,index,i,0,t->secret,N,x);
        for (unsigned j=0; j<15; ++j) address_hash(t,0,index,i,j,x,N,x);
    }
    address_hash(t,1,index,0,0,ends,sizeof ends,out);
}
static void parent(const Tree *t, unsigned height, unsigned index,
                   const Node left, const Node right, Node out) {
    uint8_t children[2*N];
    memcpy(children,left,N); memcpy(children+N,right,N);
    address_hash(t,2,0,height,index,children,sizeof children,out);
}
static void subtree(Tree *t, unsigned height, unsigned index, const Cache *cache, Node out) {
    if (cache && height==cache->cut) { memcpy(out,cache->data+index*N,N); return; }
    if (height==0) { leaf(t,index,out); return; }
    Node left,right;
    subtree(t,height-1,2*index,cache,left);
    subtree(t,height-1,2*index+1,cache,right);
    parent(t,height,index,left,right,out);
}
static Cache view(const Wallet *w, unsigned profile) {
    Cache c={cuts[profile],(size_t)N<<(HEIGHT-cuts[profile]),w->cap[profile]};
    return c;
}
/* Release the path only after computing the funded root. A missing cache
 * selects direct reconstruction. Cache data contains no signing state. */
static int checked_path(Tree *t, unsigned index, const Cache *cache, uint8_t *out) {
    if (index>=(1u<<HEIGHT)) return 0;
    if (cache && (!cache->data || cache->cut>HEIGHT ||
                  cache->bytes!=((size_t)N<<(HEIGHT-cache->cut)))) return 0;
    uint8_t path[PATH_BYTES]; Node current;
    leaf(t,index,current);
    for (unsigned h=0; h<HEIGHT; ++h) {
        uint8_t *sibling=path+h*N;
        subtree(t,h,index^1u,cache,sibling);
        if (index&1u) parent(t,h+1,index>>1,sibling,current,current);
        else parent(t,h+1,index>>1,current,sibling,current);
        index>>=1;
    }
    if (memcmp(current,t->root,N)!=0) return 0;
    memcpy(out,path,sizeof path); return 1;
}
/* Pure signing with empty context. H_msg supplies 21 FORS bytes then
 * 7 tree-index bytes. The high 9 of the 54 used tree bits select layer 6. */
static unsigned top_index(const uint8_t *sig, const uint8_t *pk, const uint8_t msg[32]) {
    uint8_t inner[N+2*N+2+32]={0}, mgf[2*N+32+4]={0}, digest[32];
    memcpy(inner,sig,N); memcpy(inner+N,pk,2*N); memcpy(inner+3*N+2,msg,32);
    memcpy(mgf,sig,N); memcpy(mgf+N,pk,N);
    SHA256(inner,sizeof inner,mgf+2*N); SHA256(mgf,sizeof mgf,digest);
    uint64_t tree=0;
    for (unsigned i=21; i<28; ++i) tree=(tree<<8)|digest[i];
    return (unsigned)((tree>>45)&511u);
}
static void prepare(OQS_SIG *alg, Wallet *w, unsigned wallet) {
    check(OQS_SIG_keypair(alg,w->pk,w->sk)==OQS_SUCCESS,"key generation");
    check(memcmp(w->sk+32,w->pk,32)==0,"FIPS secret/public encoding");
    uint8_t block[64]={0}; Tree *t=&w->tree;
    memcpy(block,w->pk,N); memcpy(t->secret,w->sk,N); memcpy(t->root,w->pk+N,N);
    SHA256_Init(&t->prefix); SHA256_Update(&t->prefix,block,sizeof block);
    for (unsigned profile=1; profile<PROFILES; ++profile) {
        Cache c=view(w,profile); Node root;
        t->leaves=0; uint64_t start=cpu_ns();
        for (unsigned i=0; i<c.bytes/N; ++i)
            subtree(t,c.cut,i,NULL,w->cap[profile]+i*N);
        subtree(t,HEIGHT,0,&c,root);
        uint64_t elapsed=cpu_ns()-start;
        check(t->leaves==512 && memcmp(root,t->root,N)==0,"provisioning root");
        printf("{\"wallet\":%u,\"cache_bytes\":%zu,\"build_and_check_cpu_ns\":%" PRIu64 "}\n",wallet,c.bytes,elapsed);
    }
}
static void withheld(Tree *t, unsigned index, const Cache *c) {
    uint8_t out[PATH_BYTES], untouched[PATH_BYTES];
    memset(untouched,0xa5,sizeof untouched); memcpy(out,untouched,sizeof out);
    check(!checked_path(t,index,c,out) && memcmp(out,untouched,sizeof out)==0,"bad cache released path");
}
static void payment(OQS_SIG *alg, Wallet *w, const Wallet *other, unsigned wallet, unsigned p) {
    uint8_t msg[32]="Sitoshi offline subtree test", sig[SIG_BYTES], rebuilt[SIG_BYTES];
    msg[30]=(uint8_t)wallet; msg[31]=(uint8_t)p;
    size_t len=0;
    check(OQS_SIG_sign(alg,sig,&len,msg,sizeof msg,w->sk)==OQS_SUCCESS && len==SIG_BYTES,"fixture signature");
    check(OQS_SIG_verify(alg,msg,sizeof msg,sig,len,w->pk)==OQS_SUCCESS,"fixture verify");
    unsigned index=top_index(sig,w->pk,msg); Tree *t=&w->tree;
    uint64_t elapsed[PROFILES]; unsigned leaves[PROFILES];
    for (unsigned j=0; j<PROFILES; ++j) {
        unsigned profile=orders[p][j]; Cache c=view(w,profile); uint8_t path[PATH_BYTES];
        t->leaves=0; uint64_t start=cpu_ns();
        int ok=checked_path(t,index,profile?&c:NULL,path);
        elapsed[profile]=cpu_ns()-start; leaves[profile]=t->leaves;
        check(ok && leaves[profile]==(1u<<cuts[profile]),"path root or leaf count");
        check(memcmp(sig+len-PATH_BYTES,path,PATH_BYTES)==0,"liboqs path disagreement");
        memcpy(rebuilt,sig,len); memcpy(rebuilt+len-PATH_BYTES,path,PATH_BYTES);
        check(OQS_SIG_verify(alg,msg,sizeof msg,rebuilt,len,w->pk)==OQS_SUCCESS,"rebuilt approval");
    }
    for (unsigned profile=1; profile<PROFILES; ++profile) {
        Cache bad=view(w,profile); uint8_t damaged[MAX_CACHE];
        memcpy(damaged,bad.data,bad.bytes); damaged[((index>>bad.cut)^1u)*N]^=1;
        bad.data=damaged; withheld(t,index,&bad);
        bad=view(other,profile); withheld(t,index,&bad);
        bad=view(w,profile); --bad.bytes; withheld(t,index,&bad);
    }
    printf("{\"wallet\":%u,\"payment\":%u,\"index\":%u,\"order\":[%u,%u,%u],\"leaves\":[%u,%u,%u],\"path_cpu_ns\":[%" PRIu64 ",%" PRIu64 ",%" PRIu64 "]}\n",wallet,p,index,orders[p][0],orders[p][1],orders[p][2],leaves[0],leaves[1],leaves[2],elapsed[0],elapsed[1],elapsed[2]);
}
int main(void) {
    int cpu=pin_core(); OQS_init();
    OQS_SIG *alg=OQS_SIG_new("SLH_DSA_PURE_SHA2_128S");
    if (!alg) alg=OQS_SIG_new("SLH-DSA-SHA2-128s");
    check(alg && alg->length_public_key==32 && alg->length_secret_key==64 && alg->length_signature==SIG_BYTES,"pure SHA2-128s availability");
    Wallet wallets[2]={0};
    for (unsigned i=0; i<2; ++i) prepare(alg,&wallets[i],i);
    for (unsigned i=0; i<2; ++i) for (unsigned p=0; p<6; ++p)
        payment(alg,&wallets[i],&wallets[i^1u],i,p);
    printf("{\"status\":\"PASS\",\"cpu\":%d,\"liboqs\":\"%s\",\"algorithm\":\"%s\",\"payments\":12,\"path_checks\":36,\"bad_caches_withheld\":72,\"cache_bytes_by_profile\":[0,256,1024],\"scope\":\"Pinned host thread, independent top-path generation and funded-root check. Cache storage figures exclude working memory. Full signing, device flash reads, provisioning persistence and leakage are unmeasured.\"}\n",cpu,OQS_version(),alg->method_name);
    OQS_MEM_cleanse(wallets,sizeof wallets); OQS_SIG_free(alg); OQS_destroy(); return 0;
}
