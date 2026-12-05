#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <ctype.h>
#include <inttypes.h>
#include <sched.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <time.h>
#include <ucontext.h>
#include <unistd.h>

/* Linux host experiment. The sink represents a receiver outside the signer.
 * Secret keys and private chain values are never written to the report. */
typedef uint8_t byte;
enum { N=16, SIG_BYTES=7856, CHAINS=35, XMSS_HEIGHT=9, FORS_HEIGHT=12, FORS_TREES=14 };
enum { WOTS_HASH, WOTS_PK, TREE, FORS_TREE, FORS_ROOTS, WOTS_PRF, FORS_PRF };
typedef struct { byte b[22]; } Address;
typedef struct { SHA256_CTX prefix; const byte *sk; } Hashes;
typedef struct { byte *out; size_t used; int failed; } Sink;

static void be32(byte *p, uint32_t x) {
    for (int i=3; i>=0; --i) { p[i]=(byte)x; x >>= 8; }
}
static Address address(unsigned layer, uint64_t tree, unsigned type, unsigned keypair) {
    Address a={{0}};
    a.b[0]=(byte)layer;
    for (int i=8; i>=1; --i) { a.b[i]=(byte)tree; tree >>= 8; }
    a.b[9]=(byte)type;
    be32(a.b+10,keypair);
    return a;
}
static SHA256_CTX start_hash(const Hashes *h, Address a) {
    SHA256_CTX c=h->prefix;
    SHA256_Update(&c,a.b,sizeof(a.b));
    return c;
}
static void finish16(SHA256_CTX *c, byte out[N]) {
    byte digest[32];
    SHA256_Final(digest,c);
    memcpy(out,digest,N);
}
static void node_hash(const Hashes *h, Address a, const byte left[N], const byte *right, byte out[N]) {
    SHA256_CTX c=start_hash(h,a);
    SHA256_Update(&c,left,N);
    if (right) SHA256_Update(&c,right,N);
    finish16(&c,out);
}
static void emit(Sink *s, const byte piece[N]) {
    if (s->used > SIG_BYTES-N) { s->failed=1; return; }
    memcpy(s->out+s->used,piece,N);
    s->used+=N;
}
static void wots_digits(const byte msg[N], unsigned digits[CHAINS]) {
    unsigned checksum=0;
    for (unsigned i=0; i<N; ++i) {
        digits[2*i]=msg[i]>>4;
        digits[2*i+1]=msg[i]&15;
        checksum+=30-digits[2*i]-digits[2*i+1];
    }
    digits[32]=checksum>>8;
    digits[33]=(checksum>>4)&15;
    digits[34]=checksum&15;
}
/* Compress chain endpoints as they are produced. Only the selected leaf emits a signature. */
static void wots_leaf(const Hashes *h, unsigned layer, uint64_t tree, unsigned leaf,
                      const unsigned *digits, Sink *sink, byte out[N]) {
    SHA256_CTX endpoints=start_hash(h,address(layer,tree,WOTS_PK,leaf));
    Address prf=address(layer,tree,WOTS_PRF,leaf), chain=address(layer,tree,WOTS_HASH,leaf);
    for (unsigned i=0; i<CHAINS; ++i) {
        byte value[N];
        be32(prf.b+14,i);
        be32(chain.b+14,i);
        node_hash(h,prf,h->sk,NULL,value);
        for (unsigned j=0; j<=15; ++j) {
            if (digits && digits[i]==j) emit(sink,value);
            if (j==15) break;
            be32(chain.b+18,j);
            node_hash(h,chain,value,NULL,value);
        }
        SHA256_Update(&endpoints,value,N);
    }
    finish16(&endpoints,out);
}
/* At height k, stack[k] holds the completed left sibling until its right sibling arrives. */
static void sign_tree(const Hashes *h, unsigned layer, uint64_t tree, unsigned keypair,
                      unsigned base, unsigned target, const unsigned *digits, Sink *sink, byte root[N]) {
    const int xmss=(digits!=NULL);
    unsigned depth=xmss ? XMSS_HEIGHT : FORS_HEIGHT;
    byte stack[FORS_HEIGHT+1][N], auth[FORS_HEIGHT][N];
    Address parent=address(layer,tree,xmss ? TREE : FORS_TREE,xmss ? 0 : keypair);
    Address secret=address(layer,tree,FORS_PRF,keypair);
    for (unsigned i=0; i<(1u<<depth); ++i) {
        byte node[N];
        if (xmss) {
            wots_leaf(h,layer,tree,i,i==target ? digits : NULL,sink,node);
        } else {
            be32(secret.b+18,base+i);
            node_hash(h,secret,h->sk,NULL,node);
            if (i==target) emit(sink,node);
            be32(parent.b+14,0);
            be32(parent.b+18,base+i);
            node_hash(h,parent,node,NULL,node);
        }
        unsigned level=0;
        for (;;) {
            if (level<depth && (i>>level)==((target>>level)^1u)) memcpy(auth[level],node,N);
            if (((i>>level)&1u)==0) break;
            be32(parent.b+14,level+1);
            be32(parent.b+18,(base+i)>>(level+1));
            node_hash(h,parent,stack[level],node,node);
            ++level;
        }
        memcpy(stack[level],node,N);
    }
    for (unsigned j=0; j<depth; ++j) emit(sink,auth[j]);
    memcpy(root,stack[depth],N);
}
static void message_fields(const byte sk[64], const byte message[32], byte r[N], byte fields[32]) {
    /* Pure SLH-DSA with empty context. The deterministic signing option uses PK.seed as opt_rand. */
    byte framed[34]={0}, pad[64], inner[32], digest[32], counter[4]={0};
    memcpy(framed+2,message,32);
    memset(pad,0x36,sizeof(pad));
    for (unsigned i=0; i<N; ++i) pad[i]^=sk[N+i];
    SHA256_CTX c;
    SHA256_Init(&c); SHA256_Update(&c,pad,64); SHA256_Update(&c,sk+2*N,N);
    SHA256_Update(&c,framed,sizeof(framed)); SHA256_Final(inner,&c);
    for (unsigned i=0; i<64; ++i) pad[i]^=0x36^0x5c;
    SHA256_Init(&c); SHA256_Update(&c,pad,64); SHA256_Update(&c,inner,32); finish16(&c,r);
    SHA256_Init(&c); SHA256_Update(&c,r,N); SHA256_Update(&c,sk+2*N,2*N);
    SHA256_Update(&c,framed,sizeof(framed)); SHA256_Final(digest,&c);
    SHA256_Init(&c); SHA256_Update(&c,r,N); SHA256_Update(&c,sk+2*N,N);
    SHA256_Update(&c,digest,32); SHA256_Update(&c,counter,4); SHA256_Final(fields,&c);
}
static int stream_sign(const byte sk[64], const byte message[32], Sink *sink) {
    byte block[64]={0}, fields[32], r[N], root[N];
    Hashes h;
    h.sk=sk;
    memcpy(block,sk+2*N,N);
    SHA256_Init(&h.prefix); SHA256_Update(&h.prefix,block,64);
    message_fields(sk,message,r,fields);
    emit(sink,r);
    uint64_t tree=0;
    for (unsigned i=21; i<28; ++i) tree=(tree<<8)|fields[i];
    tree &= (UINT64_C(1)<<54)-1;
    unsigned leaf=((unsigned)fields[28]<<8 | fields[29])&511;
    SHA256_CTX fors_pk=start_hash(&h,address(0,tree,FORS_ROOTS,leaf));
    for (unsigned t=0; t<FORS_TREES; ++t) {
        unsigned target=0;
        for (unsigned j=0; j<FORS_HEIGHT; ++j) {
            unsigned bit=t*FORS_HEIGHT+j;
            target=(target<<1)|((fields[bit/8]>>(7-bit%8))&1);
        }
        sign_tree(&h,0,tree,leaf,t<<FORS_HEIGHT,target,NULL,sink,root);
        SHA256_Update(&fors_pk,root,N);
    }
    finish16(&fors_pk,root);
    for (unsigned layer=0; layer<7; ++layer) {
        unsigned digits[CHAINS];
        wots_digits(root,digits);
        sign_tree(&h,layer,tree,0,0,leaf,digits,sink,root);
        leaf=(unsigned)(tree&511); tree >>= 9;
    }
    return !sink->failed && sink->used==SIG_BYTES && !memcmp(root,sk+3*N,N);
}

enum Mode { IDLE, TOUCH, STREAM, STOCK };
static const char *const names[]={"idle","touch","stream","stock"};
static enum Mode mode;
static OQS_SIG *alg;
static byte sk[64], pk[32], messages[2][32], receiver[SIG_BYTES];
static unsigned message_index;
static size_t produced;
static int operation_ok;
static uint64_t cpu_ns;
static byte *mapping, *stack_base;
static size_t page_size, stack_size;
static volatile byte touch_result;
static uint64_t thread_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)) _exit(72);
    return (uint64_t)t.tv_sec*1000000000u+(uint64_t)t.tv_nsec;
}
__attribute__((noinline)) static void touch_frame(void) {
    volatile byte pad[8192];
    for (size_t i=0; i<sizeof(pad); ++i) pad[i]=0;
    touch_result=pad[sizeof(pad)-1];
}
static void job(void) {
    volatile byte marker=0;
    uintptr_t here=(uintptr_t)&marker, low=(uintptr_t)stack_base;
    if (here<low || here>=low+stack_size) _exit(73);
    uint64_t start=thread_ns();
    operation_ok=1; produced=0;
    if (mode==TOUCH) touch_frame();
    if (mode==STREAM) {
        Sink sink={receiver,0,0};
        operation_ok=stream_sign(sk,messages[message_index],&sink);
        produced=sink.used;
    }
    if (mode==STOCK) operation_ok=OQS_SIG_sign(alg,receiver,&produced,messages[message_index],32,sk)==OQS_SUCCESS;
    cpu_ns=thread_ns()-start;
}
static void fault(int sig, siginfo_t *info, void *unused) {
    (void)unused;
    uintptr_t at=(uintptr_t)info->si_addr, lo=(uintptr_t)mapping, base=(uintptr_t)stack_base;
    if ((at>=lo && at<base) || (at>=base+stack_size && at<base+stack_size+page_size)) _exit(77);
    _exit(128+sig);
}
static byte paint(size_t offset) { return (byte)(1+offset%251); }
typedef struct { size_t touched; uint64_t ns; byte digest[32]; } Result;
/* The caller paints an inactive stack, switches into it, then reads it after return.
 * The first changed byte gives an observed lower bound on depth. An edge reading is valid data. */
static void child(Result *result) {
    mapping=mmap(NULL,stack_size+2*page_size,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if (mapping==MAP_FAILED) _exit(70);
    stack_base=mapping+page_size;
    if (mprotect(stack_base,stack_size,PROT_READ|PROT_WRITE)) _exit(70);
    stack_t emergency={0};
    emergency.ss_size=65536; emergency.ss_sp=malloc(emergency.ss_size);
    struct sigaction sa={0}; sa.sa_sigaction=fault; sa.sa_flags=SA_SIGINFO|SA_ONSTACK;
    sigemptyset(&sa.sa_mask);
    if (!emergency.ss_sp || sigaltstack(&emergency,NULL) || sigaction(SIGSEGV,&sa,NULL) || sigaction(SIGBUS,&sa,NULL)) _exit(70);
    for (size_t i=0; i<stack_size; ++i) stack_base[i]=paint(i);
    ucontext_t caller, worker;
    if (getcontext(&worker)) _exit(70);
    worker.uc_stack.ss_sp=stack_base; worker.uc_stack.ss_size=stack_size; worker.uc_stack.ss_flags=0;
    worker.uc_link=&caller;
    makecontext(&worker,job,0);
    if (swapcontext(&caller,&worker)) _exit(70);
    size_t intact=0;
    while (intact<stack_size && stack_base[intact]==paint(intact)) ++intact;
    result->touched=stack_size-intact; result->ns=cpu_ns;
    if (!operation_ok) _exit(74);
    if (mode==STREAM || mode==STOCK) {
        if (produced!=SIG_BYTES || OQS_SIG_verify(alg,messages[message_index],32,receiver,produced,pk)!=OQS_SUCCESS) _exit(75);
        if (OQS_SIG_verify(alg,messages[1-message_index],32,receiver,produced,pk)==OQS_SUCCESS) _exit(76);
        SHA256(receiver,produced,result->digest);
        receiver[N]^=1;
        if (OQS_SIG_verify(alg,messages[message_index],32,receiver,produced,pk)==OQS_SUCCESS) _exit(76);
    }
    _exit(0);
}
static int run(enum Mode m, size_t budget, unsigned msg, Result *shared, Result *out) {
    mode=m; stack_size=budget; message_index=msg;
    memset(shared,0,sizeof(*shared));
    pid_t pid=fork();
    if (pid==0) child(shared);
    int status;
    if (pid<0 || waitpid(pid,&status,0)!=pid) return -1;
    int rc=WIFEXITED(status) ? WEXITSTATUS(status) : 128+WTERMSIG(status);
    if (rc==0) {
        *out=*shared;
        printf("{\"mode\":\"%s\",\"stack_bytes\":%zu,\"message\":%u,\"observed_depth_bytes\":%zu,\"cpu_ns\":%" PRIu64 ",\"signature_bytes\":%d,\"stream_writes\":%d}\n",names[m],budget,msg,out->touched,out->ns,m>=STREAM ? SIG_BYTES : 0,m==STREAM ? SIG_BYTES/N : 0);
    } else {
        printf("{\"mode\":\"%s\",\"stack_bytes\":%zu,\"message\":%u,\"guard_fault\":%s,\"child_code\":%d}\n",names[m],budget,msg,rc==77 ? "true" : "false",rc);
    }
    return rc;
}
static OQS_SIG *select_algorithm(void) {
    const int count=OQS_SIG_alg_count();
    for (int i=0; i<count; ++i) {
        const char *name=OQS_SIG_alg_identifier((size_t)i);
        char normalized[96]; size_t used=0;
        if (!name || strlen(name)>=sizeof(normalized)) continue;
        for (const unsigned char *p=(const unsigned char *)name; *p; ++p)
            if (isalnum(*p)) normalized[used++]=(char)tolower(*p);
        normalized[used]=0;
        if ((!strcmp(normalized,"slhdsapuresha2128s") || !strcmp(normalized,"slhdsasha2128s") || !strcmp(normalized,"slhdsasha2128spure")) && OQS_SIG_alg_is_enabled(name)) return OQS_SIG_new(name);
    }
    return NULL;
}
int main(void) {
    setvbuf(stdout,NULL,_IONBF,0);
    long page=sysconf(_SC_PAGESIZE);
    if (page<=0 || 65536%(size_t)page) return 1;
    page_size=(size_t)page;
    cpu_set_t available, one;
    if (sched_getaffinity(0,sizeof(available),&available)) return 1;
    int cpu=0;
    while (cpu<CPU_SETSIZE && !CPU_ISSET(cpu,&available)) ++cpu;
    if (cpu==CPU_SETSIZE) return 1;
    CPU_ZERO(&one); CPU_SET(cpu,&one);
    if (sched_setaffinity(0,sizeof(one),&one)) return 1;
    OQS_init(); alg=select_algorithm();
    if (!alg) { fputs("Missing enabled pure SLH-DSA-SHA2-128s in liboqs\n",stderr); return 1; }
    if (alg->length_secret_key!=sizeof(sk) || alg->length_public_key!=sizeof(pk) || alg->length_signature!=SIG_BYTES) return 1;
    if (OQS_SIG_keypair(alg,pk,sk)!=OQS_SUCCESS || memcmp(sk+2*N,pk,sizeof(pk))) return 1;
    for (unsigned j=0; j<32; ++j) { messages[0][j]=(byte)j; messages[1][j]=(byte)(j^0xa5); }
    struct utsname host;
    if (uname(&host)) return 1;
    printf("{\"algorithm\":\"%s\",\"liboqs\":\"%s\",\"arch\":\"%s\",\"cpu\":%d,\"receiver_bytes_outside_stack\":%d}\n",alg->method_name,OQS_version(),host.machine,cpu,SIG_BYTES);
    Result *shared=mmap(NULL,sizeof(*shared),PROT_READ|PROT_WRITE,MAP_SHARED|MAP_ANONYMOUS,-1,0);
    if (shared==MAP_FAILED) return 1;
    Result reference[2]={{0}}, idle={0}, touch={0}, row={0};
    const size_t budgets[]={1048576,65536};
    int completed[2]={0,0};
    for (unsigned b=0; b<2; ++b) {
        size_t budget=budgets[b];
        if (run(IDLE,budget,0,shared,&idle) || run(TOUCH,budget,0,shared,&touch)) return 1;
        if (touch.touched<8192 || touch.touched<=idle.touched) { fputs("Stack-depth calibration failed\n",stderr); return 1; }
        for (unsigned msg=0; msg<2; ++msg) {
            for (enum Mode m=STREAM; m<=STOCK; ++m) {
                int rc=run(m,budget,msg,shared,&row);
                if (b==1 && rc==77) continue;
                if (rc) return 1;
                if (m==STREAM) {
                    if (b==0) reference[msg]=row;
                    else if (memcmp(reference[msg].digest,row.digest,32)) { fputs("Deterministic replay mismatch\n",stderr); return 1; }
                }
                if (b==1) ++completed[m-STREAM];
            }
        }
    }
    printf("{\"harness_status\":\"PASS\",\"stream_verified_on_64k\":%d,\"stock_verified_on_64k\":%d,\"messages_tested\":2,\"physical_wallet_measured\":false,\"heap_measured\":false,\"leakage_measured\":false}\n",completed[0],completed[1]);
    munmap(shared,sizeof(*shared)); OQS_MEM_cleanse(sk,sizeof(sk)); OQS_SIG_free(alg); OQS_destroy();
    return 0;
}
