/* FIPS 205 pure SHA2-128s, empty context, 32-byte payment digest.
 * One signature per input frame. Only the pipe test uses EOF as its frame end.
 * Linux stack residency includes pthread startup, TLS and callees. Pages are
 * observed on a live custom stack. Heap, input backing and I/O buffers are
 * outside that figure. The verification routines process public data only.
 */
#define _GNU_SOURCE
#define OPENSSL_SUPPRESS_DEPRECATED
#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <pthread.h>
#include <sched.h>
#include <semaphore.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

enum { N=16, SIG=7856, WORDS=491, PAYMENTS=16, REPEATS=4 };
typedef unsigned char Byte;
typedef struct { const Byte *data; size_t size, offset; int fd; unsigned words; } Reader;
typedef struct { OQS_SIG *alg; const Byte *pk, *msg; Reader input; } Job;
typedef struct { unsigned layer; uint64_t tree; unsigned type, key, height, index; } Address;

static void check(int ok, const char *where) {
    if (!ok) { fprintf(stderr, "failed: %s\n", where); exit(1); }
}
static Reader memory(const Byte *p, size_t n) {
    return (Reader){.data=p, .size=n, .fd=-1};
}
static ssize_t read_retry(int fd, Byte *p, size_t n) {
    ssize_t r;
    do { r=read(fd,p,n); } while (r<0 && errno==EINTR);
    return r;
}
static int word(Reader *r, Byte out[N]) {
    if (r->fd<0) {
        if (r->size-r->offset<N) return 0;
        memcpy(out,r->data+r->offset,N);
    } else {
        size_t got=0;
        while (got<N) {
            ssize_t n=read_retry(r->fd,out+got,N-got);
            if (n<=0) return 0;
            got+=(size_t)n;
        }
    }
    r->offset+=N;
    ++r->words;
    return 1;
}
static int end_frame(const Reader *r) {
    Byte extra;
    return r->fd<0 ? r->offset==r->size : read_retry(r->fd,&extra,1)==0;
}
static void be32(Byte *p, unsigned v) {
    for (int i=3;i>=0;--i) { p[i]=(Byte)v; v>>=8; }
}
static uint64_t big(const Byte *p, unsigned n) {
    uint64_t v=0;
    for (unsigned i=0;i<n;++i) v=(v<<8)|p[i];
    return v;
}
/* The SHA2 compressed address is 22 bytes. For WOTS_HASH, the final
 * two words hold the chain and step. TREE uses a zero key-pair field. */
static SHA256_CTX start_hash(const SHA256_CTX *seeded, Address a) {
    Byte addr[22];
    addr[0]=(Byte)a.layer;
    for (int i=8;i>=1;--i) { addr[i]=(Byte)a.tree; a.tree>>=8; }
    addr[9]=(Byte)a.type;
    be32(addr+10,a.key); be32(addr+14,a.height); be32(addr+18,a.index);
    SHA256_CTX h=*seeded;
    SHA256_Update(&h,addr,sizeof addr);
    return h;
}
static void finish(SHA256_CTX *h, Byte out[N]) {
    Byte digest[32];
    SHA256_Final(digest,h); memcpy(out,digest,N);
}
static void single(const SHA256_CTX *seeded, Address a, Byte x[N]) {
    SHA256_CTX h=start_hash(seeded,a);
    SHA256_Update(&h,x,N); finish(&h,x);
}
static int path(Reader *r, const SHA256_CTX *seeded, Address a,
                unsigned index, unsigned levels, Byte node[N]) {
    Byte sibling[N];
    for (unsigned level=1;level<=levels;++level) {
        if (!word(r,sibling)) return 0;
        a.height=level; a.index=index>>1;
        SHA256_CTX h=start_hash(seeded,a);
        SHA256_Update(&h,(index&1)?sibling:node,N);
        SHA256_Update(&h,(index&1)?node:sibling,N);
        finish(&h,node); index>>=1;
    }
    return 1;
}
static void message_hash(const Byte randomizer[N], const Byte *pk,
                         const Byte *msg, Byte out[32]) {
    const Byte domain[2]={0,0}, counter[4]={0};
    Byte inner[32]; SHA256_CTX h;
    SHA256_Init(&h); SHA256_Update(&h,randomizer,N);
    SHA256_Update(&h,pk,2*N); SHA256_Update(&h,domain,2);
    SHA256_Update(&h,msg,32); SHA256_Final(inner,&h);
    /* SHA2-128s consumes 30 bytes, all from MGF1 counter zero. */
    SHA256_Init(&h); SHA256_Update(&h,randomizer,N); SHA256_Update(&h,pk,N);
    SHA256_Update(&h,inner,32); SHA256_Update(&h,counter,4); SHA256_Final(out,&h);
}
static int fors(Reader *r, const SHA256_CTX *seeded, const Byte *md,
                uint64_t tree, unsigned leaf, Byte root[N]) {
    Address a={.tree=tree,.type=4,.key=leaf};
    SHA256_CTX roots=start_hash(seeded,a);
    a.type=3;
    for (unsigned i=0;i<14;++i) {
        unsigned index=0;
        for (unsigned j=0;j<12;++j) {
            unsigned bit=12*i+j;
            index=2*index+((md[bit/8]>>(7-bit%8))&1u);
        }
        index+=i<<12;
        if (!word(r,root)) return 0;
        a.height=0; a.index=index; single(seeded,a,root);
        if (!path(r,seeded,a,index,12,root)) return 0;
        SHA256_Update(&roots,root,N);
    }
    finish(&roots,root); return 1;
}
static int xmss(Reader *r, const SHA256_CTX *seeded, unsigned layer,
                uint64_t tree, unsigned leaf, Byte root[N]) {
    unsigned digits[35], checksum=0;
    for (unsigned i=0;i<32;++i) {
        digits[i]=(root[i/2]>>((i%2)?0:4))&15u;
        checksum+=15-digits[i];
    }
    digits[32]=checksum>>8; digits[33]=(checksum>>4)&15; digits[34]=checksum&15;
    Address a={.layer=layer,.tree=tree,.type=1,.key=leaf};
    SHA256_CTX ends=start_hash(seeded,a);
    a.type=0;
    for (unsigned i=0;i<35;++i) {
        Byte x[N];
        if (!word(r,x)) return 0;
        a.height=i;
        for (unsigned step=digits[i];step<15;++step) {
            a.index=step; single(seeded,a,x);
        }
        SHA256_Update(&ends,x,N);
    }
    finish(&ends,root);
    a.type=2; a.key=0;
    return path(r,seeded,a,leaf,9,root);
}
static __attribute__((noinline)) int forward(const Job *j, Reader *r) {
    Byte randomizer[N], md[32], root[N], prefix[64]={0}; SHA256_CTX seeded;
    if (!word(r,randomizer)) return 0;
    message_hash(randomizer,j->pk,j->msg,md);
    memcpy(prefix,j->pk,N); SHA256_Init(&seeded); SHA256_Update(&seeded,prefix,64);
    uint64_t tree=big(md+21,7)&((UINT64_C(1)<<54)-1);
    unsigned leaf=(unsigned)big(md+28,2)&511u;
    if (!fors(r,&seeded,md,tree,leaf,root)) return 0;
    for (unsigned layer=0;layer<7;++layer) {
        if (!xmss(r,&seeded,layer,tree,leaf,root)) return 0;
        leaf=(unsigned)(tree&511); tree>>=9;
    }
    return end_frame(r) && memcmp(root,j->pk+N,N)==0;
}
static __attribute__((noinline)) int buffered(const Job *j, Reader *r) {
    Byte sig[SIG];
    for (size_t i=0;i<SIG;i+=N) if (!word(r,sig+i)) return 0;
    return end_frame(r) && OQS_SIG_verify(j->alg,j->msg,32,sig,SIG,j->pk)==OQS_SUCCESS;
}
static int run(const Job *j, int stock, unsigned *words) {
    Reader r=j->input;
    int ok=stock?buffered(j,&r):forward(j,&r);
    if (words) *words=r.words;
    return ok;
}
static void both(const Job *j, int expect) {
    for (int stock=0;stock<=1;++stock) {
        unsigned words=0;
        check(run(j,stock,&words)==expect,"receiver decision");
        if (expect) check(words==WORDS,"valid frame read count");
    }
}
static void pipe_case(Job j, const Byte *data, size_t n, int expect) {
    int fds[2]; check(pipe(fds)==0,"pipe");
    pid_t child=fork(); check(child>=0,"fork");
    if (!child) {
        close(fds[0]);
        for (size_t off=0;off<n;) {
            size_t chunk=n-off<37?n-off:37;
            ssize_t k=write(fds[1],data+off,chunk);
            if (k<0 && errno==EINTR) continue;
            if (k<=0) _exit(2);
            off+=(size_t)k;
        }
        close(fds[1]); _exit(0);
    }
    close(fds[1]); j.input=(Reader){.fd=fds[0]};
    unsigned words=0; int result=run(&j,0,&words);
    close(fds[0]); int status=0;
    check(waitpid(child,&status,0)==child && WIFEXITED(status) && WEXITSTATUS(status)==0,"pipe writer");
    check(result==expect && (!expect || words==WORDS),"nonseekable receiver");
}
static uint64_t cpu_ns(void) {
    struct timespec ts; check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&ts)==0,"thread clock");
    return (uint64_t)ts.tv_sec*UINT64_C(1000000000)+(uint64_t)ts.tv_nsec;
}
static __attribute__((noinline)) unsigned stack_control(void) {
    volatile Byte pages[65536];
    for (size_t i=0;i<sizeof pages;i+=512) pages[i]=1;
    return pages[0];
}
enum Mode { IDLE, TOUCH, STREAM, STOCK };
typedef struct { const Job *job; enum Mode mode; sem_t ready; atomic_int release; int ok; } Worker;
static void *worker_main(void *arg) {
    Worker *w=arg;
    switch (w->mode) {
    case IDLE: w->ok=1; break;
    case TOUCH: w->ok=(int)stack_control(); break;
    default: w->ok=run(w->job,w->mode==STOCK,NULL); break;
    }
    check(sem_post(&w->ready)==0,"profile ready");
    while (!atomic_load_explicit(&w->release,memory_order_acquire)) sched_yield();
    return NULL;
}
static unsigned resident(Byte *base, size_t bytes, size_t page) {
    size_t count=bytes/page; Byte *vec=calloc(count,1); check(vec!=NULL,"mincore vector");
    check(mincore(base,bytes,vec)==0,"mincore");
    unsigned found=0;
    for (size_t i=0;i<count;++i) found+=vec[i]&1u;
    free(vec); return found;
}
static unsigned profile(const Job *job, enum Mode mode, size_t page) {
    const size_t size=1024*1024;
    check(size%page==0,"page geometry");
    Byte *map=mmap(NULL,size+2*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    check(map!=MAP_FAILED,"stack mmap"); Byte *base=map+page;
    check(mprotect(base,size,PROT_READ|PROT_WRITE)==0,"stack guards");
    check(madvise(base,size,MADV_NOHUGEPAGE)==0,"base-page stack");
    check(resident(base,size,page)==0,"fresh stack residency");
    pthread_attr_t attr; pthread_t thread;
    check(pthread_attr_init(&attr)==0 && pthread_attr_setguardsize(&attr,0)==0 &&
          pthread_attr_setstack(&attr,base,size)==0,"thread stack");
    Worker w={.job=job,.mode=mode}; atomic_init(&w.release,0);
    check(sem_init(&w.ready,0,0)==0,"profile semaphore");
    check(pthread_create(&thread,&attr,worker_main,&w)==0,"profile thread");
    int ret; do { ret=sem_wait(&w.ready); } while (ret!=0 && errno==EINTR);
    check(ret==0 && w.ok,"profile operation");
    unsigned pages=resident(base,size,page);
    atomic_store_explicit(&w.release,1,memory_order_release);
    check(pthread_join(thread,NULL)==0,"profile join");
    pthread_attr_destroy(&attr); sem_destroy(&w.ready); munmap(map,size+2*page);
    return pages;
}
static OQS_SIG *algorithm(void) {
    int count=OQS_SIG_alg_count();
    for (int i=0;i<count;++i) {
        const char *name=OQS_SIG_alg_identifier((size_t)i); char norm[128]; size_t n=0;
        if (!name || !OQS_SIG_alg_is_enabled(name)) continue;
        for (const unsigned char *p=(const unsigned char *)name;*p && n+1<sizeof norm;++p)
            if (isalnum(*p)) norm[n++]=(char)toupper(*p);
        norm[n]=0;
        if (!strcmp(norm,"SLHDSAPURESHA2128S") || !strcmp(norm,"SLHDSASHA2128S")) return OQS_SIG_new(name);
    }
    return NULL;
}
static int cmp64(const void *a,const void *b) {
    uint64_t x=*(const uint64_t *)a,y=*(const uint64_t *)b; return (x>y)-(x<y);
}
static void invalid_cases(Job j, const Byte *sig) {
    Byte edited[SIG+1], pk[32], msg[32];
    memcpy(edited,sig,SIG); edited[SIG]=0; j.input=memory(edited,SIG);
    const unsigned offsets[]={0,16,32,2928,3488,SIG-1};
    for (size_t i=0;i<sizeof offsets/sizeof offsets[0];++i) {
        edited[offsets[i]]^=1; both(&j,0); edited[offsets[i]]^=1;
    }
    j.input=memory(edited,SIG-1); both(&j,0); pipe_case(j,edited,SIG-1,0);
    j.input=memory(edited,SIG+1); both(&j,0); pipe_case(j,edited,SIG+1,0);
    j.input=memory(sig,SIG);
    memcpy(pk,j.pk,32); pk[0]^=1; const Byte *original=j.pk; j.pk=pk; both(&j,0);
    j.pk=original; memcpy(msg,j.msg,32); msg[31]^=1; j.msg=msg; both(&j,0);
}
int main(void) {
    cpu_set_t allowed,one; CPU_ZERO(&allowed); CPU_ZERO(&one);
    check(sched_getaffinity(0,sizeof allowed,&allowed)==0,"CPU mask");
    int cpu=0; while (cpu<CPU_SETSIZE && !CPU_ISSET(cpu,&allowed)) ++cpu;
    check(cpu<CPU_SETSIZE,"allowed CPU"); CPU_SET(cpu,&one);
    check(sched_setaffinity(0,sizeof one,&one)==0,"CPU pin");
    OQS_init(); OQS_SIG *alg=algorithm();
    check(alg && alg->length_public_key==32 && alg->length_signature==SIG,"enabled FIPS 205 pure SHA2-128s");
    Byte pk[32], sig[SIG], msg[32]; Byte *sk=malloc(alg->length_secret_key); check(sk!=NULL,"secret allocation");
    long page=sysconf(_SC_PAGESIZE); check(page>0,"page size");
    unsigned idle=profile(NULL,IDLE,(size_t)page), touched=profile(NULL,TOUCH,(size_t)page);
    check(touched>idle && (uint64_t)(touched-idle)*(size_t)page>=32768,"64 KiB stack calibration");
    uint64_t times[2][PAYMENTS]={{0}}; unsigned pages[2][2];
    for (int key=0;key<2;++key) {
        check(OQS_SIG_keypair(alg,pk,sk)==OQS_SUCCESS,"key generation");
        for (int payment=0;payment<8;++payment) {
            Byte input[34]; memcpy(input,pk,32); input[32]=(Byte)key; input[33]=(Byte)payment;
            SHA256(input,sizeof input,msg); size_t n=0;
            check(OQS_SIG_sign(alg,sig,&n,msg,32,sk)==OQS_SUCCESS && n==SIG,"stock signing");
            Job j={alg,pk,msg,memory(sig,n)}; both(&j,1); pipe_case(j,sig,n,1);
            int row=8*key+payment;
            for (int repeat=0;repeat<REPEATS;++repeat) for (int order=0;order<2;++order) {
                int stock=(row+repeat+order)&1; uint64_t begin=cpu_ns();
                int verified=run(&j,stock,NULL); uint64_t elapsed=cpu_ns()-begin;
                check(verified && elapsed>0,"timed verification"); times[stock][row]+=elapsed;
            }
            if (!payment) {
                pages[key][0]=profile(&j,STREAM,(size_t)page); pages[key][1]=profile(&j,STOCK,(size_t)page);
                invalid_cases(j,sig);
            }
        }
    }
    double median[2];
    for (int i=0;i<2;++i) {
        qsort(times[i],PAYMENTS,sizeof(uint64_t),cmp64);
        median[i]=(times[i][7]+times[i][8])/(2.0*REPEATS*1000000.0);
    }
    printf("{\"status\":\"passed\",\"algorithm\":\"%s\",\"liboqs\":\"%s\",\"cpu\":%d,\"page_B\":%ld,",alg->method_name,OQS_version(),cpu,page);
    printf("\"keys\":2,\"stock_payments\":16,\"valid_pipe_frames\":16,\"negative_cases_per_key_both_receivers\":10,\"word_B\":16,\"words\":491,\"timed_repeats_per_payment\":4,");
    printf("\"idle_pages\":%u,\"touched_64KiB_pages\":%u,\"stream_pages_by_key\":[%u,%u],\"buffered_pages_by_key\":[%u,%u],",idle,touched,pages[0][0],pages[1][0],pages[0][1],pages[1][1]);
    printf("\"stream_median_payment_cpu_ms\":%.6f,\"buffered_median_payment_cpu_ms\":%.6f,\"scope\":\"Warm memory input for timing. Resident custom-stack pages include pthread overhead. Synthetic payment digests.\"}\n",median[0],median[1]);
    OQS_MEM_secure_free(sk,alg->length_secret_key); OQS_SIG_free(alg); OQS_destroy(); return 0;
}
