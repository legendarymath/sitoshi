/* Research implementation for a 32-byte payment digest, pure ML-DSA-44,
 * empty context. Compare memory and latency on a host. No leakage claim.
 * The signing routine uses caller-owned storage and no allocator. */
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#define Q 8380417
#define G1 131072
#define G2 ((Q-1)/88)
#define BETA 78
#define N 256
#define ROWS 4
#define SK 2560
#define PK 1312
#define SIG 2420
#define CAP 32768
#define SAMPLES 16
#define HINT_OFFSET (32+ROWS*576)
typedef int32_t Poly[N];

static void require(int condition, const char *reason) {
    if (!condition) { fprintf(stderr, "FAIL %s\n", reason); exit(1); }
}

/* SHAKE with incremental absorption and squeezing, little-endian lanes. */
typedef struct { uint64_t a[25]; unsigned pos, rate; } Shake;
static uint64_t rol(uint64_t x, unsigned r) {
    return (x << r) | (x >> ((64-r)&63));
}
static void permute(uint64_t a[25]) {
    static const unsigned rotation[25] = {
        0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
    static const uint64_t rc[24] = {
        0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,
        0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
        0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,0x8000808bULL,
        0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
        0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,
        0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL};
    for (unsigned r=0; r<24; ++r) {
        uint64_t parity[5], b[25];
        for (unsigned x=0; x<5; ++x)
            parity[x]=a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
        for (unsigned x=0; x<5; ++x) {
            uint64_t d=parity[(x+4)%5]^rol(parity[(x+1)%5],1);
            for (unsigned y=0; y<5; ++y)
                b[y+5*((2*x+3*y)%5)]=rol(a[x+5*y]^d,rotation[x+5*y]);
        }
        for (unsigned y=0; y<5; ++y)
            for (unsigned x=0; x<5; ++x)
                a[x+5*y]=b[x+5*y]^((~b[(x+1)%5+5*y])&b[(x+2)%5+5*y]);
        a[0]^=rc[r];
    }
}
static void shake_init(Shake *s, unsigned rate) {
    memset(s,0,sizeof(*s)); s->rate=rate;
}
static void xor_byte(Shake *s, unsigned i, uint8_t b) {
    s->a[i/8]^=(uint64_t)b<<(8*(i%8));
}
static void absorb(Shake *s, const uint8_t *data, size_t n) {
    for (size_t i=0; i<n; ++i) {
        xor_byte(s,s->pos++,data[i]);
        if (s->pos==s->rate) { permute(s->a); s->pos=0; }
    }
}
static void finish(Shake *s) {
    xor_byte(s,s->pos,0x1f); xor_byte(s,s->rate-1,0x80);
    permute(s->a); s->pos=0;
}
static uint8_t take(Shake *s) {
    if (s->pos==s->rate) { permute(s->a); s->pos=0; }
    unsigned i=s->pos++;
    return (uint8_t)(s->a[i/8]>>(8*(i%8)));
}
static void squeeze(Shake *s, uint8_t *out, size_t n) {
    for (size_t i=0; i<n; ++i) out[i]=take(s);
}
static void seeded_stream(Shake *s, unsigned rate, const uint8_t *seed,
                          size_t len, unsigned nonce) {
    uint8_t le[2]={(uint8_t)nonce,(uint8_t)(nonce>>8)};
    shake_init(s,rate); absorb(s,seed,len); absorb(s,le,2); finish(s);
}

/* Ordinary residues in Z_q, including the pointwise NTT product. */
static int32_t addq(int32_t a, int32_t b) {
    int32_t v=a+b; return v>=Q ? v-Q : v;
}
static int32_t subq(int32_t a, int32_t b) {
    int32_t v=a-b; return v<0 ? v+Q : v;
}
static int32_t mulq(int32_t a, int32_t b) { return (int64_t)a*b%Q; }
static int32_t center(int32_t x) { return x>Q/2 ? x-Q : x; }
static unsigned reverse8(unsigned x) {
    unsigned y=0;
    for (unsigned i=0; i<8; ++i) { y=2*y+(x&1); x>>=1; }
    return y;
}
typedef struct { Poly fwd, inv; } Roots;
static void roots_init(Roots *t) {
    int32_t z=1;
    for (unsigned i=0; i<256; ++i) {
        t->fwd[reverse8(i)]=z;
        if (i) t->inv[reverse8(256-i)]=Q-z;
        z=mulq(z,1753);
    }
    t->inv[0]=1;
}
static void forward(Poly a, const Roots *t) {
    for (unsigned len=128; len; len/=2) {
        unsigned k=128/len;
        for (unsigned base=0; base<N; base+=2*len) {
            int32_t root=t->fwd[k++];
            for (unsigned j=base; j<base+len; ++j) {
                int32_t u=a[j], v=mulq(root,a[j+len]);
                a[j]=addq(u,v); a[j+len]=subq(u,v);
            }
        }
    }
}
static void inverse(Poly a, const Roots *t) {
    for (unsigned len=1; len<=128; len*=2) {
        unsigned k=128/len;
        for (unsigned base=0; base<N; base+=2*len) {
            int32_t root=t->inv[k++];
            for (unsigned j=base; j<base+len; ++j) {
                int32_t u=a[j], v=a[j+len];
                a[j]=addq(u,v); a[j+len]=mulq(root,subq(u,v));
            }
        }
    }
    for (unsigned j=0; j<N; ++j) a[j]=mulq(a[j],Q-(Q-1)/256);
}

static unsigned unpack(const uint8_t *buf, unsigned i, unsigned width) {
    unsigned bit=i*width, shift=bit%8, value=0;
    for (unsigned j=0; j<(shift+width+7)/8; ++j)
        value|=(unsigned)buf[bit/8+j]<<(8*j);
    return (value>>shift)&((1u<<width)-1);
}
static void pack(uint8_t *buf, unsigned i, unsigned width, unsigned value) {
    unsigned bit=i*width;
    while (width) {
        unsigned shift=bit%8, n=8-shift;
        if (n>width) n=width;
        unsigned mask=((1u<<n)-1)<<shift;
        buf[bit/8]=(uint8_t)((buf[bit/8]&~mask)|((value<<shift)&mask));
        value>>=n; width-=n; bit+=n;
    }
}
static unsigned high_part(int32_t a) {
    unsigned h=(unsigned)(a+G2-1)/(2*G2);
    return h==44 ? 0 : h;
}
static int32_t sample_matrix(Shake *s) {
    for (;;) {
        unsigned a=take(s);
        a|=(unsigned)take(s)<<8;
        a|=(unsigned)(take(s)&127)<<16;
        if (a<Q) return (int32_t)a;
    }
}
static void challenge(Poly c, const uint8_t seed[32], const Roots *t) {
    Shake s; shake_init(&s,136); absorb(&s,seed,32); finish(&s);
    uint64_t signs=0;
    for (unsigned i=0; i<8; ++i) signs|=(uint64_t)take(&s)<<(8*i);
    memset(c,0,sizeof(Poly));
    for (unsigned i=N-39; i<N; ++i) {
        unsigned b;
        do { b=take(&s); } while (b>i);
        c[i]=c[b]; c[b]=(signs&1) ? Q-1 : 1; signs>>=1;
    }
    forward(c,t);
}
static void secret_product(Poly out, const uint8_t *packed, unsigned width,
                           int32_t offset, const Poly c, const Roots *t) {
    for (unsigned j=0; j<N; ++j) {
        int32_t v=offset-(int32_t)unpack(packed,j,width);
        out[j]=v<0 ? v+Q : v;
    }
    forward(out,t);
    for (unsigned j=0; j<N; ++j) out[j]=mulq(out[j],c[j]);
    inverse(out,t);
}

typedef struct {
    Roots root;
    Poly yhat[ROWS], w[ROWS], tmp, c;
    uint8_t sk[SK], sig[SIG], msg[32], rnd[32];
} Frame;
_Static_assert(sizeof(Frame)<CAP,"signing frame exceeds stack budget");

static void make_commitment(Frame *f, const uint8_t mask_seed[64],
                            unsigned attempt, const uint8_t mu[64]) {
    Shake stream, transcript;
    for (unsigned col=0; col<ROWS; ++col) {
        uint8_t *mask=f->sig+32+576*col;
        seeded_stream(&stream,136,mask_seed,64,ROWS*attempt+col);
        squeeze(&stream,mask,576);
        for (unsigned j=0; j<N; ++j) {
            int32_t v=G1-(int32_t)unpack(mask,j,18);
            f->yhat[col][j]=v<0 ? v+Q : v;
        }
        forward(f->yhat[col],&f->root);
    }
    shake_init(&transcript,136); absorb(&transcript,mu,64);
    for (unsigned row=0; row<ROWS; ++row) {
        uint8_t high[N*6/8]={0};
        memset(f->w[row],0,sizeof(Poly));
        for (unsigned col=0; col<ROWS; ++col) {
            seeded_stream(&stream,168,f->sk,32,256*row+col);
            for (unsigned j=0; j<N; ++j) {
                int32_t a=sample_matrix(&stream);
                f->w[row][j]=addq(f->w[row][j],mulq(a,f->yhat[col][j]));
            }
        }
        inverse(f->w[row],&f->root);
        for (unsigned j=0; j<N; ++j) pack(high,j,6,high_part(f->w[row][j]));
        absorb(&transcript,high,sizeof(high));
    }
    finish(&transcript); squeeze(&transcript,f->sig,32);
    challenge(f->c,f->sig,&f->root);
}
static int finish_response(Frame *f) {
    for (unsigned col=0; col<ROWS; ++col) {
        uint8_t *z=f->sig+32+576*col;
        secret_product(f->tmp,f->sk+128+96*col,3,2,f->c,&f->root);
        for (unsigned j=0; j<N; ++j) {
            int32_t v=G1-(int32_t)unpack(z,j,18)+center(f->tmp[j]);
            if (abs(v)>=G1-BETA) return 0;
            pack(z,j,18,(unsigned)(G1-v));
        }
    }
    uint8_t *h=f->sig+HINT_OFFSET;
    unsigned count=0;
    memset(h,0,80+ROWS);
    for (unsigned row=0; row<ROWS; ++row) {
        /* yhat is dead after commitment generation. Store r0 in one row. */
        int32_t *r0=f->yhat[0];
        secret_product(f->tmp,f->sk+128+96*(ROWS+row),3,2,f->c,&f->root);
        for (unsigned j=0; j<N; ++j) {
            int32_t w=f->w[row][j];
            int32_t low=center(subq(w,(int32_t)high_part(w)*(2*G2)));
            r0[j]=low-center(f->tmp[j]);
            if (abs(r0[j])>=G2-BETA) return 0;
        }
        secret_product(f->tmp,f->sk+128+96*(2*ROWS)+416*row,13,4096,f->c,&f->root);
        for (unsigned j=0; j<N; ++j) {
            int32_t ct0=center(f->tmp[j]);
            if (abs(ct0)>=G2) return 0;
            int32_t low=r0[j]+ct0;
            if (low>G2 || low < -G2 || (low == -G2 && high_part(f->w[row][j]))) {
                if (count==80) return 0;
                h[count++]=(uint8_t)j;
            }
        }
        h[80+row]=(uint8_t)count;
    }
    return 1;
}
static unsigned sign_payment(Frame *f) {
    static const uint8_t domain[2]={0,0};
    uint8_t mu[64], mask_seed[64];
    Shake s;
    roots_init(&f->root);
    shake_init(&s,136); absorb(&s,f->sk+64,64); absorb(&s,domain,2);
    absorb(&s,f->msg,32); finish(&s); squeeze(&s,mu,64);
    shake_init(&s,136); absorb(&s,f->sk+32,32); absorb(&s,f->rnd,32);
    absorb(&s,mu,64); finish(&s); squeeze(&s,mask_seed,64);
    for (unsigned attempt=0; attempt<=65535/ROWS; ++attempt) {
        make_commitment(f,mask_seed,attempt,mu);
        if (finish_response(f)) return attempt+1;
    }
    return 0;
}

/* Only the harness owns an extra copy of inputs and takes the result off
 * the bounded stack. Key generation and verification run on the main stack. */
typedef struct {
    uint8_t sk[SK], msg[32], rnd[32], sig[SIG];
    unsigned attempts;
    uint64_t ns;
} Job;
static uint64_t cpu_ns(void) {
    struct timespec ts;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&ts)==0,"thread clock");
    return (uint64_t)ts.tv_sec*1000000000ULL+(uint64_t)ts.tv_nsec;
}
static void *worker(void *arg) {
    Job *job=arg;
    Frame frame;
    memcpy(frame.sk,job->sk,SK); memcpy(frame.msg,job->msg,32);
    memcpy(frame.rnd,job->rnd,32);
    uint64_t start=cpu_ns();
    job->attempts=sign_payment(&frame);
    job->ns=cpu_ns()-start;
    if (job->attempts) memcpy(job->sig,frame.sig,SIG);
    return NULL;
}
static size_t guarded_run(Job *job) {
    long page=sysconf(_SC_PAGESIZE);
    require(page>0 && CAP%(size_t)page==0,"guard page alignment");
    size_t total=CAP+2*(size_t)page;
    uint8_t *mapping=mmap(NULL,total,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    require(mapping!=MAP_FAILED,"guard mapping");
    uint8_t *stack=mapping+page;
    require(mprotect(stack,CAP,PROT_READ|PROT_WRITE)==0,"stack protection");
    memset(stack,0xa5,CAP);
    pthread_attr_t attr; pthread_t thread;
    require(!pthread_attr_init(&attr),"pthread attributes");
    require(!pthread_attr_setstack(&attr,stack,CAP),"explicit stack");
    require(!pthread_create(&thread,&attr,worker,job),"start guarded signer");
    require(!pthread_join(thread,NULL),"join signer");
    require(!pthread_attr_destroy(&attr),"destroy attributes");
    size_t first=0;
    while (first<CAP && stack[first]==0xa5) ++first;
    require(!munmap(mapping,total),"unmap stack");
    require(job->attempts!=0,"mask nonce exhausted");
    return CAP-first;
}
static int pin_cpu(void) {
    cpu_set_t mask;
    require(!sched_getaffinity(0,sizeof(mask),&mask),"read affinity");
    for (int i=0; i<CPU_SETSIZE; ++i) if (CPU_ISSET(i,&mask)) {
        CPU_ZERO(&mask); CPU_SET(i,&mask);
        require(!sched_setaffinity(0,sizeof(mask),&mask),"pin benchmark");
        return i;
    }
    require(0,"empty affinity"); return -1;
}
static void self_test(void) {
    const uint8_t known[2][8]={{0x7f,0x9c,0x2b,0xa4,0xe8,0x8f,0x82,0x7d},
                               {0x46,0xb9,0xdd,0x2b,0x0b,0xa8,0x8d,0x13}};
    for (unsigned i=0; i<2; ++i) {
        Shake s; uint8_t out[8]; shake_init(&s,i?136:168); finish(&s); squeeze(&s,out,8);
        require(!memcmp(out,known[i],8),"empty SHAKE vector");
    }
    Roots root; Poly x={0}, top={0};
    roots_init(&root); x[1]=1; top[255]=1;
    forward(x,&root); forward(top,&root);
    for (unsigned j=0; j<N; ++j) x[j]=mulq(x[j],top[j]);
    inverse(x,&root);
    require(x[0]==Q-1,"negacyclic product constant");
    for (unsigned j=1; j<N; ++j) require(!x[j],"negacyclic product tail");
}
static uint64_t native_run(OQS_SIG *alg, const Job *job, const uint8_t *pk) {
    uint8_t sig[SIG]; size_t len=0;
    uint64_t start=cpu_ns();
    OQS_STATUS result=OQS_SIG_sign(alg,sig,&len,job->msg,32,job->sk);
    uint64_t elapsed=cpu_ns()-start;
    require(result==OQS_SUCCESS && len==SIG,"native signing");
    require(OQS_SIG_verify(alg,job->msg,32,sig,len,pk)==OQS_SUCCESS,"native control");
    return elapsed;
}
int main(void) {
    int cpu=pin_cpu(); self_test();
    OQS_init();
    OQS_SIG *alg=OQS_SIG_new("ML-DSA-44");
    require(alg && alg->length_secret_key==SK && alg->length_public_key==PK &&
            alg->length_signature==SIG,"liboqs ML-DSA-44 profile");
    size_t largest=0;
    uint64_t stream_total=0, native_total=0;
    for (unsigned i=0; i<SAMPLES; ++i) {
        Job job; uint8_t pk[PK];
        require(OQS_SIG_keypair(alg,pk,job.sk)==OQS_SUCCESS,"key generation");
        OQS_randombytes(job.msg,32); OQS_randombytes(job.rnd,32);
        uint64_t native_ns=0;
        if (!(i&1)) native_ns=native_run(alg,&job,pk);
        size_t span=guarded_run(&job);
        if (i&1) native_ns=native_run(alg,&job,pk);
        require(OQS_SIG_verify(alg,job.msg,32,job.sig,SIG,pk)==OQS_SUCCESS,"independent payment verification");
        job.msg[0]^=1;
        require(OQS_SIG_verify(alg,job.msg,32,job.sig,SIG,pk)!=OQS_SUCCESS,"payment binding");
        job.msg[0]^=1;
        if (span>largest) largest=span;
        stream_total+=job.ns; native_total+=native_ns;
        printf("{\"sample\":%u,\"attempts\":%u,\"written_span_B\":%zu,\"row_sign_thread_ns\":%llu,\"native_sign_thread_ns\":%llu}\n",
               i,job.attempts,span,(unsigned long long)job.ns,(unsigned long long)native_ns);
        if (i==0) {
            uint8_t first[SIG]; memcpy(first,job.sig,SIG);
            guarded_run(&job);
            require(!memcmp(first,job.sig,SIG),"replay with identical signing randomness");
            job.rnd[0]^=1; guarded_run(&job);
            require(memcmp(first,job.sig,SIG)!=0 && OQS_SIG_verify(alg,job.msg,32,job.sig,SIG,pk)==OQS_SUCCESS,"fresh signing randomness");
        }
    }
    printf("{\"status\":\"PASS\",\"suite\":\"ML-DSA-44\",\"liboqs\":\"%s\",\"cpu\":%d,\"independent_keys\":%d,\"guarded_stack_B\":%d,\"frame_B\":%zu,\"max_sampled_written_span_B\":%zu,\"signature_B\":%d,\"ratio_of_total_sign_thread_time\":%.6f}\n",
           OQS_version(),cpu,SAMPLES,CAP,sizeof(Frame),largest,SIG,(double)stream_total/native_total);
    OQS_SIG_free(alg); OQS_destroy(); return 0;
}
