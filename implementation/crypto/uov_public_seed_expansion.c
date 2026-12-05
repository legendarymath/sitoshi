#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <wmmintrin.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Receiver-side experiment for the two named liboqs formats on x86 AES-NI.
 * The stock expanded key is an oracle used only to check reconstruction.
 * The converter accepts just a compact public key and a fixed format rule. */
enum { OWNERS=256, ROUNDS=9, V=96, O=64, COEFF=32, SEED=16,
       P1=V*(V+1)/2*COEFF, P2=V*O*COEFF, P3=O*(O+1)/2*COEFF,
       STREAM=P1+P2, COMPACT=SEED+P3, EXPANDED=STREAM+P3 };
typedef struct {
    int cipher, counter, first, seed_last, p3_first, interleave;
} Format;
typedef struct {
    uint8_t compact[COMPACT], stock[EXPANDED], rebuilt[EXPANDED];
    uint8_t msg[32], sig[96];
} Fixture;
static OQS_SIG *compact_alg, *stock_alg;
static uint8_t *stream, *scratch;
static uint8_t replay_seed[32];
static size_t replay_offset;

static void require(int ok, const char *reason) {
    if (!ok) { fprintf(stderr, "FAIL: %s\n", reason); exit(1); }
}
static uint64_t cpu_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock");
    return (uint64_t)t.tv_sec*1000000000ULL+(uint64_t)t.tv_nsec;
}
static int pin(void) {
    cpu_set_t permitted, one;
    require(sched_getaffinity(0,sizeof permitted,&permitted)==0,"affinity read");
    for (int i=0;i<CPU_SETSIZE;i++) if (CPU_ISSET(i,&permitted)) {
        CPU_ZERO(&one); CPU_SET(i,&one);
        require(sched_setaffinity(0,sizeof one,&one)==0,"affinity write"); return i;
    }
    require(0,"empty affinity"); return -1;
}
static void replay(uint8_t *out,size_t n) {
    require(n<=sizeof replay_seed-replay_offset,"unexpected liboqs keygen entropy contract");
    memcpy(out,replay_seed+replay_offset,n); replay_offset+=n;
}
static void oracle_keygen(OQS_SIG *alg,uint8_t *pk,uint8_t *sk) {
    replay_offset=0; OQS_randombytes_custom_algorithm(replay);
    OQS_STATUS result=OQS_SIG_keypair(alg,pk,sk);
    require(OQS_randombytes_switch_algorithm("system")==OQS_SUCCESS,"restore system RNG");
    require(result==OQS_SUCCESS && replay_offset==sizeof replay_seed,"matched oracle keygen");
}
static void fixture(Fixture *f) {
    uint8_t *sk=malloc(compact_alg->length_secret_key), *other=malloc(stock_alg->length_secret_key);
    require(sk && other,"secret allocation"); OQS_randombytes(replay_seed,sizeof replay_seed);
    oracle_keygen(compact_alg,f->compact,sk); oracle_keygen(stock_alg,f->stock,other);
    OQS_MEM_cleanse(replay_seed,sizeof replay_seed); OQS_randombytes(f->msg,sizeof f->msg);
    size_t n=0;
    require(OQS_SIG_sign(compact_alg,f->sig,&n,f->msg,sizeof f->msg,sk)==OQS_SUCCESS && n==sizeof f->sig,"compact sign");
    OQS_MEM_secure_free(sk,compact_alg->length_secret_key); OQS_MEM_secure_free(other,stock_alg->length_secret_key);
    require(OQS_SIG_verify(stock_alg,f->msg,sizeof f->msg,f->sig,n,f->stock)==OQS_SUCCESS,"matched native public keys");
}

/* Explicit AES candidates keep discovery independent of private liboqs symbols.
 * mode 0 = standard AES-128. Modes 1/2 test four rounds, with/without
 * MixColumns in the final round. Counter layout is tested independently. */
static __m128i next_key(__m128i key,__m128i assist) {
    assist=_mm_shuffle_epi32(assist,0xff);
    __m128i t=_mm_slli_si128(key,4); key=_mm_xor_si128(key,t);
    t=_mm_slli_si128(t,4); key=_mm_xor_si128(key,t);
    t=_mm_slli_si128(t,4); return _mm_xor_si128(_mm_xor_si128(key,t),assist);
}
#define STEP(i,rc) keys[i]=next_key(keys[(i)-1],_mm_aeskeygenassist_si128(keys[(i)-1],rc))
static void schedule(const uint8_t *seed,__m128i keys[11]) {
    keys[0]=_mm_loadu_si128((const __m128i *)seed);
    STEP(1,1); STEP(2,2); STEP(3,4); STEP(4,8); STEP(5,16);
    STEP(6,32); STEP(7,64); STEP(8,128); STEP(9,27); STEP(10,54);
}
#undef STEP
static __m128i encrypt(__m128i x,const __m128i keys[11],int mode) {
    int rounds=mode==0 ? 10 : 4; x=_mm_xor_si128(x,keys[0]);
    for (int i=1;i<rounds;i++) x=_mm_aesenc_si128(x,keys[i]);
    return mode==2 ? _mm_aesenc_si128(x,keys[rounds]) : _mm_aesenclast_si128(x,keys[rounds]);
}
static void aes_kat(void) {
    const uint8_t expected[16]={0x69,0xc4,0xe0,0xd8,0x6a,0x7b,0x04,0x30,0xd8,0xcd,0xb7,0x80,0x70,0xb4,0xc5,0x5a};
    uint8_t key[16],plain[16],got[16]; __m128i keys[11];
    for (int i=0;i<16;i++) { key[i]=(uint8_t)i; plain[i]=(uint8_t)(17*i); }
    schedule(key,keys); _mm_storeu_si128((__m128i *)got,encrypt(_mm_loadu_si128((const __m128i *)plain),keys,0));
    require(memcmp(got,expected,16)==0,"AES-128 known answer");
}
static void expand_public(const uint8_t *compact,Format f,uint8_t *out,uint8_t *work) {
    const uint8_t *seed=f.seed_last ? compact+P3 : compact;
    const uint8_t *p3=f.seed_last ? compact : compact+SEED;
    uint8_t *generated=f.p3_first ? out+P3 : out;
    uint8_t *dest=f.interleave ? work : generated;
    __m128i keys[11]; schedule(seed,keys);
    for (uint32_t block=0;block<STREAM/16;block++) {
        uint32_t word=block+(uint32_t)f.first;
        if (f.counter&1) word=__builtin_bswap32(word);
        __m128i counter=_mm_cvtsi32_si128((int)word);
        if (f.counter&2) counter=_mm_slli_si128(counter,12);
        _mm_storeu_si128((__m128i *)(dest+16*block),encrypt(counter,keys,f.cipher));
    }
    if (f.interleave) {
        const uint8_t *p1=work,*p2=work+P1;
        for (int row=0;row<V;row++) {
            size_t len=(size_t)(V-row)*COEFF;
            memcpy(generated,p1,len); generated+=len; p1+=len;
            memcpy(generated,p2,O*COEFF); generated+=O*COEFF; p2+=O*COEFF;
        }
    }
    memcpy(f.p3_first ? out : out+STREAM,p3,P3);
}
static Format calibrate(const Fixture *cal) {
    Format found={0}; int matches=0, tested=0;
    for (int c=0;c<3;c++) for (int k=0;k<4;k++) for (int initial=0;initial<2;initial++)
    for (int s=0;s<2;s++) for (int p=0;p<2;p++) for (int order=0;order<2;order++) {
        Format f={c,k,initial,s,p,order}; ++tested;
        expand_public(cal->compact,f,scratch,stream);
        if (!memcmp(scratch,cal->stock,EXPANDED)) { found=f; ++matches; }
    }
    if (matches!=1) {
        printf("{\"status\":\"UNRESOLVED_FORMAT\",\"candidate_layouts\":%d,\"exact_matches\":%d,\"held_out_tested\":0}\n",tested,matches);
        require(0,"the tested public transforms did not identify a unique stock layout");
    }
    return found;
}
static void check_owner(Fixture *f,Format fmt) {
    expand_public(f->compact,fmt,f->rebuilt,stream);
    require(memcmp(f->rebuilt,f->stock,EXPANDED)==0,"held-out expansion differs from stock");
    require(OQS_SIG_verify(stock_alg,f->msg,32,f->sig,96,f->rebuilt)==OQS_SUCCESS,"reconstructed key verification");
    f->msg[0]^=1;
    require(OQS_SIG_verify(stock_alg,f->msg,32,f->sig,96,f->rebuilt)!=OQS_SUCCESS,"changed message accepted");
    f->msg[0]^=1;
    size_t positions[2]={fmt.seed_last ? P3 : 0,fmt.seed_last ? 0 : SEED};
    for (int j=0;j<2;j++) {
        f->compact[positions[j]]^=1; expand_public(f->compact,fmt,scratch,stream); f->compact[positions[j]]^=1;
        require(memcmp(f->stock,scratch,EXPANDED)!=0,"public mutation left reconstructed bytes unchanged");
    }
}
enum { DIRECT, CACHED, FIRST_USE, BUILD, METHODS };
static uint64_t batch(Fixture *owners,Format fmt,int method) {
    uint64_t start=cpu_ns();
    for (int i=0;i<OWNERS;i++) {
        Fixture *f=&owners[i]; OQS_SIG *alg=stock_alg; const uint8_t *pk=f->rebuilt;
        if (method==BUILD) { expand_public(f->compact,fmt,f->rebuilt,stream); continue; }
        if (method==DIRECT) { alg=compact_alg; pk=f->compact; }
        if (method==FIRST_USE) { expand_public(f->compact,fmt,scratch,stream); pk=scratch; }
        require(OQS_SIG_verify(alg,f->msg,32,f->sig,96,pk)==OQS_SUCCESS,"timed verification");
    }
    return cpu_ns()-start;
}
static int compare_u64(const void *a,const void *b) {
    uint64_t x=*(const uint64_t *)a,y=*(const uint64_t *)b; return (x>y)-(x<y);
}
int main(void) {
    require(__builtin_cpu_supports("aes"),"x86 AES-NI required for this implementation");
    int core=pin(); aes_kat(); OQS_init(); compact_alg=OQS_SIG_new("OV-Is-pkc"); stock_alg=OQS_SIG_new("OV-Is");
    require(compact_alg && stock_alg,"named suites unavailable");
    require(compact_alg->length_public_key==COMPACT && stock_alg->length_public_key==EXPANDED && compact_alg->length_signature==96 && stock_alg->length_signature==96,"unexpected suite dimensions");
    stream=malloc(STREAM); scratch=malloc(EXPANDED); Fixture *cal=calloc(1,sizeof *cal), *owners=calloc(OWNERS,sizeof *owners);
    require(stream && scratch && cal && owners,"fixture allocation"); fixture(cal); Format fmt=calibrate(cal); free(cal);
    for (int i=0;i<OWNERS;i++) { fixture(&owners[i]); check_owner(&owners[i],fmt); }
    for (int i=0;i<OWNERS;i++) {
        Fixture *f=&owners[i]; const uint8_t *wrong=owners[(i+1)%OWNERS].rebuilt;
        require(OQS_SIG_verify(stock_alg,f->msg,32,f->sig,96,wrong)!=OQS_SUCCESS,"wrong owner accepted");
    }
    uint64_t samples[METHODS][ROUNDS], med[METHODS];
    for (int m=0;m<METHODS;m++) (void)batch(owners,fmt,m);
    for (int r=0;r<ROUNDS;r++) for (int j=0;j<METHODS;j++) {
        int m=(r+j)%METHODS; samples[m][r]=batch(owners,fmt,m);
    }
    for (int i=0;i<OWNERS;i++) require(memcmp(owners[i].rebuilt,owners[i].stock,EXPANDED)==0,"timed build mismatch");
    const char *names[METHODS]={"stock_compact","cached_rebuilt","expand_and_verify_once","build_reusable_cache"};
    printf("{\"status\":\"PASS\",\"liboqs\":\"%s\",\"core\":%d,\"calibration_keys\":1,\"held_out_exact_keys\":%d,\"format\":{\"cipher\":%d,\"counter\":%d,\"initial\":%d,\"seed_last\":%d,\"p3_first\":%d,\"interleave\":%d},",OQS_version(),core,OWNERS,fmt.cipher,fmt.counter,fmt.first,fmt.seed_last,fmt.p3_first,fmt.interleave);
    printf("\"compact_enrollment_bytes\":%zu,\"expanded_cache_bytes\":%zu,\"additional_layout_scratch_bytes\":%d,\"batch_cpu_ns\":{",(size_t)OWNERS*COMPACT,(size_t)OWNERS*EXPANDED,fmt.interleave ? STREAM : 0);
    for (int m=0;m<METHODS;m++) {
        printf("%s\"%s\":[",m ? "," : "",names[m]);
        for (int r=0;r<ROUNDS;r++) printf("%s%llu",r ? "," : "",(unsigned long long)samples[m][r]);
        printf("]"); qsort(samples[m],ROUNDS,sizeof(uint64_t),compare_u64); med[m]=samples[m][ROUNDS/2];
    }
    printf("},\"modeled_first_strictly_cheaper_reuse_count\":");
    if (med[DIRECT]>med[CACHED]) printf("%llu",(unsigned long long)(med[BUILD]/(med[DIRECT]-med[CACHED])+1)); else printf("null");
    puts(",\"scope\":\"Preauthenticated compact keys. Warm resident memory, one host thread. Modeled count is total visits per key including the first. Cache bytes exclude the compact source, scratch and harness oracle. No storage I/O, wallet-device profile or block CPU bound.\"}");
    free(owners); free(stream); free(scratch); OQS_SIG_free(stock_alg); OQS_SIG_free(compact_alg); OQS_destroy(); return 0;
}
