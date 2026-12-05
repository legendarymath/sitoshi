#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

/* Linux host probe. An exec discards the key-generation address space.
 * The image holds a native expanded secret key followed by its public key.
 * This exercises the liboqs caller boundary. Internal stack or heap copies,
 * embedded flash buses, side channels and total device RAM are unmeasured. */
static const int key_fd = 3;
static const int seals = F_SEAL_WRITE | F_SEAL_GROW | F_SEAL_SHRINK | F_SEAL_SEAL;
static const char *const algorithms[] = {
    "ML-DSA-44", "Falcon-padded-512", "SLH_DSA_PURE_SHA2_128S"
};

static void require(bool ok, const char *operation) {
    if (!ok) {
        fprintf(stderr, "Failed: %s\n", operation);
        exit(EXIT_FAILURE);
    }
}

static size_t public_offset(const OQS_SIG *scheme) {
    /* Keep both provider buffers aligned even for odd-length secret keys. */
    return (scheme->length_secret_key + 63u) & ~(size_t)63u;
}

static uint64_t timestamp_ns(clockid_t clock_id) {
    struct timespec t;
    require(clock_gettime(clock_id, &t) == 0, "read clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static void measure(const char *name) {
    OQS_SIG *scheme = OQS_SIG_new(name);
    require(scheme != NULL, name);
    const size_t pk_offset = public_offset(scheme);
    const size_t image_size = pk_offset + scheme->length_public_key;
    struct stat info;
    require(fstat(key_fd, &info) == 0 && info.st_size == (off_t)image_size,
            "fresh process received the complete key image");
    int observed = fcntl(key_fd, F_GET_SEALS);
    require(observed >= 0 && (observed & seals) == seals, "key image seals");
    errno = 0;
    void *writable = mmap(NULL, image_size, PROT_READ | PROT_WRITE, MAP_SHARED, key_fd, 0);
    require(writable == MAP_FAILED && errno == EPERM, "kernel rejected writable shared mapping");
    const uint8_t *image = mmap(NULL, image_size, PROT_READ, MAP_SHARED, key_fd, 0);
    require(image != MAP_FAILED, "map sealed image read-only");
    require(close(key_fd) == 0, "close image descriptor after mapping");
    uint8_t *signature = malloc(scheme->length_signature);
    require(signature != NULL, "allocate signature output");

    for (unsigned trial = 0; trial < 4; ++trial) {
        uint8_t message[32];
        OQS_randombytes(message, sizeof(message));
        size_t written = 0;
        uint64_t wall_start = timestamp_ns(CLOCK_MONOTONIC);
        uint64_t cpu_start = timestamp_ns(CLOCK_THREAD_CPUTIME_ID);
        OQS_STATUS signed_ok = OQS_SIG_sign(scheme, signature, &written,
                                            message, sizeof(message), image);
        uint64_t cpu_ns = timestamp_ns(CLOCK_THREAD_CPUTIME_ID) - cpu_start;
        uint64_t wall_ns = timestamp_ns(CLOCK_MONOTONIC) - wall_start;
        require(signed_ok == OQS_SUCCESS && written == scheme->length_signature,
                "sign from read-only key and return the fixed wire length");
        require(OQS_SIG_verify(scheme, message, sizeof(message), signature, written,
                               image + pk_offset) == OQS_SUCCESS, "verify using paired public key");
        message[0] ^= 1u;
        require(OQS_SIG_verify(scheme, message, sizeof(message), signature, written,
                               image + pk_offset) != OQS_SUCCESS, "reject changed message");
        printf("{\"algorithm\":\"%s\",\"liboqs\":\"%s\",\"trial\":%u,"
               "\"expanded_secret_key_bytes\":%zu,\"public_key_bytes\":%zu,"
               "\"signature_bytes\":%zu,\"sign_cpu_ns\":%" PRIu64 ","
               "\"sign_wall_ns\":%" PRIu64 ",\"writable_shared_map_refused\":true,"
               "\"changed_message_rejected\":true,\"physical_wallet\":false}\n",
               name, OQS_version(), trial + 1, scheme->length_secret_key,
               scheme->length_public_key, written, cpu_ns, wall_ns);
    }
    free(signature);
    require(munmap((void *)image, image_size) == 0, "unmap read-only image");
    OQS_SIG_free(scheme);
}

static void provision_and_restart(const char *name) {
    OQS_SIG *scheme = OQS_SIG_new(name);
    require(scheme != NULL, name);
    const size_t pk_offset = public_offset(scheme);
    const size_t image_size = pk_offset + scheme->length_public_key;
    int fd = memfd_create("sitoshi-public-test-keypair", MFD_ALLOW_SEALING);
    require(fd >= 0, "create anonymous image");
    require(ftruncate(fd, (off_t)image_size) == 0, "size image");
    uint8_t *image = mmap(NULL, image_size, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    require(image != MAP_FAILED, "map image for provisioning");
    require(OQS_SIG_keypair(scheme, image + pk_offset, image) == OQS_SUCCESS, "generate test keypair");
    require(munmap(image, image_size) == 0, "release provisioning mapping");
    require(fcntl(fd, F_ADD_SEALS, seals) == 0, "seal image");
    OQS_SIG_free(scheme);

    pid_t worker = fork();
    require(worker >= 0, "fork measurement worker");
    if (worker == 0) {
        if (fd != key_fd) {
            if (dup2(fd, key_fd) < 0) _exit(126);
            close(fd);
        }
        execl("/proc/self/exe", "signer_readonly_key_image", "--measure", name, (char *)NULL);
        _exit(127);
    }
    require(close(fd) == 0, "close parent image descriptor");
    int status = 0;
    pid_t finished;
    do {
        finished = waitpid(worker, &status, 0);
    } while (finished < 0 && errno == EINTR);
    require(finished == worker && WIFEXITED(status) && WEXITSTATUS(status) == 0, name);
}

int main(int argc, char **argv) {
    OQS_init();
    if (argc == 3 && strcmp(argv[1], "--measure") == 0) {
        measure(argv[2]);
    } else {
        require(argc == 1, "invoke with no arguments");
        for (size_t i = 0; i < sizeof(algorithms) / sizeof(algorithms[0]); ++i)
            provision_and_restart(algorithms[i]);
        puts("{\"result\":\"PASS\",\"scope\":\"Linux liboqs read-only caller key images\"}");
    }
    OQS_destroy();
    return EXIT_SUCCESS;
}
