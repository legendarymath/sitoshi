"""Compare Falcon-padded-512 seed regeneration and private-key import across two liboqs releases.

The seed fixture specifies the bytes delivered to liboqs, independently of how
many times a backend calls its RNG. It is a public regression fixture. Never
use these streams for funded keys. All private key bytes stay in test processes.
Set SITOSHI_LIBOQS_GIT to a local git mirror containing tag 0.12.0 for offline use.
"""
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import tempfile


TAG = '0.12.0'
ALG = 'Falcon-padded-512'
SEEDS = range(4)
WORKER = r'''
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <dlfcn.h>
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static FILE *tape;
static void fixture_rng(uint8_t *out, size_t n) {
    if (!tape || fread(out, 1, n, tape) != n) exit(80);
}
static void read_exact(uint8_t *p, size_t n) {
    if (fread(p, 1, n, stdin) != n) exit(81);
}
static void write_exact(const uint8_t *p, size_t n) {
    if (fwrite(p, 1, n, stdout) != n) exit(82);
}
int main(int argc, char **argv) {
    if (argc < 2 || argc > 3) return 83;
    if (fesetenv(FE_DFL_ENV) || fegetround() != FE_TONEAREST) return 84;
    OQS_init();
    OQS_SIG *s = OQS_SIG_new("Falcon-padded-512");
    if (!s) return 85;
    if (!strcmp(argv[1], "info")) {
        Dl_info d;
        if (!dladdr((void *)OQS_version, &d) || !d.dli_fname) return 86;
        printf("%s\n%s\n%zu %zu %zu\n", OQS_version(), d.dli_fname,
               s->length_public_key, s->length_secret_key, s->length_signature);
        OQS_SIG_free(s);
        OQS_destroy();
        return 0;
    }
    size_t pn = s->length_public_key, kn = s->length_secret_key, sn = s->length_signature;
    uint8_t *pk = malloc(pn), *sk = calloc(kn, 1), *sig = malloc(sn), msg[32];
    if (!pk || !sk || !sig) return 87;
    if (argc == 3) {
        tape = fopen(argv[2], "rb");
        if (!tape) return 88;
        OQS_randombytes_custom_algorithm(fixture_rng);
    }
    int result = 0;
    if (!strcmp(argv[1], "keygen") && tape) {
        if (OQS_SIG_keypair(s, pk, sk) != OQS_SUCCESS) return 89;
        write_exact(pk, pn);
        write_exact(sk, kn);
    } else if (!strcmp(argv[1], "sign") && tape) {
        read_exact(sk, kn);
        read_exact(msg, sizeof msg);
        size_t written = 0;
        if (OQS_SIG_sign(s, sig, &written, msg, sizeof msg, sk) != OQS_SUCCESS) result = 10;
        else if (written != sn) return 90;
        else write_exact(sig, written);
    } else if (!strcmp(argv[1], "verify") && !tape) {
        read_exact(pk, pn);
        read_exact(msg, sizeof msg);
        read_exact(sig, sn);
        result = OQS_SIG_verify(s, msg, sizeof msg, sig, sn, pk) == OQS_SUCCESS ? 0 : 11;
    } else return 91;
    if (fgetc(stdin) != EOF || ferror(stdin)) return 92;
    if (tape) fclose(tape);
    OQS_MEM_secure_free(sk, kn);
    free(pk);
    free(sig);
    OQS_SIG_free(s);
    OQS_destroy();
    return result;
}
'''


def build(*args):
    subprocess.run(args, check=True, stdout=subprocess.DEVNULL)


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


class Backend:
    def __init__(self, root, name, include, library):
        self.exe = root / ('worker-' + name)
        library = library.resolve(strict=True)
        build('cc', '-std=c11', '-O2', '-fPIE', '-pie', '-I', include,
              root / 'worker.c', library, '-Wl,-rpath,' + str(library.parent),
              '-pthread', '-ldl', '-lm', '-o', self.exe)
        self.env = dict(os.environ)
        self.env.pop('LD_PRELOAD', None)
        self.env['LD_LIBRARY_PATH'] = str(library.parent) + os.pathsep + self.env.get('LD_LIBRARY_PATH', '')
        version, mapped, sizes = self.call('info')[1].decode().splitlines()
        require(os.path.samefile(mapped, library), f'{name} loaded an unexpected library: {mapped}')
        self.pk, self.sk, self.sig = map(int, sizes.split())
        self.info = {'version': version, 'sha256': hashlib.sha256(library.read_bytes()).hexdigest(),
                     'pk_bytes': self.pk, 'sk_bytes': self.sk, 'sig_bytes': self.sig}

    def call(self, action, data=b'', tape=None, allowed=(0,)):
        args = [self.exe, action]
        if tape is not None:
            args.append(tape)
        proc = subprocess.run(args, input=data, stdout=subprocess.PIPE, env=self.env, timeout=30)
        require(proc.returncode in allowed, f'{self.exe.name} {action} exited {proc.returncode}')
        return proc.returncode, proc.stdout

    def verifies(self, pk, msg, sig):
        return self.call('verify', pk + msg + sig, allowed=(0, 11))[0] == 0


def randomness(root, domain):
    name = root / (domain + '.rng')
    name.write_bytes(hashlib.shake_256(b'Sitoshi/Falcon/interop/v1/' + domain.encode()).digest(1 << 20))
    return name


def experiment(root):
    old = root / 'old'
    out = root / 'build'
    source = os.environ.get('SITOSHI_LIBOQS_GIT', 'https://github.com/open-quantum-safe/liboqs.git')
    build('git', 'clone', '--quiet', '--depth', '1', '--single-branch', '--branch', TAG, source, old)
    commit = subprocess.check_output(['git', '-C', old, 'rev-parse', 'HEAD'], text=True).strip()
    build('cmake', '-S', old, '-B', out, '-DCMAKE_BUILD_TYPE=Release', '-DBUILD_SHARED_LIBS=ON',
          '-DOQS_BUILD_ONLY_LIB=ON', '-DOQS_MINIMAL_BUILD=SIG_falcon_512;SIG_falcon_padded_512')
    build('cmake', '--build', out, '--target', 'oqs', '--parallel', '8')
    libraries = list(out.rglob('liboqs.so'))
    require(len(libraries) == 1, 'Expected one shared library in the private build')
    (root / 'worker.c').write_text(WORKER, encoding='utf-8')
    core_so = Path(os.environ.get('SITOSHI_CORE_LIBOQS', '/usr/local/lib/liboqs.so.0.18.0-dev'))
    core_headers = Path(os.environ.get('SITOSHI_CORE_OQS_INCLUDE', '/usr/local/include'))
    hosts = {'old': Backend(root, 'old', out / 'include', libraries[0]),
             'core': Backend(root, 'core', core_headers, core_so)}
    a, b = hosts.values()
    require(a.info['version'] == TAG and a.info['version'] != b.info['version'], 'Expected distinct releases')
    require((a.pk, a.sk, a.sig) == (b.pk, b.sk, b.sig), 'Release wire lengths differ; raw imports need separate framing')
    keys = {}
    fingerprints = {}
    for label, host in hosts.items():
        fingerprints[label] = []
        for index in SEEDS:
            tape = randomness(root, f'key-{index}')
            packet = host.call('keygen', tape=tape)[1]
            require(len(packet) == host.pk + host.sk, 'Incomplete generated key record')
            require(packet == host.call('keygen', tape=tape)[1], 'Same-build regeneration drift')
            pk, sk = packet[:host.pk], packet[host.pk:]
            keys[label, index] = pk, sk
            fingerprints[label].append(hashlib.sha256(pk).hexdigest())
        require(len(set(fingerprints[label])) == len(SEEDS), 'Distinct funding keys required')
    matched = [keys['old', i][0] == keys['core', i][0] for i in SEEDS]
    panels = []
    for origin in hosts:
        for signer_name, signer in hosts.items():
            for i in SEEDS:
                pk, sk = keys[origin, i]
                wrong_pk = keys[origin, (i + 1) % len(SEEDS)][0]
                domain = f'pay-{origin}-{signer_name}-{i}'
                msg = hashlib.sha256(domain.encode()).digest()
                changed = bytes([msg[0] ^ 1]) + msg[1:]
                rc, sig = signer.call('sign', sk + msg, randomness(root, domain), allowed=(0, 10))
                panel = {'funding': origin, 'signer': signer_name, 'seed': i, 'signed': rc == 0, 'verified': {}}
                require(origin != signer_name or rc == 0, 'Same-release signing control failed')
                if rc == 0:
                    require(len(sig) == signer.sig, 'Incomplete padded signature')
                    for name, verifier in hosts.items():
                        accepted = verifier.verifies(pk, msg, sig)
                        require(not verifier.verifies(pk, changed, sig), 'Changed payment accepted')
                        require(not verifier.verifies(wrong_pk, msg, sig), 'Wrong funding key accepted')
                        require(not (origin == signer_name == name) or accepted, 'Same-release verification control failed')
                        panel['verified'][name] = accepted
                panels.append(panel)
    foreign = [p for p in panels if p['funding'] != p['signer']]
    return {'status': 'MEASURED', 'algorithm': ALG, 'arch': platform.machine(), 'source_tag': TAG,
            'source_commit': commit, 'builds': {k: v.info for k, v in hosts.items()},
            'funding_pk_sha256': fingerprints, 'same_seed_same_funded_key': matched,
            'foreign_archives_tested': len(foreign),
            'foreign_archives_accepted_by_both': sum(p['signed'] and all(p['verified'].values()) for p in foreign),
            'negative_verifications_passed': 2 * sum(len(p['verified']) for p in panels), 'panels': panels,
            'scope': 'Public fixture RNG, default FP environment, two host libraries. Physical firmware, deployed wallet seed derivation and device leakage remain unmeasured.'}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='falcon-interop-') as directory:
        print(json.dumps(experiment(Path(directory)), sort_keys=True))
