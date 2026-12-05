#include <oqs/oqs.h>
#include <openssl/evp.h>
#include <sched.h>
#include <sys/utsname.h>
#include <time.h>

#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <memory>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Bytes = std::vector<uint8_t>;
constexpr size_t cases = 8;
constexpr size_t rounds = 257;

void require(bool condition, const std::string& message) {
    if (!condition) throw std::runtime_error(message);
}

uint64_t now(clockid_t clock) {
    timespec t{};
    require(clock_gettime(clock, &t) == 0, "clock_gettime failed");
    return uint64_t(t.tv_sec) * 1000000000ULL + uint64_t(t.tv_nsec);
}

int pin_cpu() {
    cpu_set_t allowed;
    CPU_ZERO(&allowed);
    require(sched_getaffinity(0, sizeof allowed, &allowed) == 0, "cannot read CPU affinity");
    for (int i = 0; i < CPU_SETSIZE; ++i) {
        if (!CPU_ISSET(i, &allowed)) continue;
        cpu_set_t one;
        CPU_ZERO(&one);
        CPU_SET(i, &one);
        require(sched_setaffinity(0, sizeof one, &one) == 0, "cannot pin benchmark thread");
        return i;
    }
    throw std::runtime_error("empty CPU affinity mask");
}

std::string cpu_model() {
    std::ifstream input("/proc/cpuinfo");
    std::string line;
    while (std::getline(input, line)) {
        if (line.rfind("model name", 0) != 0) continue;
        const auto colon = line.find(':');
        if (colon != std::string::npos) return line.substr(line.find_first_not_of(" \t", colon + 1));
    }
    return "unreported";
}

std::string normalized(const char* name) {
    std::string out;
    for (unsigned char ch : std::string(name)) {
        if (std::isalnum(ch)) out.push_back(static_cast<char>(std::tolower(ch)));
    }
    return out;
}

std::string provider_name(const std::vector<std::string>& exact_names) {
    for (int i = 0; i < OQS_SIG_alg_count(); ++i) {
        const char* name = OQS_SIG_alg_identifier(i);
        if (!name || !OQS_SIG_alg_is_enabled(name)) continue;
        if (std::find(exact_names.begin(), exact_names.end(), normalized(name)) != exact_names.end()) return name;
    }
    throw std::runtime_error("required algorithm unavailable: " + exact_names.front());
}

struct Vector {
    std::array<uint8_t, 32> message{};
    Bytes signature;
};

// Each field starts with its 64-bit little-endian length. The receipt hashes public data only.
void field(Bytes& transcript, const uint8_t* data, size_t length) {
    const auto n = static_cast<uint64_t>(length);
    for (unsigned i = 0; i < 8; ++i) transcript.push_back(static_cast<uint8_t>(n >> (8 * i)));
    transcript.insert(transcript.end(), data, data + length);
}

std::string sha256(const Bytes& data) {
    std::array<unsigned char, EVP_MAX_MD_SIZE> digest{};
    unsigned length = 0;
    require(EVP_Digest(data.data(), data.size(), digest.data(), &length, EVP_sha256(), nullptr) == 1 && length == 32, "SHA-256 failed");
    std::ostringstream out;
    for (unsigned i = 0; i < length; ++i) out << std::hex << std::setw(2) << std::setfill('0') << unsigned(digest[i]);
    return out.str();
}

std::string measure(const std::string& name) {
    std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)> sig(OQS_SIG_new(name.c_str()), OQS_SIG_free);
    require(bool(sig), "cannot initialize " + name);
    Bytes pk(sig->length_public_key), sk(sig->length_secret_key);
    require(OQS_SIG_keypair(sig.get(), pk.data(), sk.data()) == OQS_SUCCESS, "key generation failed");
    std::array<Vector, cases> corpus;
    Bytes transcript;
    field(transcript, reinterpret_cast<const uint8_t*>(name.data()), name.size());
    field(transcript, pk.data(), pk.size());
    for (size_t i = 0; i < cases; ++i) {
        auto& v = corpus[i];
        for (size_t j = 0; j < v.message.size(); ++j) v.message[j] = static_cast<uint8_t>(32 * i + j);
        v.signature.resize(sig->length_signature);
        size_t length = 0;
        require(OQS_SIG_sign(sig.get(), v.signature.data(), &length, v.message.data(), v.message.size(), sk.data()) == OQS_SUCCESS, "sign failed");
        require(length > 0 && length <= v.signature.size(), "unexpected signature length");
        v.signature.resize(length);
        field(transcript, v.message.data(), v.message.size());
        field(transcript, v.signature.data(), v.signature.size());
    }
    OQS_MEM_cleanse(sk.data(), sk.size());
    auto verify = [&](size_t message, size_t signature) {
        const auto& m = corpus[message].message;
        const auto& s = corpus[signature].signature;
        return OQS_SIG_verify(sig.get(), m.data(), m.size(), s.data(), s.size(), pk.data());
    };
    for (size_t i = 0; i < cases; ++i) {
        require(verify(i, i) == OQS_SUCCESS, "valid control refused");
        require(verify((i + 1) % cases, i) != OQS_SUCCESS, "wrong-message control accepted");
    }

    std::ostringstream out;
    out << std::setprecision(12) << "{\"algorithm\":" << std::quoted(name)
        << ",\"public_key_bytes\":" << pk.size() << ",\"signature_bytes\":[";
    for (size_t i = 0; i < cases; ++i) out << (i ? "," : "") << corpus[i].signature.size();
    out << "],\"public_corpus_sha256\":" << std::quoted(sha256(transcript))
        << ",\"valid_controls\":" << cases << ",\"wrong_message_refusals\":" << cases << ",\"timings\":[";
    for (const size_t batch : {1U, 8U, 64U}) {
        std::vector<uint64_t> wall_samples;
        uint64_t total_wall = 0, total_cpu = 0;
        size_t successes = 0;
        for (size_t r = 0; r < rounds; ++r) {
            const uint64_t cpu_start = now(CLOCK_THREAD_CPUTIME_ID);
            const uint64_t wall_start = now(CLOCK_MONOTONIC_RAW);
            for (size_t j = 0; j < batch; ++j) {
                const size_t i = (r + j) % cases;
                successes += verify(i, i) == OQS_SUCCESS;
            }
            const uint64_t elapsed = now(CLOCK_MONOTONIC_RAW) - wall_start;
            total_cpu += now(CLOCK_THREAD_CPUTIME_ID) - cpu_start;
            total_wall += elapsed;
            wall_samples.push_back(elapsed);
        }
        const size_t calls = rounds * batch;
        require(successes == calls && total_wall > 0 && total_cpu > 0, "incomplete timing sample");
        std::sort(wall_samples.begin(), wall_samples.end());
        const size_t p99 = (99 * rounds + 99) / 100 - 1;
        out << (batch == 1 ? "" : ",") << "{\"calls_per_sample\":" << batch << ",\"samples\":" << rounds
            << ",\"successful_calls\":" << successes << ",\"wall_total_ns\":" << total_wall
            << ",\"thread_total_ns\":" << total_cpu << ",\"mean_wall_us_per_call\":" << double(total_wall) / (1000.0 * calls)
            << ",\"wall_sample_p50_ns\":" << wall_samples[rounds / 2] << ",\"wall_sample_p99_ns\":" << wall_samples[p99] << '}';
    }
    out << "]}";
    return out.str();
}
} // namespace

int main() {
    try {
        const int cpu = pin_cpu();
        utsname host{};
        require(uname(&host) == 0, "uname failed");
        OQS_init();
        const std::array<std::string, 3> names = {provider_name({"mldsa44"}), provider_name({"falconpadded512"}), provider_name({"slhdsapuresha2128s", "slhdsasha2128s"})};
        std::ostringstream out;
        out << "{\"schema\":\"sitoshi/t001-native-verification/1\",\"liboqs\":" << std::quoted(OQS_version())
            << ",\"compiler\":" << std::quoted(__VERSION__) << ",\"arch\":" << std::quoted(host.machine)
            << ",\"cpu_model\":" << std::quoted(cpu_model()) << ",\"logical_cpu\":" << cpu
            << ",\"scope\":\"Warm native verification, one fresh key and eight messages per algorithm. Percentiles are elapsed times per sample. Thread totals include timing instrumentation.\",\"results\":[";
        for (size_t i = 0; i < names.size(); ++i) out << (i ? "," : "") << measure(names[i]);
        out << "]}";
        OQS_destroy();
        std::cout << out.str() << '\n';
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
