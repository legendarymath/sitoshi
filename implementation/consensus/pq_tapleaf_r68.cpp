// SIT-BIP-0002 native ML-DSA-44 primitives and shallow R6.8 accounting fixtures.
// --self-test emits a JSON measurement after checking the native primitives.
// --verify-digest reads pk[1312] || digest[32] || signature[2420] from stdin.
// Exit codes for that command: 0 valid, 1 invalid signature, 2 harness error.
// This component receives a digest. It does not authenticate a prevout, execute
// a leaf, derive a signing digest, or decide whether a transaction is valid.
#include <oqs/oqs.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Bytes = std::vector<uint8_t>;
using Clock = std::chrono::steady_clock;
constexpr size_t pk_bytes = 1312;
constexpr size_t sig_bytes = 2420;
constexpr size_t digest_bytes = 32;
constexpr size_t reference_floor = 3256;

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

struct View {
    const uint8_t* data = nullptr;
    size_t size = 0;
};
View view(const Bytes& bytes) { return {bytes.data(), bytes.size()}; }

// Only the witness item descriptors are materialized. The caller owns the wire
// bytes and must keep them alive and immutable while using the returned views.
class Reader {
    View wire;
    size_t pos = 0;
public:
    explicit Reader(View input) : wire(input) {}
    size_t remaining() const { return wire.size - pos; }
    bool compact(uint64_t& result) {
        if (!remaining()) return false;
        const uint8_t prefix = wire.data[pos++];
        if (prefix < 253) { result = prefix; return true; }
        const unsigned width = prefix == 253 ? 2 : prefix == 254 ? 4 : 8;
        if (remaining() < width) return false;
        result = 0;
        for (unsigned i = 0; i < width; ++i)
            result |= uint64_t(wire.data[pos++]) << (8 * i);
        return result >= (width == 2 ? UINT64_C(253) : width == 4 ? UINT64_C(65536) : UINT64_C(4294967296));
    }
    bool item(View& out) {
        uint64_t length;
        if (!compact(length) || length > remaining()) return false;
        out = {wire.data + pos, static_cast<size_t>(length)};
        pos += out.size;
        return true;
    }
};

struct Witness { size_t count = 0; std::array<View, 4> items{}; };
bool read_fixture_frame(View wire, Witness& out) {
    Reader reader(wire);
    uint64_t count;
    if (!reader.compact(count) || (count != 3 && count != 4)) return false;
    Witness parsed;
    parsed.count = static_cast<size_t>(count);
    for (size_t i = 0; i < parsed.count; ++i)
        if (!reader.item(parsed.items[i])) return false;
    if (reader.remaining()) return false;
    out = parsed;
    return true;
}

bool verify_digest(const OQS_SIG* alg, View key, View digest, View sig) {
    if (key.size != pk_bytes || digest.size != digest_bytes || sig.size != sig_bytes) return false;
    return OQS_SIG_verify(alg, digest.data, digest.size, sig.data, sig.size, key.data) == OQS_SUCCESS;
}

Bytes sign(const OQS_SIG* alg, const Bytes& sk, const Bytes& message) {
    Bytes signature(alg->length_signature);
    size_t length = 0;
    require(OQS_SIG_sign(alg, signature.data(), &length, message.data(), message.size(), sk.data()) == OQS_SUCCESS, "ML-DSA sign failed");
    require(length == sig_bytes, "unexpected signature length");
    return signature;
}

void append_item(Bytes& wire, const Bytes& bytes) {
    require(bytes.size() <= 65535, "fixture writer width exceeded");
    if (bytes.size() < 253) wire.push_back(static_cast<uint8_t>(bytes.size()));
    else {
        wire.push_back(253);
        wire.push_back(static_cast<uint8_t>(bytes.size()));
        wire.push_back(static_cast<uint8_t>(bytes.size() >> 8));
    }
    wire.insert(wire.end(), bytes.begin(), bytes.end());
}

// These last two items are size fixtures. They are never executed as scripts.
Bytes accounting_fixture(const Bytes& signature, const Bytes* key) {
    Bytes wire{static_cast<uint8_t>(key ? 4 : 3)};
    append_item(wire, signature);
    if (key) append_item(wire, *key);
    append_item(wire, Bytes(35));
    append_item(wire, Bytes(33));
    return wire;
}

void check_reader_boundaries() {
    Witness w;
    for (const Bytes& invalid : std::vector<Bytes>{{}, {3,0,0}, {3,0,0,0,0}, {253,3,0,0,0,0}, {3,253,1,0,0,0,0}, {3,254,253,0,0,0}, {3,255,255,255,255,255,255,255,255,255}})
        require(!read_fixture_frame(view(invalid), w), "invalid CompactSize frame accepted");
    const Bytes empty_items{3,0,0,0};
    require(read_fixture_frame(view(empty_items), w) && w.count == 3, "valid empty-item framing rejected");
}

void self_test(const OQS_SIG* alg) {
    check_reader_boundaries();
    Bytes pk(pk_bytes), sk(alg->length_secret_key);
    require(OQS_SIG_keypair(alg, pk.data(), sk.data()) == OQS_SUCCESS, "keypair failed");
    Bytes first_digest(digest_bytes, 0x19), second_digest(digest_bytes, 0x72);
    const Bytes first_sig = sign(alg, sk, first_digest), second_sig = sign(alg, sk, second_digest);
    OQS_MEM_cleanse(sk.data(), sk.size());
    const Bytes disclosure = accounting_fixture(first_sig, &pk), reference = accounting_fixture(second_sig, nullptr);
    Witness first, second;
    require(read_fixture_frame(view(disclosure), first) && first.count == 4, "disclosure frame");
    require(read_fixture_frame(view(reference), second) && second.count == 3, "reference frame");
    require(first.items[0].data == disclosure.data() + 4 && first.items[1].data == disclosure.data() + 4 + sig_bytes + 3, "disclosure views do not alias wire");
    require(second.items[0].data == reference.data() + 4, "reference view does not alias wire");
    require(verify_digest(alg, first.items[1], view(first_digest), first.items[0]), "disclosure signature rejected");
    require(verify_digest(alg, first.items[1], view(second_digest), second.items[0]), "second signature rejected with borrowed key");
    require(!verify_digest(alg, first.items[1], view(first_digest), second.items[0]), "changed digest accepted");
    Bytes damaged = first_sig;
    damaged[0] ^= 1;
    require(!verify_digest(alg, view(pk), view(first_digest), view(damaged)), "changed signature accepted");
    require(!verify_digest(alg, {pk.data(), pk.size()-1}, view(first_digest), view(first_sig)), "short key accepted");
    require(!verify_digest(alg, view(pk), view(first_digest), {first_sig.data(), first_sig.size()-1}), "short signature accepted");
    require(!verify_digest(alg, view(pk), {first_digest.data(), first_digest.size()-1}, view(first_sig)), "short digest accepted");
    require(!read_fixture_frame({disclosure.data(), disclosure.size()-1}, first), "truncated disclosure accepted");
    constexpr size_t stripped_input_bytes = 41;
    const size_t disclosure_wu = 4*stripped_input_bytes + disclosure.size();
    const size_t reference_wu = 4*stripped_input_bytes + reference.size();
    const size_t reference_charge = std::max(reference_wu, reference_floor);
    require(disclosure_wu == 3973 && reference_wu == 2658 && reference_charge == 3256, "Turn 242 shallow accounting mismatch");

    constexpr unsigned rounds = 9, pairs = 32;
    auto elapsed = [&](bool parse) {
        const auto start = Clock::now();
        for (unsigned i = 0; i < pairs; ++i) {
            if (parse) {
                Witness a, b;
                require(read_fixture_frame(view(disclosure), a) && read_fixture_frame(view(reference), b), "timed frame failed");
                require(verify_digest(alg, a.items[1], view(first_digest), a.items[0]) && verify_digest(alg, a.items[1], view(second_digest), b.items[0]), "timed framed check failed");
            } else {
                require(verify_digest(alg, view(pk), view(first_digest), view(first_sig)) && verify_digest(alg, view(pk), view(second_digest), view(second_sig)), "timed direct check failed");
            }
        }
        return std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now()-start).count();
    };
    std::array<int64_t, rounds> direct{}, framed{};
    for (unsigned i = 0; i < rounds; ++i) {
        if (i % 2 == 0) { direct[i] = elapsed(false); framed[i] = elapsed(true); }
        else { framed[i] = elapsed(true); direct[i] = elapsed(false); }
    }
    std::cout << "{\"provider\":\"ML-DSA-44\",\"liboqs\":\"" << OQS_version() << "\",\"scope\":\"warm repeated signature pairs; supplied digests and public key; shallow size fixtures\",\"disclosure_serialized_wu\":" << disclosure_wu << ",\"reference_serialized_wu\":" << reference_wu << ",\"reference_charged_wu\":" << reference_charge << ",\"pairs_per_sample\":" << pairs << ",\"samples\":[";
    for (unsigned i = 0; i < rounds; ++i) {
        if (i) std::cout << ',';
        std::cout << "{\"first\":\"" << (i % 2 ? "framed" : "direct") << "\",\"direct_ns\":" << direct[i] << ",\"framed_ns\":" << framed[i] << '}';
    }
    std::cout << "]}\n";
}

int run(int argc, char** argv) {
    require(argc == 2, "expected --self-test or --verify-digest");
    std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)> alg(OQS_SIG_new("ML-DSA-44"), OQS_SIG_free);
    require(static_cast<bool>(alg), "ML-DSA-44 unavailable in liboqs");
    require(alg->length_public_key == pk_bytes && alg->length_signature == sig_bytes, "unexpected provider widths");
    const std::string command = argv[1];
    if (command == "--self-test") { self_test(alg.get()); return 0; }
    require(command == "--verify-digest", "unknown command");
    std::array<uint8_t, pk_bytes + digest_bytes + sig_bytes> record{};
    std::cin.read(reinterpret_cast<char*>(record.data()), record.size());
    require(static_cast<size_t>(std::cin.gcount()) == record.size() && std::cin.peek() == std::char_traits<char>::eof() && !std::cin.bad(), "incorrect digest-check record length");
    return verify_digest(alg.get(), {record.data(), pk_bytes}, {record.data()+pk_bytes, digest_bytes}, {record.data()+pk_bytes+digest_bytes, sig_bytes}) ? 0 : 1;
}
}
int main(int argc, char** argv) {
    OQS_init();
    int code = 2;
    try { code = run(argc, argv); }
    catch (const std::exception& e) { std::cerr << e.what() << '\n'; }
    OQS_destroy();
    return code;
}
