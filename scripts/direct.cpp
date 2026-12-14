// Independent direct count of all ordinary cubic windows at the three examples.
// Compile with a C++17 compiler. Peak allocation is about two GiB.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using Byte = std::uint8_t;
static void check(bool b) {
    if (!b) throw std::runtime_error("invalid prime, orbit or count");
}

template<U P, U G> void scan(U expected) {
    static_assert(P % 6 == 1 && G < 10 && P < (U(1) << 34));
    for (U q = 2; q*q <= P; ++q) check(P%q != 0);

    // Every ordinary site has a unique representative up to negation.
    // The test for repeated writes checks that powers of G hit every pair.
    constexpr U H = (P-1)/2;
    std::vector<Byte> colour(H+1, 255);
    U x = 1;
    Byte label = 0;
    for (U i = 0; i < H; ++i) {
        const U slot = std::min(x, P-x);
        check(slot && colour[slot] == 255);
        colour[slot] = label;
        x = (x*G)%P;
        label = (label == 2 ? 0 : label+1);
    }
    check(x == P-1 && label == 0);

    // Scan the four-site windows contained in each half by reflection.
    // Then handle the starts H-2, H-1 and H separately.
    U half = 0;
    for (U i=1; i+3 <= H; ++i) {
        half += (colour[i]==colour[i+1]) & (colour[i]==colour[i+2])
                & (colour[i]==colour[i+3]);
    }
    auto at = [&](U a) { return colour[std::min(a,P-a)]; };
    U central = 0;
    for (U i=H-2; i<=H; ++i)
        central += at(i)==at(i+1) && at(i)==at(i+2) && at(i)==at(i+3);
    check(2*half+central == expected);
    std::printf("%llu,%llu,%llu,%llu,%llu,%llu\n",
        (unsigned long long)P, (unsigned long long)G, (unsigned long long)H,
        (unsigned long long)half, (unsigned long long)central,
        (unsigned long long)(2*half+central));
    std::fflush(stdout);
}

int main() {
    std::puts("p,generator,distinct_pairs,one_half,central,total");
    scan<1000033,5>(36876);
    scan<4294967197,6>(159072704);
    scan<4294967311,3>(159072584);
}
