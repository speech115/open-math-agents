// Finite verification of the necessary 7-power congruence for OEIS A398769.
// Decimal positions are counted from zero at the units digit.
#include <cstdint>
#include <algorithm>
#include <iostream>
#include <vector>

using u64 = std::uint64_t;
using u128 = __uint128_t;

constexpr u64 pow7(unsigned exponent) {
    u64 result = 1;
    for (unsigned i = 0; i < exponent; ++i) result *= 7;
    return result;
}
constexpr u64 modulus = pow7(22);
constexpr u64 limit = 10000000;
constexpr u64 bucket_count = pow7(7);
u64 power10(u64 exponent, u64 m) {
    u64 value = 1;
    u64 base = 10 % m;
    while (exponent != 0) {
        if (exponent & 1) value = u128(value) * base % m;
        base = u128(base) * base % m;
        exponent >>= 1;
    }
    return value;
}

// Used only for the final audit. The unreduced modulus 7^23 exceeds 64 bits.
// Repeated doubling keeps every intermediate below twice that modulus.
u128 multiply_mod(u128 a, u128 b, u128 m) {
    u128 acc = 0;
    while (b) {
        if (b & 1) acc = (acc+a)%m;
        a = (a+a)%m;
        b >>= 1;
    }
    return acc;
}

u128 wide_power10(u64 exponent, u128 m) {
    u128 value = 1, base = 10;
    while (exponent) {
        if (exponent & 1) value = multiply_mod(value, base, m);
        base = multiply_mod(base, base, m);
        exponent >>= 1;
    }
    return value;
}

int main() {
    // Above length 24, the original modulus 7^(n-2) is divisible by 7^23.
    // Below that cutoff use the exact modulus, including all positions j<n.
    for (u64 n = 3; n < 25; n += 2) {
        const u64 m = pow7(n - 2);
        for (u64 j = 0; j < n; ++j) {
            if (u128(7) * power10(n, m) % m == (25 + u128(18) * power10(j, m)) % m) {
                std::cerr << "small hit " << n << " " << j << "\n";
                return 1;
            }
        }
    }

    // Modulo 7 we must have j=6b+3. Divide the original congruence by 7.
    // Each position group fits one complete period of the low residues.
    // Store the full residue in the indexed cell. Any unexpected collision
    // aborts the test. Re-scan the lengths for each disjoint position group.
    const u64 position_count = (limit + 2) / 6;
    std::vector<u64> table(bucket_count);
    u64 right = 2575, left = 0, hits = 0, lengths = 0;
    for (u64 begin = 0; begin < position_count; begin += bucket_count) {
        std::fill(table.begin(), table.end(), 0);
        const u64 end = std::min(begin + bucket_count, position_count);
        for (u64 b = begin; b < end; ++b) {
            auto &entry = table[right % bucket_count];
            if (entry != 0) {
                std::cerr << "low-residue collision at position " << 6*b+3 << "\n";
                return 2;
            }
            entry = right + 1;
            right = (u128(right)*1000000 + modulus - 3571425) % modulus;
        }
        left = power10(25, modulus);
        lengths = 0;
        for (u64 n = 25; n <= limit; n += 2, ++lengths) {
            if (table[left % bucket_count] == left+1) {
                std::cout << "modular hit: n=" << n << " b in [" << begin << "," << end << ")\n";
                ++hits;
            }
            left = u128(left)*100 % modulus;
        }
    }
    const u128 wide = u128(7)*modulus;
    const u128 numerator = 25+18*wide_power10(3+6*position_count, wide);
    if (numerator%7 != 0 || right != (numerator/7)%modulus ||
        left != power10(25+2*lengths, modulus))
        return 3;
    std::cout << "limit=" << limit << " lengths=" << lengths << " positions=" << position_count
              << " M=" << modulus << " left_end=" << left << " right_end=" << right
              << " hits=" << hits << "\n";
    return hits != 0;
}
