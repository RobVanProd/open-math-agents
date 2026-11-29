#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>

using Integer = std::uint64_t;
constexpr unsigned radix = 100000000;
constexpr unsigned limbCount = 30;
constexpr unsigned stepCount = 16;

struct Block {
    unsigned first, last;
    std::array<unsigned, limbCount> limbs;
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::ifstream input(argv[1]);
    if (!input) return 2;
    std::vector<Block> blocks;
    Block block;
    while (input >> block.first >> block.last) {
        if (block.last < block.first || block.last > 1000000000) return 2;
        for (auto& limb : block.limbs) {
            if (!(input >> limb) || limb >= radix) return 2;
        }
        blocks.push_back(block);
    }
    if (blocks.empty() || !input.eof()) return 2;

    std::array<unsigned, 10000> firstSix;
    firstSix.fill(4);
    for (unsigned value = 0; value < firstSix.size(); ++value) {
        unsigned x = value;
        for (unsigned d = 0; d < 4; ++d, x /= 10) {
            if (x % 10 == 6) {
                firstSix[value] = d;
                break;
            }
        }
    }
    std::array<Integer, stepCount + 1> powers;
    powers[0] = 1;
    for (unsigned i = 1; i <= stepCount; ++i) powers[i] = 3 * powers[i - 1];

    #pragma omp parallel for schedule(dynamic) num_threads(3)
    for (int i = 0; i < static_cast<int>(blocks.size()); ++i) {
        auto [first, last, limbs] = blocks[i];
        unsigned deepest = 0, witness = first, missing = 0, checked = 0;
        for (unsigned start = first; start <= last; start += stepCount) {
            for (unsigned d = 0; d < stepCount && start + d <= last; ++d) {
                Integer carry = 0;
                unsigned position = 8 * limbCount;
                for (unsigned j = 0; j < limbCount; ++j) {
                    Integer value = limbs[j] * powers[d] + carry;
                    unsigned word = value % radix;
                    carry = value / radix;
                    unsigned low = firstSix[word % 10000];
                    unsigned high = firstSix[word / 10000];
                    if (low < 4 || high < 4) {
                        position = 8 * j + (low < 4 ? low : 4 + high);
                        break;
                    }
                }
                if (position == 8 * limbCount) ++missing;
                if (position > deepest) {
                    deepest = position;
                    witness = start + d;
                }
                ++checked;
            }
            // Advance the common residue through 16 exponents, retaining its low 240 digits.
            Integer carry = 0;
            for (auto& limb : limbs) {
                Integer value = limb * powers[stepCount] + carry;
                limb = value % radix;
                carry = value / radix;
            }
        }
        #pragma omp critical
        std::cout << first << ' ' << last << ' ' << checked << ' ' << missing
                  << ' ' << deepest << ' ' << witness << std::endl;
    }
}
