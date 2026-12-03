// C++20. Compute sharp uniform minimum summands on dyadic target intervals.
#include <bit>
#include <cstdint>
#include <iostream>
#include <optional>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;

// Ascending p(n)+2 at positive indices, computed with Euler's recurrence.
std::vector<Word> partition_weights(Word limit) {
    std::vector<std::int64_t> partitions{1};
    std::vector<Word> weights;
    for (int n = 1; ; ++n) {
        std::int64_t value = 0;
        for (int k = 1; k * (3*k - 1) / 2 <= n; ++k) {
            int first = k * (3*k - 1) / 2;
            int second = first + k;
            int sign = k % 2 ? 1 : -1;
            value += sign * partitions[n - first];
            if (second <= n) value += sign * partitions[n - second];
        }
        if (value <= 0) throw std::runtime_error("invalid partition value");
        Word weight = static_cast<Word>(value) + 2;
        if (weight > limit) return weights;
        partitions.push_back(value);
        weights.push_back(weight);
    }
}

class SubsetSums {
    Word upper;
    std::vector<Word> bits;

public:
    explicit SubsetSums(Word limit) : upper(limit), bits(limit / 64 + 1, 0) {
        bits.front() = 1;
    }

    void add(Word weight) {
        auto words = weight / 64;
        auto offset = weight % 64;
        // Descending order reads each source before it is updated.
        for (auto dest = bits.size(); dest-- > words;) {
            auto src = dest - words;
            Word shifted = bits[src] << offset;
            if (offset && src) shifted |= bits[src - 1] >> (64 - offset);
            bits[dest] |= shifted;
        }
    }

    std::optional<Word> first_gap(Word lower) const {
        for (auto pos = lower / 64; pos < bits.size(); ++pos) {
            Word missing = ~bits[pos];
            if (pos == lower / 64) missing &= (~Word{0}) << (lower % 64);
            if (missing) {
                Word gap = 64 * pos + std::countr_zero(missing);
                if (gap <= upper) return gap;
            }
        }
        return std::nullopt;
    }
};

void certify(int exponent) {
    Word upper = Word{1} << exponent;
    Word lower = upper / 2;
    auto weights = partition_weights(upper);
    auto first = weights.size();
    Word witness = lower;
    {
        SubsetSums sums(upper);
        while (auto gap = sums.first_gap(lower)) {
            if (first == 0) throw std::runtime_error("no covering suffix");
            witness = *gap;
            sums.add(weights[--first]);
        }
    }
    // Fix the optimal lower cutoff and minimize the upper cutoff independently.
    SubsetSums sums(upper);
    auto stop = first;
    while (sums.first_gap(lower)) {
        if (stop == weights.size()) throw std::runtime_error("inconsistent coverage");
        for (auto j = first; j < stop; ++j) {
            if (weights[stop] % weights[j] == 0)
                throw std::runtime_error("divisibility conflict in covering band");
        }
        sums.add(weights[stop++]);
    }
    std::cout << exponent << ' ' << first + 1 << ' ' << stop << ' '
              << weights[first] << ' ' << weights[stop - 1] << ' ' << witness << '\n';
}

int main() {
    std::cout << "e first_index last_index minimum maximum missed_without_minimum\n";
    for (int e = 18; e <= 32; ++e) certify(e);
}
