// Exact strip search for the six-weight repair in desk note 1116773.
// Build with c++ -O3 -std=c++17 check_repair_strips.cpp -o /tmp/a41-strips.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <utility>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using List = std::vector<U>;
constexpr U width = 32768;

// Count partitions by allowed parts, saturating beyond the last usable weight.
List weights_to(U cap) {
    for (int n = 128; ; n *= 2) {
        List p(n + 1);
        p[0] = 1;
        for (int part = 1; part <= n; ++part)
            for (int k = part; k <= n; ++k)
                p[k] = std::min(cap, p[k] + p[k - part]);
        if (p.back() < cap) continue;
        for (auto &v : p) v += 2;
        return p;
    }
}

bool compatible(U w, const List &pool) {
    return std::all_of(pool.begin(), pool.end(), [w](U a) { return w % a && a % w; });
}

// Produce a sorted table, skipping sums above the highest target. For the
// largest weights grow the table only while this fits the chosen entry budget.
List append_sorted(const List &sums, U w, std::size_t count) {
    List next;
    next.reserve(sums.size() + count);
    std::size_t a = 0, b = 0;
    while (a < sums.size() || b < count) {
        if (b == count || (a < sums.size() && sums[a] <= sums[b] + w))
            next.push_back(sums[a++]);
        else
            next.push_back(sums[b++] + w);
    }
    return next;
}

class Search {
    List left{0}, right{0}, middle, prefix{0};
    U low, high;
    std::vector<unsigned char> hit;

    void mark_pairs(U offset) {
        if (offset > high) return;
        U lo = low > offset ? low - offset : 0, hi = high - offset;
        auto it = std::lower_bound(left.begin(), left.end(), lo > right.back() ? lo - right.back() : 0);
        auto end = std::upper_bound(it, left.end(), hi);
        auto first = right.end(), past = right.end();
        for (; it != end; ++it) {
            while (first != right.begin() && *(first - 1) + *it >= lo) --first;
            while (past != right.begin() && *(past - 1) + *it > hi) --past;
            for (auto b = first; b != past; ++b) hit[*it + *b + offset - low] = 1;
        }
    }
    void visit(std::size_t count, U s) {
        if (s > high || s + prefix[count] + left.back() + right.back() < low) return;
        if (!count) { mark_pairs(s); return; }
        visit(count - 1, s);
        visit(count - 1, s + middle[count - 1]);
    }
public:
    Search(const List &pool, U low, U high) : low(low), high(high), hit(high - low + 1) {
        constexpr std::size_t budget = 1u << 22;
        std::size_t a = 0, b = pool.size();
        // Use each of the smallest and largest weights once; any overflow
        // from the table budgets goes into the explicitly traversed middle.
        while (a < b) {
            U w = pool[b - 1];
            auto count = std::upper_bound(right.begin(), right.end(), high - w) - right.begin();
            if (right.size() + count > budget) break;
            right = append_sorted(right, w, count);
            --b;
        }
        while (a < b) {
            U w = pool[a];
            auto count = std::upper_bound(left.begin(), left.end(), high - w) - left.begin();
            if (left.size() + count > budget) break;
            left = append_sorted(left, w, count);
            ++a;
        }
        middle.assign(pool.begin() + a, pool.begin() + b);
        for (U w : middle) prefix.push_back(prefix.back() + w);
    }
    std::vector<unsigned char> run() { visit(middle.size(), 0); return std::move(hit); }
};

void shift(std::vector<unsigned char> &hit, U w) {
    for (std::size_t i = hit.size(); i-- > w;) hit[i] |= hit[i-w];
}

void test(unsigned e) {
    // This range keeps all intermediate sums inside uint64_t. Only strips
    // are tested. Every local weight in this range is at most the strip start.
    if (e < 33 || e > 56) throw std::invalid_argument("use 33 through 56");
    U x = U(1) << e, u = (x + 17*e - 1) / (17*e);
    U cap = std::min(512*u, 2*x), high = x + width - 1;
    auto w = weights_to(cap);
    List seed(w.begin()+4, w.begin()+13), frozen = seed, local, extra;
    for (std::size_t k = 13; k < w.size() && w[k] <= cap; ++k) {
        if (w[k] >= u && compatible(w[k], frozen)) {
            frozen.push_back(w[k]); local.push_back(w[k]);
        }
    }
    for (std::size_t k = 13; k < w.size() && w[k] < u && extra.size() < 6; ++k) {
        if (compatible(w[k], frozen)) { frozen.push_back(w[k]); extra.push_back(w[k]); }
    }
    U correction = 0;
    for (U a : seed) correction += a;
    for (U a : extra) correction += a;
    auto hit = Search(local, x - correction, high).run();
    for (U a : seed) shift(hit,a);
    auto missed = [&]() {return std::count(hit.begin()+correction, hit.end(), 0);};
    std::cout << e << " local=" << local.size() << " missing=" << missed();
    for (U a : extra) { shift(hit,a); std::cout << ',' << missed(); }
    U len = 0, best = 0, start = 0;
    for (U i = 0; i < width; ++i) {
        len = hit[correction+i] ? 0 : len+1;
        if (len > best) { best = len; start = x+i-len+1; }
    }
    std::cout << " longest=" << best << " first=" << start << '\n' << std::flush;
}

int main(int argc, char **argv) {
    if (argc == 1) { std::cerr << "usage: a41-strips exponent [...]\n"; return 1; }
    for (int j = 1; j < argc; ++j) test(std::stoul(argv[j]));
}
