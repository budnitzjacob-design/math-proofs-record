// Exhaustive search for seven-element subsets of a cyclic group.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

constexpr int size = 7;
constexpr int threshold = size * (size - 1);

class Search {
    int modulus;
    std::vector<std::array<int, size>> products;
    std::vector<std::vector<int>> weights;
    std::array<int, size> chosen{};
    std::array<int, size> used_products{};
    int maximum_weight = 0;
    bool prune;
    std::uint64_t nodes = 0, pruned = 0, tested = 0;

    bool order_exists(int exponent, unsigned used_entries) {
        if (exponent == size) return true;
        for (int slot = 0; slot < size; ++slot) {
            const unsigned bit = 1U << slot;
            if (used_entries & bit) continue;
            const int product = products[chosen[slot]][exponent];
            const auto end = used_products.begin() + exponent;
            if (std::find(used_products.begin(), end, product) != end) continue;
            used_products[exponent] = product;
            if (order_exists(exponent + 1, used_entries | bit)) return true;
        }
        return false;
    }

    bool can_reach_threshold(const std::vector<int>& candidates, int start,
                             int depth, int internal_weight) const {
        const int remaining = size - depth;
        if (remaining == 0) return internal_weight >= threshold;
        if (internal_weight + maximum_weight *
                (depth * remaining + remaining * (remaining - 1) / 2) < threshold)
            return false;
        std::array<int, size> best{};
        for (int j = start; j < static_cast<int>(candidates.size()); ++j) {
            int score = 0;
            for (int i = 0; i < depth; ++i) score += weights[chosen[i]][candidates[j]];
            // Retain the largest 'remaining' scores in decreasing order.
            for (int k = 0; k < remaining && score > 0; ++k)
                if (score > best[k]) std::swap(score, best[k]);
        }
        return internal_weight + std::accumulate(best.begin(), best.end(), 0)
            + maximum_weight * remaining * (remaining - 1) / 2 >= threshold;
    }

    bool find(const std::vector<int>& candidates, int start, int depth, int weight) {
        ++nodes;
        if (static_cast<int>(candidates.size()) - start < size - depth) return false;
        if (prune && !can_reach_threshold(candidates, start, depth, weight)) {
            ++pruned;
            return false;
        }
        if (depth == size) {
            ++tested;
            return !order_exists(0, 0);
        }
        const int last = static_cast<int>(candidates.size()) - (size - depth);
        for (int index = start; index <= last; ++index) {
            const int next = candidates[index];
            int new_weight = weight;
            for (int i = 0; i < depth; ++i) new_weight += weights[chosen[i]][next];
            chosen[depth] = next;
            if (find(candidates, index + 1, depth + 1, new_weight)) return true;
        }
        return false;
    }

public:
    Search(int modulus, bool prune)
        : modulus(modulus), products(modulus), weights(modulus, std::vector<int>(modulus)),
          prune(prune) {
        for (int a = 0; a < modulus; ++a)
            for (int r = 0; r < size; ++r) products[a][r] = a * (r + 1) % modulus;
        for (int a = 0; a < modulus; ++a)
            for (int b = a + 1; b < modulus; ++b) {
                int count = 0;
                for (int r = 0; r < size; ++r)
                    for (int s = 0; s < size; ++s)
                        if (r != s && products[a][r] == products[b][s]) ++count;
                weights[a][b] = weights[b][a] = count;
                maximum_weight = std::max(maximum_weight, count);
            }
    }

    void run() {
        std::vector<int> other_entries, nonunits;
        for (int a = 0; a < modulus; ++a) {
            if (a != 1) other_entries.push_back(a);
            if (std::gcd(a, modulus) != 1) nonunits.push_back(a);
        }
        // Multiplication by the inverse of a unit carries that unit to 1.
        chosen[0] = 1;
        const bool witness = find(other_entries, 0, 1, 0) || find(nonunits, 0, 0, 0);
        std::cout << "{\"modulus\":" << modulus << ",\"nodes\":" << nodes
                  << ",\"pruned\":" << pruned << ",\"assignments_tested\":" << tested
                  << ",\"witness\":";
        if (witness) {
            std::cout << '[';
            for (int i = 0; i < size; ++i) std::cout << (i ? "," : "") << chosen[i];
            std::cout << ']';
        } else {
            std::cout << "null";
        }
        std::cout << "}\n";
    }
};

int main(int argc, char** argv) {
    if (argc != 2 && argc != 3) return 2;
    const int modulus = std::stoi(argv[1]);
    // The only primes through 8 are 2, 3, 5 and 7.
    if (modulus < 11 || modulus > 1000 || std::gcd(modulus, 210) != 1) return 2;
    Search(modulus, argc == 2).run();
}
