// Ascending word construction in the last three *descending* B columns.
// C++17. No input files. Arithmetic in a stage uses unsigned 32-bit
// residues, with 64-bit temporaries for large products.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

namespace {
using u32 = std::uint32_t;
using u64 = std::uint64_t;
#ifndef HEIGHT
#define HEIGHT 7
#endif
constexpr int H = HEIGHT;
static_assert(H == 6 || H == 7);
using Gap = std::array<std::uint16_t, H>;
using Triple = std::array<Gap, 3>;
struct Step {
  int period, cutoff;
  u32 first, second;
};
constexpr Step stages[] = {{1, 1, 2, 1},
                           {2, 1, 6, 1},
                           {4, 1, 30, 1},
                           {4, 4, 48, 1},
                           {12, 4, 819, 1},
                           {60, 4, 11 * 31 * 61, 25},
                           {180, 4, 27 * 19 * 37, 181},
                           {360, 4, 41 * 73, 1},
                           {720, 4, 17 * 241, 1},
                           {2160, 4, 109 * 271, 433 * 541},
                           {2160, 5, 32 * 81, 1}};
constexpr int N = sizeof(stages) / sizeof(Step);
void require(bool b, const char *s) {
  if (!b)
    throw std::runtime_error(s);
}

struct Powers {
  std::array<std::vector<u32>, H + 2> a;
  void set(int p, int c, u32 q) {
    if (q == 1)
      return;
    for (int k = 0; k <= H + 1; ++k) {
      auto &v = a[k];
      v.resize(p + c + 1);
      v[0] = 1;
      for (int i = 1; i <= p + c; ++i)
        v[i] = u64(v[i - 1]) * k % q;
      require(v[p + c] == v[c], "period failure");
    }
  }
};
Powers primary[N], secondary[N];
void prepare() {
  int p = 1, c = 0;
  for (int i = 0; i < N; ++i) {
    auto s = stages[i];
    require(s.period % p == 0 && s.cutoff >= c && s.period + s.cutoff < 65535,
            "stage order");
    require(1 < s.first && s.first <= 30000 && 0 < s.second &&
                s.second <= 1000000,
            "factor bound");
    p = s.period;
    c = s.cutoff;
    primary[i].set(p, c, s.first);
    secondary[i].set(p, c, s.second);
  }
}
struct V {
  u32 a, b, c;
};
// A lighter row starts at ambient weight one with the empty word.
template <u32 Q> V project(const Gap &g, const Powers &powers, bool low) {
  static_assert(Q > 0 && Q <= 1000000);
  auto &w = powers.a;
  u32 a = low ? 0 : 1, b = low ? 1 : 0, c = 0;
  for (int k = low ? 2 : 1; k <= H; ++k) {
    int m = g[k - 1];
    c = u64(c + (k - 1) * b) * w[k - 1][m] % Q;
    b = u64(b + k * a) * w[k][m] % Q;
    a = u64(a) * w[k + 1][m] % Q;
  }
  return {a, b, c};
}
template <u32 M> bool extra(const Triple &t, bool low, int stage) {
  if constexpr (M == 1)
    return true;
  const auto &w = secondary[stage];
  V x = project<M>(t[0], w, low), y = project<M>(t[1], w, false),
    z = project<M>(t[2], w, false);
  using I = std::int64_t;
  I d = x.a * (I(y.b) * z.c - I(y.c) * z.b) +
        x.b * (I(y.c) * z.a - I(y.a) * z.c) +
        x.c * (I(y.a) * z.b - I(y.b) * z.a);
  return (d - 1) % M == 0;
}
struct Lifts {
  std::vector<Gap> g;
  std::vector<u32> a, b, c;
  template <int I> void fill(Gap state, bool low) {
    constexpr int p = I ? stages[I - 1].period : 1,
                  cut = I ? stages[I - 1].cutoff : 0;
    constexpr int limit = stages[I].period + stages[I].cutoff;
    constexpr u32 Q = stages[I].first;
    g.clear();
    a.clear();
    b.clear();
    c.clear();
    Gap start = state;
    // Mixed-radix counter over all unfixed positions of the parent.
    int j;
    do {
      bool ok = true;
      if constexpr (I == 0) {
        int k = 1;
        while (k <= H && !state[k - 1])
          ++k;
        // The first zero forces k | 2 for the low row and k+1 | 6 otherwise.
        if (k <= H)
          ok = low ? (2 % k == 0) : (6 % (k + 1) == 0);
      }
      if (ok) {
        const V row = project<Q>(state, primary[I], low);
        g.push_back(state);
        a.push_back(row.a);
        b.push_back(row.b);
        c.push_back(row.c);
      }
      for (j = H - 1; j >= (low ? 1 : 0); --j) {
        if (state[j] < cut)
          continue;
        if (state[j] + p < limit) {
          state[j] += p;
          break;
        }
        state[j] = start[j];
      }
    } while (j >= (low ? 1 : 0));
    while (a.size() % 8) {
      a.push_back(0);
      b.push_back(0);
      c.push_back(0);
    }
  }
};

struct Stats {
  u64 visits = 0, kept = 0, sum = 0;
  void accept(const Triple &t) {
    ++kept;
    u64 z = 1;
    for (auto &g : t)
      for (auto x : g)
        z = z * 4099 + x + 1;
    sum += z;
  }
  void add(const Stats &s) {
    visits += s.visits;
    kept += s.kept;
    sum += s.sum;
  }
};

template <u32 Q> unsigned matches(const Lifts &z, int k, u32 u, u32 v, u32 w) {
  static_assert(3ull * Q * Q + Q < 0x100000000ull);
  unsigned flags = 0;
  for (int r = 0; r < 8; r++)
    flags |=
        unsigned((u * z.a[k + r] + v * z.b[k + r] + w * z.c[k + r]) % Q == 1)
        << r;
  return flags;
}

struct Solver {
  std::array<std::array<Lifts, 3>, N> buffer;
  std::array<Stats, N> totals{};
  std::vector<Triple> tasks, finalists;
  template <int I> void refine(const Triple &t, bool low) {
    constexpr u32 q = stages[I].first;
    constexpr u32 r = stages[I].second;
    auto &rows = buffer[I];
    auto &s = totals[I];
    int k = 0;
    for (int i = 0; i < 3; ++i) {
      rows[i].fill<I>(t[i], low && i == 0);
      if (rows[i].g.size() > rows[k].g.size())
        k = i;
    }
    // Put the largest list in the inner loop, preserving cyclic order.
    int a = (k + 1) % 3, b = (k + 2) % 3;
    auto &x = rows[a], &y = rows[b], &z = rows[k];
    s.visits += u64(x.g.size()) * y.g.size() * z.g.size();
    for (std::size_t i = 0; i < x.g.size(); ++i)
      for (std::size_t j = 0; j < y.g.size(); ++j) {
        u32 u = (q * q + x.b[i] * y.c[j] - x.c[i] * y.b[j]) % q;
        u32 v = (q * q + x.c[i] * y.a[j] - x.a[i] * y.c[j]) % q;
        u32 w = (q * q + x.a[i] * y.b[j] - x.b[i] * y.a[j]) % q;
        for (std::size_t p = 0; p < z.g.size(); p += 8) {
          unsigned mask = matches<q>(z, int(p), u, v, w);
          while (mask) {
            int j0 = 0;
            while (!(mask & (1u << j0)))
              ++j0;
            mask &= mask - 1;
            require(p + j0 < z.g.size(), "padding hit");
            Triple h;
            h[a] = x.g[i];
            h[b] = y.g[j];
            h[k] = z.g[p + j0];
            if constexpr (I == 0) {
              if (!h[0].back() && (!low || (!h[1].back() && !h[2].back())))
                continue;
            }
            if (!extra<r>(h, low, I))
              continue;
            s.accept(h);
            if constexpr (I == N - 2)
              finalists.push_back(h);
            if constexpr (I == 2)
              tasks.push_back(h);
            else if constexpr (I + 1 < N)
              refine<I + 1>(h, low);
          }
        }
      }
  }
};
void run(bool low, int threads) {
  Solver root;
  root.refine<0>(Triple{}, low);
  std::vector<Solver> parts(threads);
  std::atomic<std::size_t> head{0};
  auto work = [&](int i) {
    for (;;) {
      const auto n = head.fetch_add(1);
      if (n >= root.tasks.size())
        break;
      parts[i].refine<3>(root.tasks[n], low);
    }
  };
  std::vector<std::thread> jobs;
  for (int i = 0; i < threads; ++i)
    jobs.emplace_back(work, i);
  for (auto &job : jobs)
    job.join();
  for (auto &part : parts) {
    for (int i = 0; i < N; ++i)
      root.totals[i].add(part.totals[i]);
    root.finalists.insert(root.finalists.end(), part.finalists.begin(),
                          part.finalists.end());
  }
  const char *kind = low ? "mixed" : "equal";
  for (int i = 0; i < N; ++i) {
    const auto s = stages[i];
    const auto t = root.totals[i];
    std::cout << kind << ',' << i + 1 << ',' << s.period << ',' << s.cutoff
              << ',' << u64(s.first) * s.second << ',' << t.visits << ','
              << t.kept << ',' << t.sum << '\n';
  }
  std::sort(root.finalists.begin(), root.finalists.end());
  for (auto &t : root.finalists) {
    std::cout << "class," << kind;
    for (auto &g : t)
      for (auto x : g)
        std::cout << ',' << x;
    std::cout << '\n';
  }
  require(!root.totals.back().kept, "unresolved classes");
}
} // namespace
int main(int argc, char **argv) {
  if (argc > 2)
    return 2;
  const int n = argc == 2 ? std::stoi(argv[1]) : 1;
  if (n < 1 || n > 16)
    return 2;
  prepare();
  std::cout << "shape,step,period,cutoff,modulus,visited,retained,checksum\n";
  run(true, n);
  run(false, n);
}
