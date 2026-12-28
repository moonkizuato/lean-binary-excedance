#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <vector>
// All coordinates are reduced modulo M. A triple product of differences
// is bounded by M^3, so 6 M^3 + 3 fits in int64_t even for M = 1,100,000.
void require(bool ok) {
  if (!ok)
    std::abort();
}
using I = std::int64_t;
using U = std::uint64_t;
using V = std::vector<I>;
struct Word {
  std::uint16_t g[3] = {}, h = 0;
  U key() const {
    return U(g[0]) + (U(g[1]) << 16) + (U(g[2]) << 32) + (U(h) << 48);
  }
  int high(int H) const {
    int n = 0;
    for (int j = 0; j < h; j++)
      n += g[j] >= H;
    return n;
  }
  void print() const {
    printf(" %u", unsigned(h));
    for (int j = 0; j < h; j++)
      printf(",%u", unsigned(g[j]));
  }
};
struct Point {
  I x = 0, y = 0, z = 0;
};
Point cross(Point a, Point b, Point c) {
  I x = b.x - a.x, y = b.y - a.y, z = b.z - a.z, r = c.x - a.x, s = c.y - a.y,
    t = c.z - a.z;
  return {y * t - z * s, z * r - x * t, x * s - y * r};
}
I dot(Point a, Point b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
I det(Point a, Point b, Point c, Point d) {
  Point n = cross(a, b, c);
  return dot(n, d) - dot(n, a);
}
struct Family {
  Word w[4];
  int sign = 0;
  void print() const {
    printf("%d", sign);
    for (auto a : w)
      a.print();
    puts("");
  }
};
using Pool = std::vector<Family>;
struct Mod {
  I m;
  V p2, p3, p4;
  Mod(I m, int H, int L) : m(m) {
    require(m >= 2 && m <= 1100000);
    int n = H + L;
    for (int b : {2, 3, 4}) {
      auto &v = (b == 2 ? p2 : b == 3 ? p3 : p4);
      v.push_back(1);
      for (int j = 1; j <= n; j++)
        v.push_back(v.back() * b % m);
      require(v[n] == v[H]);
    }
  }
  Point map(Word w) const {
    Point u{};
    for (int i = 0; i < w.h; i++) {
      int a = w.g[i];
      u = {(2 * u.x + 1) * p2[a] % m, (3 * u.y + u.x) * p3[a] % m,
           (4 * u.z + u.y) * p4[a] % m};
    }
    return u;
  }
  bool accepts(const Family &f) const {
    return (det(map(f.w[0]), map(f.w[1]), map(f.w[2]), map(f.w[3])) - f.sign) %
               m ==
           0;
  }
};
struct Lift {
  Point p;
  Word w;
};
using List = std::vector<Lift>;
// A gap below h is fixed. Otherwise all its representatives are
// r, r+l, ... below H+L. Those below H become isolated.
void children(List &out, Word a, int j, int h, int l, int H, int L,
              const Mod &M) {
  if (j == a.h) {
    out.push_back({M.map(a), a});
    return;
  }
  if (a.g[j] < h)
    return children(out, a, j + 1, h, l, H, L, M);
  for (int i = a.g[j]; i < H + L; i += l) {
    a.g[j] = i;
    children(out, a, j + 1, h, l, H, L, M);
  }
}
// Modulo 2 every gap is either zero or positive. A repeated reduced
// word forces identical rows, so only increasing 4-subsets are needed.
Pool seed() {
  std::vector<Word> words;
  for (int h = 0; h <= 3; h++)
    for (int b = 0; b < (1 << h); b++) {
      Word w;
      w.h = h;
      for (int i = 0; i < h; i++)
        w.g[i] = (b >> i) & 1;
      words.push_back(w);
    }
  Pool out;
  Mod M(2, 1, 1);
  for (int i = 0; i < 15; i++)
    for (int j = i + 1; j < 15; j++)
      for (int k = j + 1; k < 15; k++)
        for (int l = k + 1; l < 15; l++) {
          Family f = {{words[i], words[j], words[k], words[l]}, 1};
          if (M.accepts(f))
            out.push_back(f);
        }
  return out;
}
void stats(const Pool &v, int H, int L) {
  U dims[13] = {};
  for (auto &f : v) {
    int n = 0;
    for (auto w : f.w)
      n += w.high(H);
    ++dims[n];
  }
  fprintf(stderr, "(H=%d L=%d) retained=%zu dims:", H, L, v.size());
  for (int i = 0; i <= 12; i++)
    if (dims[i])
      fprintf(stderr, " %d:%llu", i, (unsigned long long)dims[i]);
  fprintf(stderr, "\n");
  fflush(stderr);
}
template <int M>
Pool step(const Pool &in, int h, int l, int H, int L,
          std::vector<I> mods = {}) {
  require(h <= H && L % l == 0 && H + L <= 65535);
  Mod first(M, H, L);
  std::vector<Mod> others;
  for (I m : mods)
    others.emplace_back(m, H, L);
  std::unordered_map<U, List> lookup;
  U tested = 0;
  Pool result;
  for (const auto &f : in) {
    const List *row[4];
    for (int i = 0; i < 4; i++) {
      Word w = f.w[i];
      auto &list = lookup[w.key()];
      if (list.empty())
        children(list, w, 0, h, l, H, L, first);
      row[i] = &list;
    }
    // Put the longest list last. Account for each transposition in the
    // working sign and restore the original row order before output.
    int perm[4] = {0, 1, 2, 3}, sign = f.sign;
    for (int i = 0; i < 3; i++)
      for (int j = i + 1; j < 4; j++)
        if (row[perm[i]]->size() > row[perm[j]]->size()) {
          std::swap(perm[i], perm[j]);
          sign = -sign;
        }
    tested += row[0]->size() * row[1]->size() * row[2]->size() * row[3]->size();
    for (auto &a : *row[perm[0]])
      for (auto &b : *row[perm[1]])
        for (auto &c : *row[perm[2]]) {
          Point v = cross(a.p, b.p, c.p);
          I base = dot(a.p, v) + sign;
          for (auto &d : *row[perm[3]]) {
            I diff = dot(v, d.p) - base;
            // Only at period l=1 are the two signs still indistinguishable.
            bool flip = (l == 1 && (diff + 2 * sign) % M == 0);
            if (diff % M != 0 && !flip)
              continue;
            Family g;
            g.w[perm[0]] = a.w;
            g.w[perm[1]] = b.w;
            g.w[perm[2]] = c.w;
            g.w[perm[3]] = d.w;
            g.sign = flip ? -f.sign : f.sign;
            bool ok = true;
            for (auto &t : others)
              if (!t.accepts(g)) {
                ok = false;
                break;
              }
            if (ok)
              result.push_back(g);
          }
        }
  }
  fprintf(stderr, "tested=%llu ", (unsigned long long)tested);
  stats(result, H, L);
  return result;
}
// Each next period is a multiple of the preceding one. Tests from previous
// lines remain valid, so the moduli need not be multiplied together.
int main() {
  Pool v = seed();
  stats(v, 1, 1);
  v = step<24>(v, 1, 1, 3, 2);
  v = step<240>(v, 3, 2, 4, 4);
  v = step<65520>(v, 4, 4, 4, 12);
  v = step<51319>(v, 4, 12, 4, 36, {27});
  v = step<951473>(v, 4, 36, 6, 144, {64});
  v = step<193>(v, 6, 144, 7, 288, {128});
  v = step<852841>(v, 7, 288, 7, 1440, {25, 181, 241});
  v = step<47197>(v, 7, 1440, 7, 4320, {81, 271, 541, 2161, 8641, 15121});
  v = step<1153>(v, 7, 4320, 8, 8640, {3457, 256});
  v = step<331777>(v, 8, 8640, 8, 25920,
                   {243, 163, 811, 1297, 1621, 2593, 3889, 6481, 10369});
  v = step<641>(v, 8, 25920, 9, 51840, {512, 769});
  require(v.size() == 209);
  for (const auto &f : v)
    f.print();
}
