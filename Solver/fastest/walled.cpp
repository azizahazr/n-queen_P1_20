#include <algorithm>
#include <cstdint>
#include "nqueens.h"
namespace {
using M32 = uint32_t; using U64 = uint64_t; using SolList = std::vector<std::vector<std::pair<int, int>>>;
void flushSol(SolList& res, int n, int target, uint16_t (*sol)[12], int& cnt) {
  res.reserve(res.size() + cnt);
  for (int i = 0; i < cnt; ++i) { auto& b = res.emplace_back(); b.reserve(target); for (int r = 0; r < n; ++r) for (M32 m = sol[i][r]; m; m &= m - 1) b.emplace_back(r, __builtin_ctz(m)); }
  cnt = 0;
}
SolList solveNoWalls(int n) {
  U64 buf[7200]; size_t cnt = 0; M32 full = (1u << n) - 1u;
  auto dfs = [&](auto& self, int r, M32 col, M32 dl, M32 dr, U64 p) -> void {
    M32 av = full & ~(col | dl | dr);
    if (r == n - 2) {
      M32 rem = full ^ col, fin = rem & ~((dl >> 1) | (dr << 1)); if ((rem & (rem << 1)) || !fin) return;
      if (fin != rem) av &= rem ^ fin;
      while (av) { M32 q = av & -av; av ^= q; buf[cnt++] = p | (U64(__builtin_ctz(q)) << (4 * r)) | (U64(__builtin_ctz(rem ^ q)) << (4 * (r + 1))); }
      return;
    }
    while (av) { M32 q = av & -av; av ^= q; self(self, r + 1, col | q, (dl | q) >> 1, (dr | q) << 1, p | (U64(__builtin_ctz(q)) << (4 * r))); }
  };
  int half = n >> 1; for (int c = 0; c < half; ++c) { M32 q = 1u << c; dfs(dfs, 1, q, q >> 1, q << 1, U64(c)); }
  if (n & 1) { M32 m = 1u << half; for (M32 a1 = ((1u << half) - 1u) & ~(m >> 1); a1; ) { M32 q = a1 & -a1; a1 ^= q; dfs(dfs, 2, m | q, ((m >> 1) | q) >> 1, ((m << 1) | q) << 1, U64(half) | (U64(__builtin_ctz(q)) << 4)); } }
  SolList res; res.reserve(cnt * 2);
  for (size_t i = 0; i < cnt; ++i) { U64 p = buf[i]; auto& a = res.emplace_back(n); auto& b = res.emplace_back(n); for (int r = 0; r < n; ++r, p >>= 4) { int c = int(p & 15); a[r] = {r, c}; b[r] = {r, n - 1 - c}; } }
  return res;
}
struct SingleWall {
  int n, target = 0, pSuf = 0, solCnt = 0; bool rev = false, tr = false;
  uint16_t fm[12]{}, qr[12]{}, seg[12][2]{}, sol[16384][12]; uint8_t sc[12]{}, rC[13]{}, cC[13]{}; SolList res;
  SingleWall(int sz, const std::vector<std::string>& g, bool sw) : n(sz), tr(sw) {
    for (int r = 0; r < n; ++r) for (int c = 0; c < n; ++c) {
      if ((tr ? g[c][r] : g[r][c]) == 'W') continue;
      if (c == 0 || !(fm[r] & (1u << (c - 1)))) ++sc[r];
      fm[r] |= 1u << c; seg[r][sc[r] - 1] |= 1u << c;
    }
    uint16_t full = (1u << n) - 1u; int pre = 0, suf = 0;
    while (pre < n && fm[pre] == full) { ++pre; } while (suf < n && fm[n - 1 - suf] == full) { ++suf; }
    if ((rev = pre > suf)) for (int i = 0; i < n / 2; ++i) { int j = n - 1 - i; std::swap(fm[i], fm[j]); std::swap(sc[i], sc[j]); std::swap(seg[i][0], seg[j][0]); std::swap(seg[i][1], seg[j][1]); }
    pSuf = n; while (pSuf > 0 && fm[pSuf - 1] == full) --pSuf;
    uint16_t below = 0; for (int r = n - 1; r >= 0; --r) { rC[r] = rC[r + 1] + sc[r]; cC[r] = cC[r + 1] + __builtin_popcount(fm[r] & ~below); below = fm[r]; }
  }
  void rec() {
    if (solCnt == 16384) flushSol(res, n, target, sol, solCnt);
    auto* d = sol[solCnt++]; for (int r = 0; r < n; ++r) d[r] = 0;
    for (int r = 0; r < n; ++r) { int y = rev ? n - 1 - r : r; if (tr) for (M32 b = qr[r]; b; b &= b - 1) d[__builtin_ctz(b)] |= 1u << y; else d[y] = qr[r]; }
  }
  void plain(int r, M32 col, M32 dl, M32 dr) {
    M32 av = fm[r] & ~(col | dl | dr);
    if (r == n - 1) { while (av) { M32 b = av & -av; av ^= b; qr[r] = b; rec(); } return; }
    while (av) { M32 b = av & -av; av ^= b; qr[r] = b; plain(r + 1, col | b, (dl | b) >> 1, (dr | b) << 1); }
  }
  void ch(int r, int s, M32 av, M32 pl, M32 col, M32 dl, M32 dr, int sk) {
    if (s == sc[r]) { qr[r] = pl; dfs(r + 1, col | pl, (dl | pl) >> 1, (dr | pl) << 1, sk); return; }
    for (M32 b = av & seg[r][s]; b; ) { M32 q = b & -b; b ^= q; ch(r, s + 1, av, pl | q, col, dl, dr, sk); }
    if (sk > 0) ch(r, s + 1, av, pl, col, dl, dr, sk - 1);
  }
  void dfs(int r, M32 col, M32 dl, M32 dr, int sk) {
    if (r == n) { if (!sk) rec(); return; }
    if (!sk && r >= pSuf) { plain(r, col, dl, dr); return; }
    col &= fm[r]; dl &= fm[r]; dr &= fm[r]; if (rC[r] - sk > cC[r] - __builtin_popcount(col)) return;
    M32 av = fm[r] & ~(col | dl | dr); int forced = 0;
    for (int s = 0; s < sc[r]; ++s) if (!(av & seg[r][s])) ++forced;
    if (forced <= sk) ch(r, 0, av, 0, col, dl, dr, sk);
  }
  SolList run() {
    for (target = std::min(rC[0], cC[0]); target >= 0; --target) { dfs(0, 0, 0, 0, rC[0] - target); if (solCnt || !res.empty()) break; }
    flushSol(res, n, target, sol, solCnt); return std::move(res);
  }
};
template <int W> struct SwarWalled {
  static constexpr int B = W * 64; struct Bits { U64 w[W]; };
  int n, target = 0, opp = 0, nR = 0, solCnt = 0;
  uint8_t cy[B], cx[B], cr[B], fst[72]; U64 rm[B]; Bits atk[B], all{}, st{}, en{}; uint16_t pl[12]{}, sol[16384][12]; SolList res;
  SwarWalled(int sz, bool tr, const std::vector<std::string>& g) : n(sz) {
    int idx[12][12], pos = 0;
    for (int ln = 0; ln < n; ++ln) for (int c = 0; c < n; ) {
      int s = c; while (c < n && (tr ? g[c][ln] : g[ln][c]) == '.') ++c;
      int len = c - s; if (!len) { ++c; continue; }
      if (pos % 64 + len > 64) pos += 64 - pos % 64;
      fst[nR++] = uint8_t(pos); st.w[pos >> 6] |= U64{1} << (pos & 63); en.w[(pos + len - 1) >> 6] |= U64{1} << ((pos + len - 1) & 63);
      U64 grp = ((U64{1} << len) - 1) << (pos & 63);
      for (int k = s; k < c; ++k, ++pos) {
        int y = tr ? k : ln, x = tr ? ln : k, py = tr ? y : y - 1, px = tr ? x - 1 : x;
        idx[y][x] = pos; cy[pos] = uint8_t(y); cx[pos] = uint8_t(x); rm[pos] = grp; all.w[pos >> 6] |= U64{1} << (pos & 63);
        cr[pos] = (ln && g[py][px] == '.') ? cr[idx[py][px]] : uint8_t(opp++);
      }
    }
    for (int w = 0; w < W; ++w) for (U64 b = all.w[w]; b; b &= b - 1) {
      int i = (w << 6) | __builtin_ctzll(b), r = cy[i], c = cx[i]; atk[i] = {}; atk[i].w[w] |= U64{1} << (i & 63);
      for (int dr = -1; dr <= 1; ++dr) for (int dc = -1; dc <= 1; ++dc) if (dr || dc)
        for (int y = r + dr, x = c + dc; y >= 0 && y < n && x >= 0 && x < n && g[y][x] != 'W'; y += dr, x += dc)
          atk[i].w[idx[y][x] >> 6] |= U64{1} << (idx[y][x] & 63);
    }
  }
  int matchB() const {
    int8_t own[72], seen[72]; for (int i = 0; i < opp; ++i) own[i] = seen[i] = -1;
    auto aug = [&](auto& self, int h, int stamp) -> bool {
      for (U64 b = rm[fst[h]]; b; b &= b - 1) {
        int v = cr[(fst[h] & ~63) | __builtin_ctzll(b)]; if (seen[v] == stamp) continue; seen[v] = int8_t(stamp);
        if (own[v] < 0 || self(self, own[v], stamp)) { own[v] = int8_t(h); return true; }
      }
      return false;
    };
    int hi = 0; for (int h = 0; h < nR; ++h) hi += aug(aug, h, h); return hi;
  }
  inline U64 actE(U64 b, int w) const { U64 t = en.w[w]; return (((b & ~t) + (all.w[w] & ~t)) | b) & t; }
  void visit(Bits live, int need) {
    if (!need) { if (solCnt == 16384) flushSol(res, n, target, sol, solCnt); for (int r = 0; r < n; ++r) sol[solCnt][r] = pl[r]; ++solCnt; return; }
    Bits act; int cap = 0; for (int w = 0; w < W; ++w) { act.w[w] = actE(live.w[w], w); cap += __builtin_popcountll(act.w[w]); }
    if (cap < need) return;
    Bits rest = live; int ch = -1;
    while (ch < 0) for (int w = 0; w < W; ++w) {
      rest.w[w] &= (rest.w[w] | en.w[w]) - st.w[w];
      if (U64 e = act.w[w] & ~actE(rest.w[w], w)) { ch = (w << 6) | __builtin_ctzll(e); break; }
    }
    int w = ch >> 6; U64 choices = live.w[w] & rm[ch];
    for (U64 b = choices; b; b &= b - 1) {
      int i = (w << 6) | __builtin_ctzll(b); pl[cy[i]] |= 1u << cx[i];
      Bits nl; for (int k = 0; k < W; ++k) nl.w[k] = live.w[k] & ~atk[i].w[k];
      visit(nl, need - 1); pl[cy[i]] &= ~(1u << cx[i]);
    }
    if (cap > need) { live.w[w] &= ~choices; visit(live, need); }
  }
  SolList run() {
    for (target = matchB(); target >= 0; --target) { visit(all, target); if (solCnt || !res.empty()) break; }
    flushSol(res, n, target, sol, solCnt); return std::move(res);
  }
};
template <int W> __attribute__((noinline)) SolList runSwar(int n, bool tr, const std::vector<std::string>& g) { return SwarWalled<W>(n, tr, g).run(); }
}  
SolList solveWalled(int n, const std::vector<std::string>& grid) {
  if (n <= 0 || n > 12 || int(grid.size()) != n) return {};
  int freeC = 0; for (int r = 0; r < n; ++r) for (int c = 0; c < n; ++c) freeC += (grid[r][c] == '.');
  if (!freeC) return {{}};
  if (n >= 4 && freeC == n * n) return solveNoWalls(n);
  if (n >= 4 && n * n - freeC == 1) {
    int r = 0; while (grid[r].find('W') == std::string::npos) ++r;
    int c = int(grid[r].find('W')); return SingleWall(n, grid, (r == 0 || r == n - 1) && c > 0 && c + 1 < n).run();
  }
  int runs[2]{}, slots[2]{};
  for (int ax = 0; ax < 2; ++ax) for (int ln = 0; ln < n; ++ln) {
    int len = 0;
    for (int c = 0; c <= n; ++c) {
      if (c < n && (ax ? grid[c][ln] : grid[ln][c]) == '.') { ++len; continue; }
      if (!len) continue;
      ++runs[ax]; if (slots[ax] % 64 + len > 64) slots[ax] += 64 - slots[ax] % 64; slots[ax] += len; len = 0;
    }
  }
  bool tr = runs[1] < runs[0]; int sz = slots[tr];
  return sz <= 64 ? runSwar<1>(n, tr, grid) : (sz <= 128 ? runSwar<2>(n, tr, grid) : runSwar<3>(n, tr, grid));
}
