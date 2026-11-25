#include <cstdlib>
#include <cstdint>
#include <utility>
#include <vector>
#include "nqueens.h"

namespace {

constexpr int kCount[13] = {1, 1, 0, 0, 2, 10, 4, 40, 92, 352, 724, 2680, 14200};

constexpr uint64_t kL1       = 0x0001000100010001ULL;
constexpr uint64_t kH1       = 0x8000800080008000ULL;
constexpr uint64_t kAct      = 0x4000400040004000ULL;
constexpr uint64_t kSentLane = 0x7000ULL;
constexpr int kCompactCap    = 2048;

struct Tables {
  uint64_t atk[12][12][3]{};
  uint64_t sent[12][3]{};
};

constexpr Tables makeTables() {
  Tables t{};
  for (int r = 0; r < 12; ++r) {
    t.sent[r][r >> 2] = kSentLane << ((r & 3) * 16);
    for (int c = 0; c < 12; ++c) {
      for (int w = 0; w < 3; ++w) {
        uint64_t word = 0;
        for (int lane = 0; lane < 4; ++lane) {
          int r2 = (w << 2) + lane;
          uint64_t mask = 0x7FFFu;
          if (r2 == r) {
            mask = 0;
          } else {
            int dr = r2 > r ? r2 - r : r - r2;
            uint32_t f = 1u << c;
            if (c + dr < 12) f |= 1u << (c + dr);
            if (c - dr >= 0) f |= 1u << (c - dr);
            mask &= ~static_cast<uint64_t>(f);
          }
          word |= mask << (lane * 16);
        }
        t.atk[r][c][w] = word;
      }
    }
  }
  return t;
}

constexpr Tables kTab = makeTables();

inline uint64_t zeroLanes(uint64_t x) {
  return ~((x | kH1) - kL1) & kH1;
}

inline uint64_t packBoard(const int* cols, int n) {
  uint64_t v = 0;
  for (int r = 0; r < n; ++r) {
    v |= static_cast<uint64_t>(cols[r]) << (r * 4);
  }
  return v;
}

inline void clearRowBit(uint64_t (&b)[3], int r, int col) {
  b[r >> 2] &= ~(1ULL << ((r & 3) * 16 + col));
}

inline uint32_t getRowDom(const uint64_t (&b)[3], int r) {
  return static_cast<uint32_t>(b[r >> 2] >> ((r & 3) * 16)) & 0xFFFu;
}

inline void maskRowDom(uint64_t (&b)[3], int r, uint32_t allowMask) {
  int w = r >> 2;
  int sh = (r & 3) * 16;
  b[w] &= ~(0xFFFULL << sh) | (static_cast<uint64_t>(allowMask) << sh);
}

inline void placeQueen(uint64_t (&b)[3], int r, int c) {
  b[0] = (b[0] & kTab.atk[r][c][0]) | kTab.sent[r][0];
  b[1] = (b[1] & kTab.atk[r][c][1]) | kTab.sent[r][1];
  b[2] = (b[2] & kTab.atk[r][c][2]) | kTab.sent[r][2];
}

enum class SymMode : uint8_t {
  kNone = 0,
  kFlipH,
  kFlipV,
  kTransT,
  kAntiA,
  kRot180,
  kCenterD4,
  kDirectNormD4
};

struct SearchCtx {
  int n;
  int M;
  SymMode mode;
  int symArg0;
  int symArg1;
  int cur[12];
  int count;
  std::vector<int>* dst;
  uint64_t compact[kCompactCap];
  std::vector<uint64_t> extra;

  inline void pushPacked(uint64_t p) {
    if (__builtin_expect(count < kCompactCap, 1)) {
      compact[count++] = p;
    } else {
      extra.push_back(p);
      ++count;
    }
  }

  inline void pushCols(const int* a) {
    pushPacked(packBoard(a, n));
  }
};

inline void directEmitAll8(const int* cur, int n, int M, std::vector<int>*& dst) {
  int a[12], b[12];
  *dst++ = std::vector<int>(cur, cur + n);

  for (int r = 0; r < n; ++r) a[r] = M - cur[r];
  *dst++ = std::vector<int>(a, a + n);

  for (int r = 0; r < n; ++r) {
    int c = cur[r], mr = M - r;
    a[mr] = c;
    b[mr] = M - c;
  }
  *dst++ = std::vector<int>(a, a + n);
  *dst++ = std::vector<int>(b, b + n);

  for (int r = 0; r < n; ++r) {
    int c = cur[r];
    a[c] = r;
    b[c] = M - r;
  }
  *dst++ = std::vector<int>(a, a + n);
  *dst++ = std::vector<int>(b, b + n);

  for (int r = 0; r < n; ++r) {
    int mc = M - cur[r];
    a[mc] = r;
    b[mc] = M - r;
  }
  *dst++ = std::vector<int>(a, a + n);
  *dst++ = std::vector<int>(b, b + n);
}

void onSolutionSymSlow(SearchCtx& s) {
  const int n = s.n;
  const int M = s.M;
  const int* cur = s.cur;

  if (s.mode == SymMode::kDirectNormD4) {
    const int c0 = s.symArg0;
    const bool tie180 = (cur[M] == M - c0);
    const bool tie90  = (cur[M - c0] == 0);
    const bool tie270 = (cur[c0] == M);
    int t1[12], t2[12], t3[12], t4[12], t5[12], t6[12], t7[12];
    for (int r = 0; r < n; ++r) {
      int c = cur[r], mr = M - r, mc = M - c;
      t1[r] = mc; t2[mr] = c; t3[mr] = mc;
      t4[c] = r;  t5[c] = mr; t6[mc] = r; t7[mc] = mr;
    }
    bool eq180 = false;
    if (tie180) {
      int cmp = 0;
      for (int r = 0; r < n; ++r) {
        if (t3[r] != cur[r]) { cmp = (t3[r] < cur[r]) ? -1 : 1; break; }
      }
      if (cmp < 0) return;
      if (cmp == 0) eq180 = true;
    }
    bool eq90 = false;
    if (tie90) {
      int cmp = 0;
      for (int r = 0; r < n; ++r) {
        if (t5[r] != cur[r]) { cmp = (t5[r] < cur[r]) ? -1 : 1; break; }
      }
      if (cmp < 0) return;
      if (cmp == 0) eq90 = true;
    }
    if (tie270 && !eq90) {
      for (int r = 0; r < n; ++r) {
        if (t6[r] != cur[r]) {
          if (t6[r] < cur[r]) return;
          break;
        }
      }
    }
    auto*& dst = s.dst;
    if (eq90) {
      *dst++ = std::vector<int>(cur, cur + n);
      *dst++ = std::vector<int>(t1, t1 + n);
    } else if (eq180) {
      *dst++ = std::vector<int>(cur, cur + n);
      *dst++ = std::vector<int>(t1, t1 + n);
      *dst++ = std::vector<int>(t4, t4 + n);
      *dst++ = std::vector<int>(t5, t5 + n);
    } else {
      *dst++ = std::vector<int>(cur, cur + n);
      *dst++ = std::vector<int>(t1, t1 + n);
      *dst++ = std::vector<int>(t2, t2 + n);
      *dst++ = std::vector<int>(t3, t3 + n);
      *dst++ = std::vector<int>(t4, t4 + n);
      *dst++ = std::vector<int>(t5, t5 + n);
      *dst++ = std::vector<int>(t6, t6 + n);
      *dst++ = std::vector<int>(t7, t7 + n);
    }
    return;
  }

  switch (s.mode) {
    case SymMode::kFlipH: {
      s.pushCols(cur);
      int m[12];
      for (int r = 0; r < n; ++r) m[r] = M - cur[r];
      s.pushCols(m);
      return;
    }
    case SymMode::kFlipV: {
      s.pushCols(cur);
      int m[12];
      for (int r = 0; r < n; ++r) m[M - r] = cur[r];
      s.pushCols(m);
      return;
    }
    case SymMode::kTransT: {
      s.pushCols(cur);
      int m[12];
      for (int r = 0; r < n; ++r) m[cur[r]] = r;
      s.pushCols(m);
      return;
    }
    case SymMode::kAntiA: {
      int m1[12], m2[12];
      for (int r = 0; r < n; ++r) {
        int c = cur[r];
        m1[r] = M - c;
        m2[c] = M - r;
      }
      s.pushCols(m1);
      s.pushCols(m2);
      return;
    }
    case SymMode::kRot180: {
      const int r0 = s.symArg0;
      const int c0 = s.symArg1;
      int m[12];
      for (int r = 0; r < n; ++r) m[M - r] = M - cur[r];
      if (cur[M - r0] < M - c0) {
        s.pushCols(cur);
        s.pushCols(m);
        return;
      }
      int cmp = 0;
      for (int r = 0; r < n; ++r) {
        if (m[r] != cur[r]) { cmp = (m[r] < cur[r]) ? -1 : 1; break; }
      }
      if (cmp < 0) return;
      s.pushCols(cur);
      if (cmp > 0) s.pushCols(m);
      return;
    }
    case SymMode::kCenterD4: {
      const int c0 = s.symArg0;
      const bool tie180 = (cur[M] == M - c0);
      const bool tie90  = (cur[M - c0] == 0);
      const bool tie270 = (cur[c0] == M);
      int t1[12], t2[12], t3[12], t4[12], t5[12], t6[12], t7[12];
      for (int r = 0; r < n; ++r) {
        int c = cur[r], mr = M - r, mc = M - c;
        t1[r] = mc; t2[mr] = c; t3[mr] = mc;
        t4[c] = r;  t5[c] = mr; t6[mc] = r; t7[mc] = mr;
      }
      if (!(tie180 | tie90 | tie270)) {
        s.pushCols(cur); s.pushCols(t1); s.pushCols(t2); s.pushCols(t3);
        s.pushCols(t4);  s.pushCols(t5); s.pushCols(t6); s.pushCols(t7);
        return;
      }
      bool eq180 = false;
      if (tie180) {
        int cmp = 0;
        for (int r = 0; r < n; ++r) {
          if (t3[r] != cur[r]) { cmp = (t3[r] < cur[r]) ? -1 : 1; break; }
        }
        if (cmp < 0) return;
        if (cmp == 0) eq180 = true;
      }
      bool eq90 = false;
      if (tie90) {
        int cmp = 0;
        for (int r = 0; r < n; ++r) {
          if (t5[r] != cur[r]) { cmp = (t5[r] < cur[r]) ? -1 : 1; break; }
        }
        if (cmp < 0) return;
        if (cmp == 0) eq90 = true;
      }
      if (tie270 && !eq90) {
        for (int r = 0; r < n; ++r) {
          if (t6[r] != cur[r]) {
            if (t6[r] < cur[r]) return;
            break;
          }
        }
      }
      if (eq90) {
        s.pushCols(cur); s.pushCols(t1);
      } else if (eq180) {
        s.pushCols(cur); s.pushCols(t1); s.pushCols(t4); s.pushCols(t5);
      } else {
        s.pushCols(cur); s.pushCols(t1); s.pushCols(t2); s.pushCols(t3);
        s.pushCols(t4);  s.pushCols(t5); s.pushCols(t6); s.pushCols(t7);
      }
      return;
    }
    default: return;
  }
}

inline void onSolution(SearchCtx& s) {
  if (s.mode == SymMode::kNone) {
    s.pushCols(s.cur);
    return;
  }
  if (s.mode == SymMode::kDirectNormD4) {
    const int c0 = s.symArg0;
    const int M = s.M;
    if (c0 == 0 || __builtin_expect((s.cur[M] != M - c0) & (s.cur[M - c0] != 0) & (s.cur[c0] != M), 1)) {
      directEmitAll8(s.cur, s.n, M, s.dst);
      return;
    }
  }
  onSolutionSymSlow(s);
}

inline void solveLast3(SearchCtx& s, int r0, uint32_t d0, int r1, uint32_t d1, int r2, uint32_t d2, uint32_t remCols) {
  if (((d0 | d1 | d2) & remCols) != remCols) return;
  const int dr01 = r1 - r0;
  const int dr02 = r2 - r0;
  const int dr12 = r2 - r1;
  while (d0) {
    uint32_t bit0 = d0 & -d0;
    d0 ^= bit0;
    uint32_t v1 = d1 & ~(bit0 | (bit0 << dr01) | (bit0 >> dr01));
    if (!v1) continue;
    uint32_t v2Base = d2 & ~(bit0 | (bit0 << dr02) | (bit0 >> dr02));
    if (!v2Base) continue;
    uint32_t rem12 = remCols ^ bit0;
    s.cur[r0] = __builtin_ctz(bit0);
    do {
      uint32_t bit1 = v1 & -v1;
      v1 ^= bit1;
      uint32_t bit2 = rem12 ^ bit1;
      if ((v2Base & bit2) && !(bit2 & ((bit1 << dr12) | (bit1 >> dr12)))) {
        s.cur[r1] = __builtin_ctz(bit1);
        s.cur[r2] = __builtin_ctz(bit2);
        onSolution(s);
      }
    } while (v1);
  }
}

inline void solveLast2(SearchCtx& s, int rA, uint32_t domA, int rB, uint32_t domB, uint32_t remCols) {
  if (((domA | domB) & remCols) != remCols) return;
  const int dr = rB - rA;
  while (domA) {
    uint32_t bitA = domA & -domA;
    domA ^= bitA;
    uint32_t bitB = remCols ^ bitA;
    if ((domB & bitB) && !(bitB & ((bitA << dr) | (bitA >> dr)))) {
      s.cur[rA] = __builtin_ctz(bitA);
      s.cur[rB] = __builtin_ctz(bitB);
      onSolution(s);
    }
  }
}

void swar2(SearchCtx& s, uint64_t b0, uint64_t b1, uint32_t remCols, int remRows) {
  while (true) {
    if ((zeroLanes(b0) | zeroLanes(b1)) != 0) return;

    if (remRows <= 3) {
      int r0 = 0, r1 = 0, r2 = 0, idx = 0;
      uint32_t d0 = 0, d1 = 0, d2 = 0;
      auto pushRow = [&](int r, uint32_t d) {
        if (idx == 0) { r0 = r; d0 = d; }
        else if (idx == 1) { r1 = r; d1 = d; }
        else { r2 = r; d2 = d; }
        ++idx;
      };
      uint64_t a0 = ~b0 & kAct;
      while (a0) { int l = __builtin_ctzll(a0) >> 4; a0 &= a0 - 1; pushRow(l, static_cast<uint32_t>(b0 >> (l * 16)) & 0xFFFu); }
      uint64_t a1 = ~b1 & kAct;
      while (a1) { int l = __builtin_ctzll(a1) >> 4; a1 &= a1 - 1; pushRow(4 + l, static_cast<uint32_t>(b1 >> (l * 16)) & 0xFFFu); }

      if (remRows == 3) solveLast3(s, r0, d0, r1, d1, r2, d2, remCols);
      else if (remRows == 2) solveLast2(s, r0, d0, r1, d1, remCols);
      else if (remRows == 1) {
        if (d0 & remCols) { s.cur[r0] = __builtin_ctz(remCols); onSolution(s); }
      } else onSolution(s);
      return;
    }

    uint64_t c1_0 = b0 & (b0 - kL1);
    uint64_t c1_1 = b1 & (b1 - kL1);
    uint64_t z0 = zeroLanes(c1_0);
    if (z0 != 0) {
      int l = __builtin_ctzll(z0) >> 4;
      int c = __builtin_ctz(static_cast<uint32_t>(b0 >> (l * 16)));
      s.cur[l] = c;
      remCols ^= (1u << c);
      --remRows;
      b0 = (b0 & kTab.atk[l][c][0]) | (kSentLane << (l * 16));
      b1 &= kTab.atk[l][c][1];
      continue;
    }
    uint64_t z1 = zeroLanes(c1_1);
    if (z1 != 0) {
      int l = __builtin_ctzll(z1) >> 4;
      int r = 4 + l;
      int c = __builtin_ctz(static_cast<uint32_t>(b1 >> (l * 16)));
      s.cur[r] = c;
      remCols ^= (1u << c);
      --remRows;
      b0 &= kTab.atk[r][c][0];
      b1 = (b1 & kTab.atk[r][c][1]) | (kSentLane << (l * 16));
      continue;
    }

    uint64_t once4 = b0 | b1;
    uint64_t twice4 = b0 & b1;
    uint32_t o_lo = static_cast<uint32_t>(once4);
    uint32_t o_hi = static_cast<uint32_t>(once4 >> 32);
    uint32_t t_lo = static_cast<uint32_t>(twice4);
    uint32_t t_hi = static_cast<uint32_t>(twice4 >> 32);

    uint32_t once2 = o_lo | o_hi;
    uint32_t o1 = once2 >> 16;
    uint32_t colOnce = (once2 | o1) & remCols;
    if (colOnce != remCols) return;

    uint32_t twice2 = t_lo | t_hi | (o_lo & o_hi);
    uint32_t t1 = twice2 >> 16;
    uint32_t colTwice = (twice2 | t1 | (once2 & o1)) & remCols;
    uint32_t hidden = colOnce & ~colTwice;
    if (hidden != 0) {
      int c = __builtin_ctz(hidden);
      uint64_t colMask = kL1 << c;
      uint64_t m0 = b0 & colMask;
      int r;
      if (m0 != 0) {
        int l = __builtin_ctzll(m0) >> 4;
        r = l;
        b0 = (b0 & kTab.atk[r][c][0]) | (kSentLane << (l * 16));
        b1 &= kTab.atk[r][c][1];
      } else {
        int l = __builtin_ctzll(b1 & colMask) >> 4;
        r = 4 + l;
        b0 &= kTab.atk[r][c][0];
        b1 = (b1 & kTab.atk[r][c][1]) | (kSentLane << (l * 16));
      }
      s.cur[r] = c;
      remCols ^= (1u << c);
      --remRows;
      continue;
    }

    int bestR = -1;
    uint32_t bestDom = 0;
    uint64_t m2_0 = zeroLanes(c1_0 & (c1_0 - kL1));
    if (m2_0 != 0) {
      int l = __builtin_ctzll(m2_0) >> 4;
      bestR = l;
      bestDom = static_cast<uint32_t>(b0 >> (l * 16)) & 0xFFFu;
    } else {
      uint64_t m2_1 = zeroLanes(c1_1 & (c1_1 - kL1));
      if (m2_1 != 0) {
        int l = __builtin_ctzll(m2_1) >> 4;
        bestR = 4 + l;
        bestDom = static_cast<uint32_t>(b1 >> (l * 16)) & 0xFFFu;
      }
    }

    if (bestR >= 0) {
      uint32_t bit1 = bestDom & -bestDom;
      uint32_t bit2 = bestDom ^ bit1;
      int cA = __builtin_ctz(bit1);
      int cB = __builtin_ctz(bit2);
      s.cur[bestR] = cA;
      swar2(s,
            (b0 & kTab.atk[bestR][cA][0]) | kTab.sent[bestR][0],
            (b1 & kTab.atk[bestR][cA][1]) | kTab.sent[bestR][1],
            remCols ^ bit1, remRows - 1);
      s.cur[bestR] = cB;
      b0 = (b0 & kTab.atk[bestR][cB][0]) | kTab.sent[bestR][0];
      b1 = (b1 & kTab.atk[bestR][cB][1]) | kTab.sent[bestR][1];
      remCols ^= bit2;
      --remRows;
      continue;
    }

    uint32_t thrice2 = (t_lo & o_hi) | (o_lo & t_hi);
    uint32_t colThrice = (thrice2 | (thrice2 >> 16) | (twice2 & o1) | (once2 & t1)) & remCols;
    uint32_t colTwo = colTwice & ~colThrice;
    if (colTwo != 0) {
      int c = __builtin_ctz(colTwo);
      uint32_t bitC = 1u << c;
      uint64_t colMask = kL1 << c;
      int rA = -1, rB = -1;
      uint64_t m0 = b0 & colMask;
      while (m0) { int r = __builtin_ctzll(m0) >> 4; m0 &= m0 - 1; if (rA < 0) rA = r; else rB = r; }
      if (rB < 0) {
        uint64_t m1 = b1 & colMask;
        while (m1) { int r = 4 + (__builtin_ctzll(m1) >> 4); m1 &= m1 - 1; if (rA < 0) rA = r; else rB = r; }
      }
      s.cur[rA] = c;
      swar2(s,
            (b0 & kTab.atk[rA][c][0]) | kTab.sent[rA][0],
            (b1 & kTab.atk[rA][c][1]) | kTab.sent[rA][1],
            remCols ^ bitC, remRows - 1);
      s.cur[rB] = c;
      b0 = (b0 & kTab.atk[rB][c][0]) | kTab.sent[rB][0];
      b1 = (b1 & kTab.atk[rB][c][1]) | kTab.sent[rB][1];
      remCols ^= bitC;
      --remRows;
      continue;
    }

    int bestScore = 9999;
    const int M = s.M;
    uint64_t a0 = ~b0 & kAct;
    while (a0) {
      int l = __builtin_ctzll(a0) >> 4;
      a0 &= a0 - 1;
      uint32_t dom = static_cast<uint32_t>(b0 >> (l * 16)) & 0xFFFu;
      int sc = __builtin_popcount(dom) * 4 + std::abs(2 * l - M);
      if (sc < bestScore) { bestScore = sc; bestR = l; bestDom = dom; }
    }
    uint64_t a1 = ~b1 & kAct;
    while (a1) {
      int l = __builtin_ctzll(a1) >> 4;
      a1 &= a1 - 1;
      int r = 4 + l;
      uint32_t dom = static_cast<uint32_t>(b1 >> (l * 16)) & 0xFFFu;
      int sc = __builtin_popcount(dom) * 4 + std::abs(2 * r - M);
      if (sc < bestScore) { bestScore = sc; bestR = r; bestDom = dom; }
    }

    while (bestDom & (bestDom - 1)) {
      uint32_t bit = bestDom & -bestDom;
      bestDom ^= bit;
      int c = __builtin_ctz(bit);
      s.cur[bestR] = c;
      swar2(s,
            (b0 & kTab.atk[bestR][c][0]) | kTab.sent[bestR][0],
            (b1 & kTab.atk[bestR][c][1]) | kTab.sent[bestR][1],
            remCols ^ bit, remRows - 1);
    }
    int cLast = __builtin_ctz(bestDom);
    s.cur[bestR] = cLast;
    b0 = (b0 & kTab.atk[bestR][cLast][0]) | kTab.sent[bestR][0];
    b1 = (b1 & kTab.atk[bestR][cLast][1]) | kTab.sent[bestR][1];
    remCols ^= bestDom;
    --remRows;
  }
}

void swar3(SearchCtx& s, uint64_t b0, uint64_t b1, uint64_t b2, uint32_t remCols, int remRows) {
  while (true) {
    if ((zeroLanes(b0) | zeroLanes(b1) | zeroLanes(b2)) != 0) return;

    if (remRows <= 3) {
      int r0 = 0, r1 = 0, r2 = 0, idx = 0;
      uint32_t d0 = 0, d1 = 0, d2 = 0;
      auto pushRow = [&](int r, uint32_t d) {
        if (idx == 0) { r0 = r; d0 = d; }
        else if (idx == 1) { r1 = r; d1 = d; }
        else { r2 = r; d2 = d; }
        ++idx;
      };
      uint64_t a0 = ~b0 & kAct;
      while (a0) { int l = __builtin_ctzll(a0) >> 4; a0 &= a0 - 1; pushRow(l, static_cast<uint32_t>(b0 >> (l * 16)) & 0xFFFu); }
      if (idx < remRows) {
        uint64_t a1 = ~b1 & kAct;
        while (a1) { int l = __builtin_ctzll(a1) >> 4; a1 &= a1 - 1; pushRow(4 + l, static_cast<uint32_t>(b1 >> (l * 16)) & 0xFFFu); }
      }
      if (idx < remRows) {
        uint64_t a2 = ~b2 & kAct;
        while (a2) { int l = __builtin_ctzll(a2) >> 4; a2 &= a2 - 1; pushRow(8 + l, static_cast<uint32_t>(b2 >> (l * 16)) & 0xFFFu); }
      }

      if (remRows == 3) solveLast3(s, r0, d0, r1, d1, r2, d2, remCols);
      else if (remRows == 2) solveLast2(s, r0, d0, r1, d1, remCols);
      else if (remRows == 1) {
        if (d0 & remCols) { s.cur[r0] = __builtin_ctz(remCols); onSolution(s); }
      } else onSolution(s);
      return;
    }

    uint64_t c1_0 = b0 & (b0 - kL1);
    uint64_t c1_1 = b1 & (b1 - kL1);
    uint64_t c1_2 = b2 & (b2 - kL1);

    uint64_t z0 = zeroLanes(c1_0);
    if (z0 != 0) {
      int l = __builtin_ctzll(z0) >> 4;
      int c = __builtin_ctz(static_cast<uint32_t>(b0 >> (l * 16)));
      s.cur[l] = c;
      remCols ^= (1u << c);
      --remRows;
      b0 = (b0 & kTab.atk[l][c][0]) | (kSentLane << (l * 16));
      b1 &= kTab.atk[l][c][1];
      b2 &= kTab.atk[l][c][2];
      continue;
    }
    uint64_t z1 = zeroLanes(c1_1);
    if (z1 != 0) {
      int l = __builtin_ctzll(z1) >> 4;
      int r = 4 + l;
      int c = __builtin_ctz(static_cast<uint32_t>(b1 >> (l * 16)));
      s.cur[r] = c;
      remCols ^= (1u << c);
      --remRows;
      b0 &= kTab.atk[r][c][0];
      b1 = (b1 & kTab.atk[r][c][1]) | (kSentLane << (l * 16));
      b2 &= kTab.atk[r][c][2];
      continue;
    }
    uint64_t z2 = zeroLanes(c1_2);
    if (z2 != 0) {
      int l = __builtin_ctzll(z2) >> 4;
      int r = 8 + l;
      int c = __builtin_ctz(static_cast<uint32_t>(b2 >> (l * 16)));
      s.cur[r] = c;
      remCols ^= (1u << c);
      --remRows;
      b0 &= kTab.atk[r][c][0];
      b1 &= kTab.atk[r][c][1];
      b2 = (b2 & kTab.atk[r][c][2]) | (kSentLane << (l * 16));
      continue;
    }

    uint64_t u01 = b0 | b1;
    uint64_t t01 = b0 & b1;
    uint64_t once4 = u01 | b2;
    uint64_t twice4 = t01 | (u01 & b2);

    uint32_t o_lo = static_cast<uint32_t>(once4);
    uint32_t o_hi = static_cast<uint32_t>(once4 >> 32);
    uint32_t once2 = o_lo | o_hi;
    uint32_t o1 = once2 >> 16;
    uint32_t colOnce = (once2 | o1) & remCols;
    if (colOnce != remCols) return;

    uint32_t t_lo = static_cast<uint32_t>(twice4);
    uint32_t t_hi = static_cast<uint32_t>(twice4 >> 32);
    uint32_t twice2 = t_lo | t_hi | (o_lo & o_hi);
    uint32_t t1 = twice2 >> 16;
    uint32_t colTwice = (twice2 | t1 | (once2 & o1)) & remCols;
    uint32_t hidden = colOnce & ~colTwice;
    if (hidden != 0) {
      int c = __builtin_ctz(hidden);
      uint64_t colMask = kL1 << c;
      uint64_t m0 = b0 & colMask;
      int r;
      if (m0 != 0) {
        int l = __builtin_ctzll(m0) >> 4;
        r = l;
        b0 = (b0 & kTab.atk[r][c][0]) | (kSentLane << (l * 16));
        b1 &= kTab.atk[r][c][1];
        b2 &= kTab.atk[r][c][2];
      } else {
        uint64_t m1 = b1 & colMask;
        if (m1 != 0) {
          int l = __builtin_ctzll(m1) >> 4;
          r = 4 + l;
          b0 &= kTab.atk[r][c][0];
          b1 = (b1 & kTab.atk[r][c][1]) | (kSentLane << (l * 16));
          b2 &= kTab.atk[r][c][2];
        } else {
          int l = __builtin_ctzll(b2 & colMask) >> 4;
          r = 8 + l;
          b0 &= kTab.atk[r][c][0];
          b1 &= kTab.atk[r][c][1];
          b2 = (b2 & kTab.atk[r][c][2]) | (kSentLane << (l * 16));
        }
      }
      s.cur[r] = c;
      remCols ^= (1u << c);
      --remRows;
      continue;
    }

    // Center-first Row MRV=2
    int bestR = -1;
    uint32_t bestDom = 0;
    uint64_t m2_1 = zeroLanes(c1_1 & (c1_1 - kL1));
    if (m2_1 != 0) {
      int l = __builtin_ctzll(m2_1) >> 4;
      bestR = 4 + l;
      bestDom = static_cast<uint32_t>(b1 >> (l * 16)) & 0xFFFu;
    } else {
      uint64_t m2_0 = zeroLanes(c1_0 & (c1_0 - kL1));
      if (m2_0 != 0) {
        int l = __builtin_ctzll(m2_0) >> 4;
        bestR = l;
        bestDom = static_cast<uint32_t>(b0 >> (l * 16)) & 0xFFFu;
      } else {
        uint64_t m2_2 = zeroLanes(c1_2 & (c1_2 - kL1));
        if (m2_2 != 0) {
          int l = __builtin_ctzll(m2_2) >> 4;
          bestR = 8 + l;
          bestDom = static_cast<uint32_t>(b2 >> (l * 16)) & 0xFFFu;
        }
      }
    }

    if (bestR >= 0) {
      uint32_t bit1 = bestDom & -bestDom;
      uint32_t bit2 = bestDom ^ bit1;
      int cA = __builtin_ctz(bit1);
      int cB = __builtin_ctz(bit2);
      s.cur[bestR] = cA;
      swar3(s,
            (b0 & kTab.atk[bestR][cA][0]) | kTab.sent[bestR][0],
            (b1 & kTab.atk[bestR][cA][1]) | kTab.sent[bestR][1],
            (b2 & kTab.atk[bestR][cA][2]) | kTab.sent[bestR][2],
            remCols ^ bit1, remRows - 1);
      s.cur[bestR] = cB;
      b0 = (b0 & kTab.atk[bestR][cB][0]) | kTab.sent[bestR][0];
      b1 = (b1 & kTab.atk[bestR][cB][1]) | kTab.sent[bestR][1];
      b2 = (b2 & kTab.atk[bestR][cB][2]) | kTab.sent[bestR][2];
      remCols ^= bit2;
      --remRows;
      continue;
    }

    // Column MRV=2 (Dual-MRV!)
    uint64_t thrice4 = t01 & b2;
    uint32_t th_lo = static_cast<uint32_t>(thrice4);
    uint32_t th_hi = static_cast<uint32_t>(thrice4 >> 32);
    uint32_t thrice2 = th_lo | th_hi | (t_lo & o_hi) | (o_lo & t_hi);
    uint32_t colThrice = (thrice2 | (thrice2 >> 16) | (twice2 & o1) | (once2 & t1)) & remCols;
    uint32_t colTwo = colTwice & ~colThrice;
    if (colTwo != 0) {
      int c = __builtin_ctz(colTwo);
      uint32_t bitC = 1u << c;
      uint64_t colMask = kL1 << c;
      int rA = -1, rB = -1;
      uint64_t m1 = b1 & colMask;
      while (m1) { int r = 4 + (__builtin_ctzll(m1) >> 4); m1 &= m1 - 1; if (rA < 0) rA = r; else rB = r; }
      if (rB < 0) {
        uint64_t m0 = b0 & colMask;
        while (m0) { int r = __builtin_ctzll(m0) >> 4; m0 &= m0 - 1; if (rA < 0) rA = r; else rB = r; }
      }
      if (rB < 0) {
        uint64_t m2 = b2 & colMask;
        while (m2) { int r = 8 + (__builtin_ctzll(m2) >> 4); m2 &= m2 - 1; if (rA < 0) rA = r; else rB = r; }
      }
      s.cur[rA] = c;
      swar3(s,
            (b0 & kTab.atk[rA][c][0]) | kTab.sent[rA][0],
            (b1 & kTab.atk[rA][c][1]) | kTab.sent[rA][1],
            (b2 & kTab.atk[rA][c][2]) | kTab.sent[rA][2],
            remCols ^ bitC, remRows - 1);
      s.cur[rB] = c;
      b0 = (b0 & kTab.atk[rB][c][0]) | kTab.sent[rB][0];
      b1 = (b1 & kTab.atk[rB][c][1]) | kTab.sent[rB][1];
      b2 = (b2 & kTab.atk[rB][c][2]) | kTab.sent[rB][2];
      remCols ^= bitC;
      --remRows;
      continue;
    }

    // Center-weighted MRV score (cnt*4 + |2r - M| favors central rows on border-pinned boards!)
    int bestScore = 9999;
    const int M = s.M;
    const int weight = (s.mode == SymMode::kDirectNormD4) ? 8 : 4;
    uint64_t a1 = ~b1 & kAct;
    while (a1) {
      int l = __builtin_ctzll(a1) >> 4;
      a1 &= a1 - 1;
      int r = 4 + l;
      uint32_t dom = static_cast<uint32_t>(b1 >> (l * 16)) & 0xFFFu;
      int sc = __builtin_popcount(dom) * weight + std::abs(2 * r - M);
      if (sc < bestScore) { bestScore = sc; bestR = r; bestDom = dom; }
    }
    uint64_t a0 = ~b0 & kAct;
    while (a0) {
      int l = __builtin_ctzll(a0) >> 4;
      a0 &= a0 - 1;
      uint32_t dom = static_cast<uint32_t>(b0 >> (l * 16)) & 0xFFFu;
      int sc = __builtin_popcount(dom) * weight + std::abs(2 * l - M);
      if (sc < bestScore) { bestScore = sc; bestR = l; bestDom = dom; }
    }
    uint64_t a2 = ~b2 & kAct;
    while (a2) {
      int l = __builtin_ctzll(a2) >> 4;
      a2 &= a2 - 1;
      int r = 8 + l;
      uint32_t dom = static_cast<uint32_t>(b2 >> (l * 16)) & 0xFFFu;
      int sc = __builtin_popcount(dom) * weight + std::abs(2 * r - M);
      if (sc < bestScore) { bestScore = sc; bestR = r; bestDom = dom; }
    }

    while (bestDom & (bestDom - 1)) {
      uint32_t bit = bestDom & -bestDom;
      bestDom ^= bit;
      int c = __builtin_ctz(bit);
      s.cur[bestR] = c;
      swar3(s,
            (b0 & kTab.atk[bestR][c][0]) | kTab.sent[bestR][0],
            (b1 & kTab.atk[bestR][c][1]) | kTab.sent[bestR][1],
            (b2 & kTab.atk[bestR][c][2]) | kTab.sent[bestR][2],
            remCols ^ bit, remRows - 1);
    }
    int cLast = __builtin_ctz(bestDom);
    s.cur[bestR] = cLast;
    b0 = (b0 & kTab.atk[bestR][cLast][0]) | kTab.sent[bestR][0];
    b1 = (b1 & kTab.atk[bestR][cLast][1]) | kTab.sent[bestR][1];
    b2 = (b2 & kTab.atk[bestR][cLast][2]) | kTab.sent[bestR][2];
    remCols ^= bestDom;
    --remRows;
  }
}

inline void runSwar(SearchCtx& s, const uint64_t (&b)[3], uint32_t remCols, int remRows) {
  if (s.n <= 8) swar2(s, b[0], b[1], remCols, remRows);
  else swar3(s, b[0], b[1], b[2], remCols, remRows);
}

std::vector<std::vector<int>> solveNormalFast(int n) {
  if (n == 1) {
    int z = 0;
    return {std::vector<int>(&z, &z + 1)};
  }
  if (n <= 3) return {};

  std::vector<std::vector<int>> ans(kCount[n]);
  SearchCtx s;
  s.n = n;
  s.M = n - 1;
  s.mode = SymMode::kDirectNormD4;
  s.dst = ans.data();
  s.count = 0;

  const uint32_t full = (1u << n) - 1;
  const int M = n - 1;

  uint64_t init[3] = {0, 0, 0};
  for (int r = 0; r < 12; ++r) {
    uint64_t laneVal = (r < n) ? static_cast<uint64_t>(full) : kSentLane;
    init[r >> 2] |= laneVal << ((r & 3) * 16);
  }

  s.symArg0 = 0;
  s.cur[0] = 0;
  uint64_t baseC1[3] = {
      (init[0] & kTab.atk[0][0][0]) | kTab.sent[0][0],
      init[1] & kTab.atk[0][0][1],
      init[2] & kTab.atk[0][0][2],
  };
  for (int c1 = 2; c1 <= n - 2; ++c1) {
    s.cur[1] = c1;
    uint64_t b[3] = {
        (baseC1[0] & kTab.atk[1][c1][0]) | kTab.sent[1][0],
        baseC1[1] & kTab.atk[1][c1][1],
        baseC1[2] & kTab.atk[1][c1][2],
    };
    for (int r = 2; r < c1; ++r) clearRowBit(b, r, 1);
    runSwar(s, b, full ^ 1u ^ (1u << c1), n - 2);
  }

  const int maxC0 = (n - 2) / 2;
  for (int c0 = 1; c0 <= maxC0; ++c0) {
    s.symArg0 = c0;
    s.cur[0] = c0;
    uint64_t b[3] = {
        (init[0] & kTab.atk[0][c0][0]) | kTab.sent[0][0],
        init[1] & kTab.atk[0][c0][1],
        init[2] & kTab.atk[0][c0][2],
    };
    for (int r = 1; r <= c0; ++r) clearRowBit(b, r, 0);
    for (int r = M - c0 + 1; r <= M; ++r) clearRowBit(b, r, 0);
    for (int r = 1; r < c0; ++r) clearRowBit(b, r, M);
    for (int r = M - c0; r <= M; ++r) clearRowBit(b, r, M);
    uint32_t botAllow = ((1u << (M - c0 + 1)) - 1u) ^ ((1u << (c0 + 1)) - 1u);
    maskRowDom(b, M, botAllow);
    runSwar(s, b, full ^ (1u << c0), n - 1);
  }

  return ans;
}

}  // namespace

std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) {
  if (n < 1 || n > 12) return {};

  int fixedCol[12];
  for (int r = 0; r < n; ++r) fixedCol[r] = -1;

  int pCount = 0;
  int singleR = -1, singleC = -1;
  for (const auto& q : preplaced) {
    int r = q.first, c = q.second;
    if (r < 0 || r >= n || c < 0 || c >= n) return {};
    if (fixedCol[r] == c) continue;
    if (fixedCol[r] != -1) return {};
    fixedCol[r] = c;
    singleR = r;
    singleC = c;
    ++pCount;
  }

  if (pCount == 0) {
    return solveNormalFast(n);
  }

  const uint32_t full = (1u << n) - 1;
  const int M = n - 1;

  uint64_t b[3] = {0, 0, 0};
  for (int r = 0; r < 12; ++r) {
    uint64_t laneVal = (r < n) ? static_cast<uint64_t>(full) : kSentLane;
    b[r >> 2] |= laneVal << ((r & 3) * 16);
  }

  SearchCtx s;
  s.n = n;
  s.M = M;
  s.mode = SymMode::kNone;
  s.symArg0 = 0;
  s.symArg1 = 0;
  s.count = 0;
  s.dst = nullptr;

  uint32_t remCols = full;
  int remRows = n;

  for (int r = 0; r < n; ++r) {
    int c = fixedCol[r];
    if (c < 0) continue;
    if ((getRowDom(b, r) & (1u << c)) == 0) return {};
    s.cur[r] = c;
    remCols ^= (1u << c);
    --remRows;
    placeQueen(b, r, c);
  }

  if (remRows == 0) {
    return {std::vector<int>(s.cur, s.cur + n)};
  }

  if ((zeroLanes(b[0]) | zeroLanes(b[1]) | zeroLanes(b[2])) != 0) return {};

  if (remRows == 1) {
    int c = __builtin_ctz(remCols);
    for (int r = 0; r < n; ++r) {
      if (fixedCol[r] < 0) { s.cur[r] = c; break; }
    }
    return {std::vector<int>(s.cur, s.cur + n)};
  }

  {
    uint64_t u01 = b[0] | b[1];
    uint64_t once4 = u01 | b[2];
    uint32_t once2 = static_cast<uint32_t>(once4) | static_cast<uint32_t>(once4 >> 32);
    if (((once2 | (once2 >> 16)) & remCols) != remCols) return {};
  }

  bool handledSym = false;
  if (n >= 5 && remRows >= 3) {
    if (pCount == 1) {
      const int half = M / 2;
      const bool oddCenter = (n & 1) && (singleR == half) && (singleC == half);
      if (oddCenter) {
        s.mode = SymMode::kCenterD4;
        const int maxC0 = (n - 2) / 2;
        uint32_t dom0 = getRowDom(b, 0);
        for (int c0 = 1; c0 <= maxC0; ++c0) {
          if ((dom0 & (1u << c0)) == 0) continue;
          s.symArg0 = c0;
          s.cur[0] = c0;
          uint64_t nb[3] = {b[0], b[1], b[2]};
          placeQueen(nb, 0, c0);
          for (int r = 1; r <= c0; ++r) clearRowBit(nb, r, 0);
          for (int r = M - c0 + 1; r <= M; ++r) clearRowBit(nb, r, 0);
          for (int r = 1; r < c0; ++r) clearRowBit(nb, r, M);
          for (int r = M - c0; r <= M; ++r) clearRowBit(nb, r, M);
          uint32_t botAllow = ((1u << (M - c0 + 1)) - 1u) ^ ((1u << (c0 + 1)) - 1u);
          maskRowDom(nb, M, botAllow);
          runSwar(s, nb, remCols ^ (1u << c0), remRows - 1);
        }
        handledSym = true;
      } else if ((n & 1) && singleC == half) {
        s.mode = SymMode::kFlipH;
        int r0 = (singleR == 0) ? 1 : 0;
        maskRowDom(b, r0, (1u << half) - 1u);
        runSwar(s, b, remCols, remRows);
        handledSym = true;
      } else if ((n & 1) && singleR == half) {
        s.mode = SymMode::kFlipV;
        int c0 = (singleC == 0) ? 1 : 0;
        for (int r = half + 1; r <= M; ++r) clearRowBit(b, r, c0);
        runSwar(s, b, remCols, remRows);
        handledSym = true;
      } else if (singleR == singleC || singleR + singleC == M) {
        const bool isAnti = (singleR != singleC);
        s.mode = isAnti ? SymMode::kAntiA : SymMode::kTransT;
        uint64_t baseB[3] = {b[0], b[1], b[2]};
        uint32_t baseRemCols = remCols;
        if (isAnti) {
          baseB[0] = baseB[1] = baseB[2] = 0;
          for (int r = 0; r < 12; ++r) {
            uint64_t lv = (r < n) ? static_cast<uint64_t>(full) : kSentLane;
            baseB[r >> 2] |= lv << ((r & 3) * 16);
          }
          s.cur[singleR] = singleR;
          baseRemCols = full ^ (1u << singleR);
          placeQueen(baseB, singleR, singleR);
        }
        int k = (singleR == 0) ? 1 : 0;
        uint32_t domK = getRowDom(baseB, k);
        while (domK) {
          uint32_t bit = domK & -domK;
          domK ^= bit;
          int c = __builtin_ctz(bit);
          s.cur[k] = c;
          uint64_t nb[3] = {baseB[0], baseB[1], baseB[2]};
          placeQueen(nb, k, c);
          for (int r = 0; r < c; ++r) clearRowBit(nb, r, k);
          runSwar(s, nb, baseRemCols ^ bit, remRows - 1);
        }
        handledSym = true;
      }
    } else {
      bool isR180 = true;
      bool isR90 = true;
      for (int r = 0; r < n; ++r) {
        int c = fixedCol[r];
        if (c < 0) {
          if (fixedCol[M - r] != -1) { isR180 = false; break; }
        } else {
          if (fixedCol[M - r] != M - c) { isR180 = false; break; }
          if (fixedCol[c] != M - r) isR90 = false;
        }
      }
      if (isR180 && !isR90) {
        s.mode = SymMode::kRot180;
        int r0 = 0;
        while (fixedCol[r0] >= 0) ++r0;
        s.symArg0 = r0;
        uint32_t dom0 = getRowDom(b, r0);
        while (dom0) {
          uint32_t bit = dom0 & -dom0;
          dom0 ^= bit;
          int c = __builtin_ctz(bit);
          s.symArg1 = c;
          s.cur[r0] = c;
          uint64_t nb[3] = {b[0], b[1], b[2]};
          placeQueen(nb, r0, c);
          maskRowDom(nb, M - r0, (1u << (M - c + 1)) - 1u);
          runSwar(s, nb, remCols ^ bit, remRows - 1);
        }
        handledSym = true;
      }
    }
  }

  if (!handledSym) {
    runSwar(s, b, remCols, remRows);
  }

  if (s.count == 0) return {};

  std::vector<std::vector<int>> ans(s.count);
  auto* dst = ans.data();
  int tmp[12];
  const int inStack = (s.count <= kCompactCap) ? s.count : kCompactCap;
  for (int i = 0; i < inStack; ++i) {
    uint64_t v = s.compact[i];
    for (int r = 0; r < n; ++r) {
      tmp[r] = static_cast<int>(v & 0xFu);
      v >>= 4;
    }
    *dst++ = std::vector<int>(tmp, tmp + n);
  }
  for (uint64_t v : s.extra) {
    for (int r = 0; r < n; ++r) {
      tmp[r] = static_cast<int>(v & 0xFu);
      v >>= 4;
    }
    *dst++ = std::vector<int>(tmp, tmp + n);
  }

  return ans;
}
