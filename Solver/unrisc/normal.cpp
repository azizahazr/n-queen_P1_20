
#include <cstdlib>
#include <cstdint>
#include <vector>
#include "nqueens.h"

namespace {

constexpr int kCount[13] = {1, 1, 0, 0, 2, 10, 4, 40, 92, 352, 724, 2680, 14200};

constexpr uint64_t kL1       = 0x0001000100010001ULL;
constexpr uint64_t kH1       = 0x8000800080008000ULL;
constexpr uint64_t kAct      = 0x4000400040004000ULL;
constexpr uint64_t kSentLane = 0x7000ULL;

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

struct Ctx {
  int n;
  int M;
  int c0; // 0 for Case 1 (corner), >= 1 for Case 2 (non-corner)
  int cur[12];
  std::vector<int>* dst;
};

inline void emitAll8(const int* cur, int n, int M, std::vector<int>*& dst) {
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

void emitTieSlow(Ctx& s) {
  const int n = s.n;
  const int M = s.M;
  const int c0 = s.c0;
  const int* cur = s.cur;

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
}

inline void emitLeaf(Ctx& s) {
  const int c0 = s.c0;
  if (c0 == 0) {
    emitAll8(s.cur, s.n, s.M, s.dst);
    return;
  }
  const int M = s.M;
  if (__builtin_expect((s.cur[M] != M - c0) & (s.cur[M - c0] != 0) & (s.cur[c0] != M), 1)) {
    emitAll8(s.cur, s.n, M, s.dst);
    return;
  }
  emitTieSlow(s);
}

inline void solveLast3(Ctx& s, int r0, uint32_t d0, int r1, uint32_t d1, int r2, uint32_t d2, uint32_t remCols) {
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
        emitLeaf(s);
      }
    } while (v1);
  }
}

inline void solveLast2(Ctx& s, int rA, uint32_t domA, int rB, uint32_t domB, uint32_t remCols) {
  if (((domA | domB) & remCols) != remCols) return;
  const int dr = rB - rA;
  while (domA) {
    uint32_t bitA = domA & -domA;
    domA ^= bitA;
    uint32_t bitB = remCols ^ bitA;
    if ((domB & bitB) && !(bitB & ((bitA << dr) | (bitA >> dr)))) {
      s.cur[rA] = __builtin_ctz(bitA);
      s.cur[rB] = __builtin_ctz(bitB);
      emitLeaf(s);
    }
  }
}

// 2-word SWAR solver for N = 4..8
void swar2(Ctx& s, uint64_t b0, uint64_t b1, uint32_t remCols, int remRows) {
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
        if (d0 & remCols) { s.cur[r0] = __builtin_ctz(remCols); emitLeaf(s); }
      } else emitLeaf(s);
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
      int sc = __builtin_popcount(dom) * 8 + std::abs(2 * l - M);
      if (sc < bestScore) { bestScore = sc; bestR = l; bestDom = dom; }
    }
    uint64_t a1 = ~b1 & kAct;
    while (a1) {
      int l = __builtin_ctzll(a1) >> 4;
      a1 &= a1 - 1;
      int r = 4 + l;
      uint32_t dom = static_cast<uint32_t>(b1 >> (l * 16)) & 0xFFFu;
      int sc = __builtin_popcount(dom) * 8 + std::abs(2 * r - M);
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

// 3-word SWAR solver for N = 9..12
void swar3(Ctx& s, uint64_t b0, uint64_t b1, uint64_t b2, uint32_t remCols, int remRows) {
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
        if (d0 & remCols) { s.cur[r0] = __builtin_ctz(remCols); emitLeaf(s); }
      } else emitLeaf(s);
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

    // Center-first Row MRV=2 (check b1 rows 4..7 first!)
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

    // Center-weighted MRV fallback for MRV >= 3
    int bestScore = 9999;
    const int M = s.M;
    uint64_t a1 = ~b1 & kAct;
    while (a1) {
      int l = __builtin_ctzll(a1) >> 4;
      a1 &= a1 - 1;
      int r = 4 + l;
      uint32_t dom = static_cast<uint32_t>(b1 >> (l * 16)) & 0xFFFu;
      int sc = __builtin_popcount(dom) * 8 + std::abs(2 * r - M);
      if (sc < bestScore) { bestScore = sc; bestR = r; bestDom = dom; }
    }
    uint64_t a0 = ~b0 & kAct;
    while (a0) {
      int l = __builtin_ctzll(a0) >> 4;
      a0 &= a0 - 1;
      uint32_t dom = static_cast<uint32_t>(b0 >> (l * 16)) & 0xFFFu;
      int sc = __builtin_popcount(dom) * 8 + std::abs(2 * l - M);
      if (sc < bestScore) { bestScore = sc; bestR = l; bestDom = dom; }
    }
    uint64_t a2 = ~b2 & kAct;
    while (a2) {
      int l = __builtin_ctzll(a2) >> 4;
      a2 &= a2 - 1;
      int r = 8 + l;
      uint32_t dom = static_cast<uint32_t>(b2 >> (l * 16)) & 0xFFFu;
      int sc = __builtin_popcount(dom) * 8 + std::abs(2 * r - M);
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

inline void clearBitInRow(uint64_t (&b)[3], int r, int col) {
  b[r >> 2] &= ~(1ULL << ((r & 3) * 16 + col));
}

}  // namespace

std::vector<std::vector<int>> solveNQueens(int n) {
  if (n < 1 || n > 12) return {};
  if (n == 1) {
    int z = 0;
    return {std::vector<int>(&z, &z + 1)};
  }
  if (n <= 3) return {};

  std::vector<std::vector<int>> ans(kCount[n]);
  Ctx s;
  s.n = n;
  s.M = n - 1;
  s.dst = ans.data();

  const uint32_t full = (1u << n) - 1;
  const int M = n - 1;

  uint64_t init[3] = {0, 0, 0};
  for (int r = 0; r < 12; ++r) {
    uint64_t laneVal = (r < n) ? static_cast<uint64_t>(full) : kSentLane;
    init[r >> 2] |= laneVal << ((r & 3) * 16);
  }

  // Case 1: Corner queen at (0, 0), row 1 at c1 in [2, n - 2], col 1 forbidden in rows [2, c1 - 1]
  s.c0 = 0;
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
    for (int r = 2; r < c1; ++r) clearBitInRow(b, r, 1);
    uint32_t remCols = full ^ 1u ^ (1u << c1);
    if (n <= 8) swar2(s, b[0], b[1], remCols, n - 2);
    else swar3(s, b[0], b[1], b[2], remCols, n - 2);
  }

  // Case 2: No corner queen, row 0 at c0 in [1, (n - 2) / 2]
  const int maxC0 = (n - 2) / 2;
  for (int c0 = 1; c0 <= maxC0; ++c0) {
    s.c0 = c0;
    s.cur[0] = c0;
    uint64_t b[3] = {
        (init[0] & kTab.atk[0][c0][0]) | kTab.sent[0][0],
        init[1] & kTab.atk[0][c0][1],
        init[2] & kTab.atk[0][c0][2],
    };
    for (int r = 1; r <= c0; ++r) clearBitInRow(b, r, 0);
    for (int r = M - c0 + 1; r <= M; ++r) clearBitInRow(b, r, 0);
    for (int r = 1; r < c0; ++r) clearBitInRow(b, r, M);
    for (int r = M - c0; r <= M; ++r) clearBitInRow(b, r, M);
    uint64_t botAllow = ((1ULL << (M - c0 + 1)) - 1ULL) ^ ((1ULL << (c0 + 1)) - 1ULL);
    int wM = M >> 2;
    int shiftM = (M & 3) * 16;
    b[wM] &= ~(0xFFFULL << shiftM) | (botAllow << shiftM);

    uint32_t remCols = full ^ (1u << c0);
    if (n <= 8) swar2(s, b[0], b[1], remCols, n - 1);
    else swar3(s, b[0], b[1], b[2], remCols, n - 1);
  }

  return ans;
}
