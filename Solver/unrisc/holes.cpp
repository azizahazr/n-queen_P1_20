// Holes N-Queens (Solver/unrisc/holes.cpp)
// Lean Adaptive Two-Mode SWAR Architecture:
//   0. Fast Validation + Startup Transpose + Initial SWAR Unit Propagation
//      + Bitwise Kuhn Bipartite Matching + Zero-Overhead H==0 Fast-Path
//   1. Mode 1 (Sparse/Balanced Holes, H <= 13%): Full D4 Zero-Overhead SWAR
//      + Root Single-Orientation Hole Injection + 8-bit Leaf aliveMask Filtering & Fused Emission
//   2. Mode 2 (Dense/Constrained/Symmetric Holes): Direct SWAR Dual-MRV (Row & Col MRV=2)
//      + Center-Weighted Heuristic + Full D4 Subgroup Symmetry Breaking
//   3. Memory: Stack-Allocated uint8_t[14200][12] Buffer (0 .bss, 0 heap during DFS)
//      + Single Exact Vector Allocation (achieving theoretical sbrk heap floor).
#include <cstdlib>
#include <cstdint>
#include <string>
#include <vector>
#include "nqueens.h"

namespace {

constexpr int kCount[13] = {1, 1, 0, 0, 2, 10, 4, 40, 92, 352, 724, 2680, 14200};

constexpr uint64_t kL1       = 0x0001000100010001ULL;
constexpr uint64_t kH1       = 0x8000800080008000ULL;
constexpr uint64_t kAct      = 0x4000400040004000ULL;
constexpr uint64_t kSentLane = 0x7000ULL;
constexpr int kMaxSolutions  = 14200;
constexpr int kMode1MaxPct   = 13;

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

inline void clearRowBit(uint64_t (&b)[3], int r, int col) {
  b[r >> 2] &= ~(1ULL << ((r & 3) * 16 + col));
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

inline uint32_t bitReverse(uint32_t m, int n) {
  uint32_t rev = 0;
  for (int i = 0; i < n; ++i) {
    if ((m >> i) & 1u) rev |= (1u << (n - 1 - i));
  }
  return rev;
}

enum class DirectMode : uint8_t {
  kNone = 0,
  kLeafD4,
  kSingleOrient,
  kNormDirectD4,
  kFullD4,
  kFlipH,
  kTransT,
  kRot180,
  kRot90
};

struct SearchCtx {
  int n;
  int M;
  DirectMode mode;
  int symArg0;
  int symArg1;
  int cur[12];
  int count;
  uint8_t (*sols)[12];
  std::vector<int>* dst;
  uint8_t cellAlive[12][12];

  inline void pushCols(const int* a) {
    uint8_t* out = sols[count++];
    for (int r = 0; r < n; ++r) out[r] = static_cast<uint8_t>(a[r]);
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

void emitD4Alive(SearchCtx& s, uint8_t alive) {
  const int n = s.n;
  const int M = s.M;
  const int c0 = s.symArg0;
  const int* cur = s.cur;

  if (c0 > 0) {
    const bool tie180 = (cur[M] == M - c0);
    const bool tie90  = (cur[M - c0] == 0);
    const bool tie270 = (cur[c0] == M);
    if (__builtin_expect(tie180 | tie90 | tie270, 0)) {
      int t3[12], t5[12], t6[12];
      for (int r = 0; r < n; ++r) {
        int c = cur[r], mr = M - r, mc = M - c;
        t3[mr] = mc;
        t5[c]  = mr;
        t6[mc] = r;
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
      if (eq90) alive &= 0x03u;
      else if (eq180) alive &= 0x33u;
      if (!alive) return;
    }
  }

  auto* sols = s.sols;
  if (alive == 0xFFu) {
    uint8_t (*p)[12] = &sols[s.count];
    s.count += 8;
    for (int r = 0; r < n; ++r) {
      int c = cur[r], mr = M - r, mc = M - c;
      p[0][r]  = static_cast<uint8_t>(c);
      p[1][r]  = static_cast<uint8_t>(mc);
      p[2][mr] = static_cast<uint8_t>(c);
      p[3][mr] = static_cast<uint8_t>(mc);
      p[4][c]  = static_cast<uint8_t>(r);
      p[5][c]  = static_cast<uint8_t>(mr);
      p[6][mc] = static_cast<uint8_t>(r);
      p[7][mc] = static_cast<uint8_t>(mr);
    }
    return;
  }

  if (alive & 0x01u) {
    uint8_t* out = sols[s.count++];
    for (int r = 0; r < n; ++r) out[r] = static_cast<uint8_t>(cur[r]);
  }
  if (alive & 0x02u) {
    uint8_t* out = sols[s.count++];
    for (int r = 0; r < n; ++r) out[r] = static_cast<uint8_t>(M - cur[r]);
  }
  if ((alive & 0x0Cu) == 0x0Cu) {
    uint8_t* o2 = sols[s.count++];
    uint8_t* o3 = sols[s.count++];
    for (int r = 0; r < n; ++r) {
      int c = cur[r], mr = M - r;
      o2[mr] = static_cast<uint8_t>(c);
      o3[mr] = static_cast<uint8_t>(M - c);
    }
  } else {
    if (alive & 0x04u) {
      uint8_t* out = sols[s.count++];
      for (int r = 0; r < n; ++r) out[M - r] = static_cast<uint8_t>(cur[r]);
    }
    if (alive & 0x08u) {
      uint8_t* out = sols[s.count++];
      for (int r = 0; r < n; ++r) out[M - r] = static_cast<uint8_t>(M - cur[r]);
    }
  }
  if ((alive & 0x30u) == 0x30u) {
    uint8_t* o4 = sols[s.count++];
    uint8_t* o5 = sols[s.count++];
    for (int r = 0; r < n; ++r) {
      int c = cur[r];
      o4[c] = static_cast<uint8_t>(r);
      o5[c] = static_cast<uint8_t>(M - r);
    }
  } else {
    if (alive & 0x10u) {
      uint8_t* out = sols[s.count++];
      for (int r = 0; r < n; ++r) out[cur[r]] = static_cast<uint8_t>(r);
    }
    if (alive & 0x20u) {
      uint8_t* out = sols[s.count++];
      for (int r = 0; r < n; ++r) out[cur[r]] = static_cast<uint8_t>(M - r);
    }
  }
  if ((alive & 0xC0u) == 0xC0u) {
    uint8_t* o6 = sols[s.count++];
    uint8_t* o7 = sols[s.count++];
    for (int r = 0; r < n; ++r) {
      int mc = M - cur[r];
      o6[mc] = static_cast<uint8_t>(r);
      o7[mc] = static_cast<uint8_t>(M - r);
    }
  } else {
    if (alive & 0x40u) {
      uint8_t* out = sols[s.count++];
      for (int r = 0; r < n; ++r) out[M - cur[r]] = static_cast<uint8_t>(r);
    }
    if (alive & 0x80u) {
      uint8_t* out = sols[s.count++];
      for (int r = 0; r < n; ++r) out[M - cur[r]] = static_cast<uint8_t>(M - r);
    }
  }
}

void onSolutionSlow(SearchCtx& s) {
  const int n = s.n;
  const int M = s.M;
  const int* cur = s.cur;

  switch (s.mode) {
    case DirectMode::kNormDirectD4: {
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
    case DirectMode::kFullD4: {
      emitD4Alive(s, 0xFFu);
      return;
    }
    case DirectMode::kSingleOrient: {
      emitD4Alive(s, static_cast<uint8_t>(1u << s.symArg1));
      return;
    }
    case DirectMode::kFlipH: {
      uint8_t* o0 = s.sols[s.count++];
      uint8_t* o1 = s.sols[s.count++];
      for (int r = 0; r < n; ++r) {
        int c = cur[r];
        o0[r] = static_cast<uint8_t>(c);
        o1[r] = static_cast<uint8_t>(M - c);
      }
      return;
    }
    case DirectMode::kTransT: {
      uint8_t* o0 = s.sols[s.count++];
      uint8_t* o1 = s.sols[s.count++];
      for (int r = 0; r < n; ++r) {
        int c = cur[r];
        o0[r] = static_cast<uint8_t>(c);
        o1[c] = static_cast<uint8_t>(r);
      }
      return;
    }
    case DirectMode::kRot180: {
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
    case DirectMode::kRot90: {
      const int c0 = s.symArg0;
      int t3[12], t5[12], t6[12];
      for (int r = 0; r < n; ++r) {
        int c = cur[r], mr = M - r, mc = M - c;
        t3[mr] = mc;
        t5[c]  = mr;
        t6[mc] = r;
      }
      if (c0 == 0) {
        s.pushCols(cur); s.pushCols(t5); s.pushCols(t3); s.pushCols(t6);
        return;
      }
      const bool tie180 = (cur[M] == M - c0);
      const bool tie90  = (cur[M - c0] == 0);
      const bool tie270 = (cur[c0] == M);
      bool eq180 = false, eq90 = false;
      if (tie180) {
        int cmp = 0;
        for (int r = 0; r < n; ++r) {
          if (t3[r] != cur[r]) { cmp = (t3[r] < cur[r]) ? -1 : 1; break; }
        }
        if (cmp < 0) return;
        if (cmp == 0) eq180 = true;
      }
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
        s.pushCols(cur);
      } else if (eq180) {
        s.pushCols(cur); s.pushCols(t5);
      } else {
        s.pushCols(cur); s.pushCols(t5); s.pushCols(t3); s.pushCols(t6);
      }
      return;
    }
    default: return;
  }
}

inline void onSolution(SearchCtx& s) {
  switch (s.mode) {
    case DirectMode::kNone:
      s.pushCols(s.cur);
      return;
    case DirectMode::kLeafD4: {
      const int n = s.n;
      uint8_t al = 0xFFu;
      for (int r = 0; r < n; ++r) al &= s.cellAlive[r][s.cur[r]];
      if (al) emitD4Alive(s, al);
      return;
    }
    case DirectMode::kNormDirectD4: {
      const int c0 = s.symArg0;
      const int M = s.M;
      if (c0 == 0 || __builtin_expect((s.cur[M] != M - c0) & (s.cur[M - c0] != 0) & (s.cur[c0] != M), 1)) {
        directEmitAll8(s.cur, s.n, M, s.dst);
        return;
      }
      break;
    }
    case DirectMode::kSingleOrient: {
      const int c0 = s.symArg0;
      const int M = s.M;
      if (c0 == 0 || __builtin_expect((s.cur[M] != M - c0) & (s.cur[M - c0] != 0) & (s.cur[c0] != M), 1)) {
        const int n = s.n;
        const int* cur = s.cur;
        uint8_t* out = s.sols[s.count++];
        switch (s.symArg1) {
          case 0: for (int r = 0; r < n; ++r) out[r] = static_cast<uint8_t>(cur[r]); return;
          case 1: for (int r = 0; r < n; ++r) out[r] = static_cast<uint8_t>(M - cur[r]); return;
          case 2: for (int r = 0; r < n; ++r) out[M - r] = static_cast<uint8_t>(cur[r]); return;
          case 3: for (int r = 0; r < n; ++r) out[M - r] = static_cast<uint8_t>(M - cur[r]); return;
          case 4: for (int r = 0; r < n; ++r) out[cur[r]] = static_cast<uint8_t>(r); return;
          case 5: for (int r = 0; r < n; ++r) out[cur[r]] = static_cast<uint8_t>(M - r); return;
          case 6: for (int r = 0; r < n; ++r) out[M - cur[r]] = static_cast<uint8_t>(r); return;
          case 7: for (int r = 0; r < n; ++r) out[M - cur[r]] = static_cast<uint8_t>(M - r); return;
        }
      }
      break;
    }
    default: break;
  }
  onSolutionSlow(s);
}

// ---- Lean Pure-Register SWAR Solvers (swar2 for N<=8, swar3 for N=9..12) ---------------------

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

    int bestScore = 9999;
    const int M = s.M;
    const int weight = (s.mode == DirectMode::kNone || s.mode == DirectMode::kSingleOrient) ? 6 : 8;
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

// ---- Fast-Path Normal D4 (H == 0) ------------------------------------------------------------

std::vector<std::vector<int>> solveNormalZeroHoles(int n) {
  std::vector<std::vector<int>> ans(kCount[n]);
  SearchCtx s;
  s.n = n;
  s.M = n - 1;
  s.mode = DirectMode::kNormDirectD4;
  s.dst = ans.data();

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

// ---- Initial Unit Propagation + Bitwise Kuhn Hall-Marriage Feasibility Check ----------------

bool initialPropagateAndCheck(
    int n, uint64_t (&b)[3], uint32_t& remCols, int& remRows, int (&cur)[12], int& placed, int& minDomOut) {
  placed = 0;
  while (true) {
    if ((zeroLanes(b[0]) | zeroLanes(b[1]) | zeroLanes(b[2])) != 0) return false;
    if (remRows == 0) { minDomOut = 0; return true; }

    uint64_t c1_0 = b[0] & (b[0] - kL1);
    uint64_t c1_1 = b[1] & (b[1] - kL1);
    uint64_t c1_2 = b[2] & (b[2] - kL1);

    uint64_t z0 = zeroLanes(c1_0);
    if (z0 != 0) {
      int l = __builtin_ctzll(z0) >> 4;
      int c = __builtin_ctz(static_cast<uint32_t>(b[0] >> (l * 16)));
      cur[l] = c; remCols ^= (1u << c); --remRows; ++placed;
      placeQueen(b, l, c);
      continue;
    }
    uint64_t z1 = zeroLanes(c1_1);
    if (z1 != 0) {
      int l = __builtin_ctzll(z1) >> 4;
      int r = 4 + l;
      int c = __builtin_ctz(static_cast<uint32_t>(b[1] >> (l * 16)));
      cur[r] = c; remCols ^= (1u << c); --remRows; ++placed;
      placeQueen(b, r, c);
      continue;
    }
    uint64_t z2 = zeroLanes(c1_2);
    if (z2 != 0) {
      int l = __builtin_ctzll(z2) >> 4;
      int r = 8 + l;
      int c = __builtin_ctz(static_cast<uint32_t>(b[2] >> (l * 16)));
      cur[r] = c; remCols ^= (1u << c); --remRows; ++placed;
      placeQueen(b, r, c);
      continue;
    }

    uint64_t u01 = b[0] | b[1];
    uint64_t t01 = b[0] & b[1];
    uint64_t once4 = u01 | b[2];
    uint64_t twice4 = t01 | (u01 & b[2]);
    uint32_t o_lo = static_cast<uint32_t>(once4);
    uint32_t o_hi = static_cast<uint32_t>(once4 >> 32);
    uint32_t once2 = o_lo | o_hi;
    uint32_t o1 = once2 >> 16;
    uint32_t colOnce = (once2 | o1) & remCols;
    if (colOnce != remCols) return false;

    uint32_t t_lo = static_cast<uint32_t>(twice4);
    uint32_t t_hi = static_cast<uint32_t>(twice4 >> 32);
    uint32_t twice2 = t_lo | t_hi | (o_lo & o_hi);
    uint32_t colTwice = (twice2 | (twice2 >> 16) | (once2 & o1)) & remCols;
    uint32_t hidden = colOnce & ~colTwice;
    if (hidden != 0) {
      int c = __builtin_ctz(hidden);
      uint64_t colMask = kL1 << c;
      int r;
      if (b[0] & colMask) r = __builtin_ctzll(b[0] & colMask) >> 4;
      else if (b[1] & colMask) r = 4 + (__builtin_ctzll(b[1] & colMask) >> 4);
      else r = 8 + (__builtin_ctzll(b[2] & colMask) >> 4);
      cur[r] = c; remCols ^= (1u << c); --remRows; ++placed;
      placeQueen(b, r, c);
      continue;
    }
    break;
  }

  int activeRows[12], nAct = 0;
  uint32_t rowDom[12];
  int minDom = n;
  int colPop[12] = {0};

  for (int r = 0; r < n; ++r) {
    uint64_t lane = (b[r >> 2] >> ((r & 3) * 16)) & 0x7FFFu;
    if (lane & 0x4000u) continue;
    uint32_t d = static_cast<uint32_t>(lane);
    rowDom[r] = d;
    activeRows[nAct++] = r;
    int rp = __builtin_popcount(d);
    if (rp < minDom) minDom = rp;
    uint32_t tmp = d;
    while (tmp) {
      int c = __builtin_ctz(tmp);
      tmp &= tmp - 1;
      ++colPop[c];
    }
  }
  uint32_t rc = remCols;
  while (rc) {
    int c = __builtin_ctz(rc);
    rc &= rc - 1;
    if (colPop[c] < minDom) minDom = colPop[c];
  }
  minDomOut = minDom;

  int colOwner[12];
  for (int c = 0; c < n; ++c) colOwner[c] = -1;

  uint32_t usedCols = 0;
  int needAug[12], nNeed = 0;
  for (int i = 0; i < nAct; ++i) {
    int r = activeRows[i];
    uint32_t freeC = rowDom[r] & ~usedCols;
    if (freeC) {
      uint32_t bit = freeC & -freeC;
      usedCols |= bit;
      colOwner[__builtin_ctz(bit)] = r;
    } else {
      needAug[nNeed++] = r;
    }
  }

  auto aug = [&](auto& self, int r, uint32_t& vis) -> bool {
    uint32_t avail = rowDom[r] & ~vis;
    while (avail) {
      uint32_t bit = avail & -avail;
      avail ^= bit;
      vis |= bit;
      int c = __builtin_ctz(bit);
      if (colOwner[c] < 0 || self(self, colOwner[c], vis)) {
        colOwner[c] = r;
        return true;
      }
    }
    return false;
  };

  for (int i = 0; i < nNeed; ++i) {
    uint32_t vis = 0;
    if (!aug(aug, needAug[i], vis)) return false;
  }

  return true;
}

}  // namespace

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  if (n < 1 || n > 12 || static_cast<int>(grid.size()) != n) return {};

  const uint32_t full = (1u << n) - 1;
  const int M = n - 1;

  uint32_t freeMask[12];
  uint32_t freeMaskT[12] = {0};
  uint32_t colAny = 0;
  int totalHoles = 0;

  for (int r = 0; r < n; ++r) {
    const auto& row = grid[r];
    if (static_cast<int>(row.size()) != n) return {};
    uint32_t m = 0;
    for (int c = 0; c < n; ++c) {
      char ch = row[c];
      if (ch == '.') {
        m |= (1u << c);
        freeMaskT[c] |= (1u << r);
      } else if (ch == 'H') {
        ++totalHoles;
      } else {
        return {};
      }
    }
    if (!m) return {};
    freeMask[r] = m;
    colAny |= m;
  }
  if (colAny != full) return {};

  if (n == 1) {
    int z = 0;
    return {std::vector<int>(&z, &z + 1)};
  }
  if (n <= 3) return {};

  if (totalHoles == 0) {
    return solveNormalZeroHoles(n);
  }

  int origMinRowPop = n, origMinColPop = n;
  for (int i = 0; i < n; ++i) {
    int rp = __builtin_popcount(freeMask[i]);
    int cp = __builtin_popcount(freeMaskT[i]);
    if (rp < origMinRowPop) origMinRowPop = rp;
    if (cp < origMinColPop) origMinColPop = cp;
  }
  const bool wantTranspose = (origMinColPop < origMinRowPop);
  const uint32_t (&workMask)[12] = wantTranspose ? freeMaskT : freeMask;

  uint64_t propB[3] = {0, 0, 0};
  for (int r = 0; r < 12; ++r) {
    uint64_t lv = (r < n) ? static_cast<uint64_t>(workMask[r]) : kSentLane;
    propB[r >> 2] |= lv << ((r & 3) * 16);
  }
  uint32_t propRemCols = full;
  int propRemRows = n;
  int propCur[12] = {0};
  int initialPlaced = 0;
  int minDom = n;

  if (!initialPropagateAndCheck(n, propB, propRemCols, propRemRows, propCur, initialPlaced, minDom)) {
    return {};
  }

  if (propRemRows == 0) {
    if (!wantTranspose) {
      return {std::vector<int>(propCur, propCur + n)};
    }
    int out[12];
    for (int r = 0; r < n; ++r) out[propCur[r]] = r;
    return {std::vector<int>(out, out + n)};
  }

  uint32_t revMask[12];
  for (int r = 0; r < n; ++r) revMask[r] = bitReverse(freeMask[r], n);

  bool symH = true, symV = true, symT = true, symR180 = true, symR90 = true, symA = true;
  for (int r = 0; r < n; ++r) {
    if (freeMask[r] != revMask[r]) symH = false;
    if (freeMask[r] != freeMask[M - r]) symV = false;
    if (freeMask[r] != freeMaskT[r]) symT = false;
    if (freeMask[M - r] != revMask[r]) symR180 = false;
  }
  for (int r = 0; r < n; ++r) {
    if (freeMask[r] != bitReverse(freeMaskT[r], n)) symR90 = false;
    if (freeMask[r] != bitReverse(freeMaskT[M - r], n)) symA = false;
  }
  const bool isFullD4 = symH && symT;

  // Stack-allocated solution buffer (170.4 KB on 1 MB stack -> 0 .bss, 0 sbrk heap!)
  uint8_t solsBuf[kMaxSolutions][12];

  SearchCtx s;
  s.n = n;
  s.M = M;
  s.count = 0;
  s.sols = solsBuf;
  s.dst = nullptr;

  bool unpackTranspose = false;
  bool unpackFlipH = false;

  // Case A: Grid is Full-D4 invariant -> 8x speedup + 100% hole pruning at depth 0
  if (isFullD4) {
    s.mode = DirectMode::kFullD4;
    uint64_t init[3] = {0, 0, 0};
    for (int r = 0; r < 12; ++r) {
      uint64_t lv = (r < n) ? static_cast<uint64_t>(freeMask[r]) : kSentLane;
      init[r >> 2] |= lv << ((r & 3) * 16);
    }

    if (freeMask[0] & 1u) {
      s.symArg0 = 0;
      s.cur[0] = 0;
      uint64_t baseC1[3] = {
          (init[0] & kTab.atk[0][0][0]) | kTab.sent[0][0],
          init[1] & kTab.atk[0][0][1],
          init[2] & kTab.atk[0][0][2],
      };
      for (int c1 = 2; c1 <= n - 2; ++c1) {
        if (((baseC1[0] >> (16 + c1)) & 1u) == 0) continue;
        s.cur[1] = c1;
        uint64_t b[3] = {
            (baseC1[0] & kTab.atk[1][c1][0]) | kTab.sent[1][0],
            baseC1[1] & kTab.atk[1][c1][1],
            baseC1[2] & kTab.atk[1][c1][2],
        };
        for (int r = 2; r < c1; ++r) clearRowBit(b, r, 1);
        runSwar(s, b, full ^ 1u ^ (1u << c1), n - 2);
      }
    }

    const int maxC0 = (n - 2) / 2;
    for (int c0 = 1; c0 <= maxC0; ++c0) {
      if (((freeMask[0] >> c0) & 1u) == 0) continue;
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
  }
  // Case B (Mode 1): Sparse & balanced holes -> Zero-Overhead D4 SWAR + Root Hole Injection + Leaf aliveMask
  else if (initialPlaced == 0 && totalHoles * 100 <= kMode1MaxPct * n * n && minDom >= n - 4) {
    uint64_t freeT[8][3] = {};
    for (int r = 0; r < 12; ++r) {
      int w = r >> 2;
      int sh = (r & 3) * 16;
      for (int k = 0; k < 8; ++k) freeT[k][w] |= kSentLane << sh;
      if (r >= n) continue;
      int mr = M - r;
      for (int c = 0; c < n; ++c) {
        int mc = M - c;
        uint8_t al = 0;
        if ((freeMask[r]  >> c)  & 1u) al |= 0x01u;
        if ((freeMask[r]  >> mc) & 1u) al |= 0x02u;
        if ((freeMask[mr] >> c)  & 1u) al |= 0x04u;
        if ((freeMask[mr] >> mc) & 1u) al |= 0x08u;
        if ((freeMask[c]  >> r)  & 1u) al |= 0x10u;
        if ((freeMask[c]  >> mr) & 1u) al |= 0x20u;
        if ((freeMask[mc] >> r)  & 1u) al |= 0x40u;
        if ((freeMask[mc] >> mr) & 1u) al |= 0x80u;
        s.cellAlive[r][c] = al;
        for (int k = 0; k < 8; ++k) {
          if ((al >> k) & 1u) freeT[k][w] |= (1ULL << (sh + c));
        }
      }
    }

    uint64_t init[3] = {0, 0, 0};
    for (int w = 0; w < 3; ++w) {
      uint64_t anyF = 0;
      for (int k = 0; k < 8; ++k) anyF |= freeT[k][w] & 0x0FFF0FFF0FFF0FFFULL;
      for (int lane = 0; lane < 4; ++lane) {
        int r = (w << 2) + lane;
        if (r >= n) anyF |= kSentLane << (lane * 16);
      }
      init[w] = anyF;
    }

    // D4 Case 1: Corner queen at (0, 0)
    uint8_t aliveCorner = s.cellAlive[0][0];
    if (aliveCorner != 0) {
      s.symArg0 = 0;
      s.cur[0] = 0;
      uint64_t baseC1[3] = {
          (init[0] & kTab.atk[0][0][0]) | kTab.sent[0][0],
          init[1] & kTab.atk[0][0][1],
          init[2] & kTab.atk[0][0][2],
      };
      for (int c1 = 2; c1 <= n - 2; ++c1) {
        uint8_t al1 = aliveCorner & s.cellAlive[1][c1];
        if (!al1) continue;
        s.cur[1] = c1;
        uint64_t b[3] = {
            (baseC1[0] & kTab.atk[1][c1][0]) | kTab.sent[1][0],
            baseC1[1] & kTab.atk[1][c1][1],
            baseC1[2] & kTab.atk[1][c1][2],
        };
        for (int r = 2; r < c1; ++r) clearRowBit(b, r, 1);
        if ((al1 & (al1 - 1)) == 0) {
          int k = __builtin_ctz(al1);
          s.mode = DirectMode::kSingleOrient;
          s.symArg1 = k;
          b[0] &= freeT[k][0]; b[1] &= freeT[k][1]; b[2] &= freeT[k][2];
        } else {
          s.mode = DirectMode::kLeafD4;
        }
        runSwar(s, b, full ^ 1u ^ (1u << c1), n - 2);
      }
    }

    // D4 Case 2: Non-corner queen at (0, c0)
    const int maxC0 = (n - 2) / 2;
    for (int c0 = 1; c0 <= maxC0; ++c0) {
      uint8_t al0 = s.cellAlive[0][c0];
      if (!al0) continue;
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
      if ((al0 & (al0 - 1)) == 0) {
        int k = __builtin_ctz(al0);
        s.mode = DirectMode::kSingleOrient;
        s.symArg1 = k;
        b[0] &= freeT[k][0]; b[1] &= freeT[k][1]; b[2] &= freeT[k][2];
      } else {
        s.mode = DirectMode::kLeafD4;
      }
      runSwar(s, b, full ^ (1u << c0), n - 1);
    }
  }
  // Case C (Mode 2): Direct SWAR Dual-MRV + Subgroup Symmetry Breaking / Startup Transpose
  else {
    if (initialPlaced == 0 && (symR90 || symH || symV || symT || symA || symR180)) {
      if (symR90) {
        s.mode = DirectMode::kRot90;
        uint64_t init[3] = {0, 0, 0};
        for (int r = 0; r < 12; ++r) {
          uint64_t lv = (r < n) ? static_cast<uint64_t>(freeMask[r]) : kSentLane;
          init[r >> 2] |= lv << ((r & 3) * 16);
        }
        if (freeMask[0] & 1u) {
          s.symArg0 = 0;
          s.cur[0] = 0;
          uint64_t b[3] = {
              (init[0] & kTab.atk[0][0][0]) | kTab.sent[0][0],
              init[1] & kTab.atk[0][0][1],
              init[2] & kTab.atk[0][0][2],
          };
          runSwar(s, b, full ^ 1u, n - 1);
        }
        for (int c0 = 1; c0 <= M - 1; ++c0) {
          if (((freeMask[0] >> c0) & 1u) == 0) continue;
          s.symArg0 = c0;
          s.cur[0] = c0;
          uint64_t b[3] = {
              (init[0] & kTab.atk[0][c0][0]) | kTab.sent[0][0],
              init[1] & kTab.atk[0][c0][1],
              init[2] & kTab.atk[0][c0][2],
          };
          clearRowBit(b, 0, 0);
          for (int r = M - c0 + 1; r <= M; ++r) clearRowBit(b, r, 0);
          for (int r = 0; r < c0; ++r) clearRowBit(b, r, M);
          clearRowBit(b, M, M);
          uint32_t botAllow = ((1u << (M - c0 + 1)) - 1u) ^ 1u;
          maskRowDom(b, M, botAllow);
          runSwar(s, b, full ^ (1u << c0), n - 1);
        }
      } else if (symH || symV) {
        unpackTranspose = !symH && symV;
        const uint32_t (&mSrc)[12] = unpackTranspose ? freeMaskT : freeMask;
        s.mode = DirectMode::kFlipH;
        uint64_t init[3] = {0, 0, 0};
        for (int r = 0; r < 12; ++r) {
          uint64_t lv = (r < n) ? static_cast<uint64_t>(mSrc[r]) : kSentLane;
          init[r >> 2] |= lv << ((r & 3) * 16);
        }
        const int half = n / 2;
        {
          uint64_t b[3] = {init[0], init[1], init[2]};
          maskRowDom(b, 0, (1u << half) - 1u);
          runSwar(s, b, full, n);
        }
        if ((n & 1) && ((mSrc[0] >> half) & 1u)) {
          s.cur[0] = half;
          uint64_t b[3] = {
              (init[0] & kTab.atk[0][half][0]) | kTab.sent[0][0],
              init[1] & kTab.atk[0][half][1],
              init[2] & kTab.atk[0][half][2],
          };
          maskRowDom(b, 1, (1u << half) - 1u);
          runSwar(s, b, full ^ (1u << half), n - 1);
        }
      } else if (symT || symA) {
        unpackFlipH = !symT && symA;
        const uint32_t (&mSrc)[12] = unpackFlipH ? revMask : freeMask;
        s.mode = DirectMode::kTransT;
        uint64_t init[3] = {0, 0, 0};
        for (int r = 0; r < 12; ++r) {
          uint64_t lv = (r < n) ? static_cast<uint64_t>(mSrc[r]) : kSentLane;
          init[r >> 2] |= lv << ((r & 3) * 16);
        }
        if (mSrc[0] & 1u) {
          s.cur[0] = 0;
          uint64_t base[3] = {
              (init[0] & kTab.atk[0][0][0]) | kTab.sent[0][0],
              init[1] & kTab.atk[0][0][1],
              init[2] & kTab.atk[0][0][2],
          };
          for (int c1 = 2; c1 <= M - 1; ++c1) {
            if (((mSrc[1] >> c1) & 1u) == 0) continue;
            s.cur[1] = c1;
            uint64_t b[3] = {
                (base[0] & kTab.atk[1][c1][0]) | kTab.sent[1][0],
                base[1] & kTab.atk[1][c1][1],
                base[2] & kTab.atk[1][c1][2],
            };
            for (int r = 2; r < c1; ++r) clearRowBit(b, r, 1);
            runSwar(s, b, full ^ 1u ^ (1u << c1), n - 2);
          }
        }
        for (int c0 = 1; c0 <= M - 1; ++c0) {
          if (((mSrc[0] >> c0) & 1u) == 0) continue;
          s.cur[0] = c0;
          uint64_t b[3] = {
              (init[0] & kTab.atk[0][c0][0]) | kTab.sent[0][0],
              init[1] & kTab.atk[0][c0][1],
              init[2] & kTab.atk[0][c0][2],
          };
          for (int r = 1; r <= c0; ++r) clearRowBit(b, r, 0);
          runSwar(s, b, full ^ (1u << c0), n - 1);
        }
      } else {
        s.mode = DirectMode::kRot180;
        s.symArg0 = 0;
        uint64_t init[3] = {0, 0, 0};
        for (int r = 0; r < 12; ++r) {
          uint64_t lv = (r < n) ? static_cast<uint64_t>(freeMask[r]) : kSentLane;
          init[r >> 2] |= lv << ((r & 3) * 16);
        }
        uint32_t dom0 = freeMask[0];
        while (dom0) {
          uint32_t bit = dom0 & -dom0;
          dom0 ^= bit;
          int c = __builtin_ctz(bit);
          s.symArg1 = c;
          s.cur[0] = c;
          uint64_t b[3] = {
              (init[0] & kTab.atk[0][c][0]) | kTab.sent[0][0],
              init[1] & kTab.atk[0][c][1],
              init[2] & kTab.atk[0][c][2],
          };
          maskRowDom(b, M, (1u << (M - c + 1)) - 1u);
          runSwar(s, b, full ^ bit, n - 1);
        }
      }
    } else {
      unpackTranspose = wantTranspose;
      s.mode = DirectMode::kNone;
      for (int r = 0; r < n; ++r) s.cur[r] = propCur[r];
      runSwar(s, propB, propRemCols, propRemRows);
    }
  }

  const int cnt = s.count;
  if (cnt == 0) return {};

  std::vector<std::vector<int>> ans(cnt);
  auto* dst = ans.data();

  if (!unpackTranspose && !unpackFlipH) {
    for (int i = 0; i < cnt; ++i) {
      const uint8_t* p = solsBuf[i];
      *dst++ = std::vector<int>(p, p + n);
    }
  } else if (unpackTranspose) {
    int tmp[12];
    for (int i = 0; i < cnt; ++i) {
      const uint8_t* p = solsBuf[i];
      for (int r = 0; r < n; ++r) tmp[p[r]] = r;
      *dst++ = std::vector<int>(tmp, tmp + n);
    }
  } else {
    int tmp[12];
    for (int i = 0; i < cnt; ++i) {
      const uint8_t* p = solsBuf[i];
      for (int r = 0; r < n; ++r) tmp[r] = M - static_cast<int>(p[r]);
      *dst++ = std::vector<int>(tmp, tmp + n);
    }
  }

  return ans;
}
