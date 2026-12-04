#include <cstdint>
#include <string>
#include <utility>
#include <vector>
#include "nqueens.h"

namespace {

struct Core {
enum { kStageBytes = 16384 * 12 };
uint8_t gStage[kStageBytes];
std::vector<uint8_t> gExtra;
size_t gCnt = 0, gCapSols = 0;
int gW = 1;

inline void stageReset(int width) {
  gW = width;
  gCnt = 0;
  gCapSols = kStageBytes / static_cast<size_t>(width);
  gExtra.clear();
}
[[maybe_unused]] inline void stagePush(const int* s) {
  if (gCnt < gCapSols) {
    uint8_t* d = gStage + gCnt * gW;
    for (int i = 0; i < gW; ++i) d[i] = static_cast<uint8_t>(s[i]);
  } else {
    for (int i = 0; i < gW; ++i) gExtra.push_back(static_cast<uint8_t>(s[i]));
  }
  ++gCnt;
}
[[maybe_unused]] inline void stagePushBytes(const uint8_t* s) {
  if (gCnt < gCapSols) {
    uint8_t* d = gStage + gCnt * gW;
    for (int i = 0; i < gW; ++i) d[i] = s[i];
  } else {
    for (int i = 0; i < gW; ++i) gExtra.push_back(s[i]);
  }
  ++gCnt;
}
[[maybe_unused]] inline const uint8_t* stageAt(size_t i) {
  return i < gCapSols ? gStage + i * gW : gExtra.data() + (i - gCapSols) * gW;
}
[[maybe_unused]] std::vector<std::vector<int>> stageToColumns() {
  std::vector<std::vector<int>> ans;
  if (gCnt == 0) return ans;
  ans.reserve(gCnt);
  for (size_t i = 0; i < gCnt; ++i) {
    const uint8_t* p = stageAt(i);
    ans.emplace_back(p, p + gW);
  }
  return ans;
}

int nN, nM;
unsigned nAllow[12];
unsigned nBand;
int nCur[12];
bool nUseFilter = false;
unsigned nFilter[12];

inline bool lexLess(const int* a, const int* b, int n) {
  for (int i = 0; i < n; ++i)
    if (a[i] != b[i]) return a[i] < b[i];
  return false;
}
inline bool lexEq(const int* a, const int* b, int n) {
  for (int i = 0; i < n; ++i)
    if (a[i] != b[i]) return false;
  return true;
}

inline bool passesFilter(const int* s, int n) {
  if (!nUseFilter) return true;
  for (int r = 0; r < n; ++r)
    if (!((nFilter[r] >> s[r]) & 1u)) return false;
  return true;
}

void emitOrbit() {
  const int n = nN, M = nM;
  int img[8][12];
  for (int r = 0; r < n; ++r) {
    const int c = nCur[r];
    img[1][r] = M - c;
    img[2][M - r] = c;
    img[3][M - r] = M - c;
    img[4][c] = r;
    img[5][c] = M - r;
    img[6][M - c] = r;
    img[7][M - c] = M - r;
  }
  for (int t = 1; t < 8; ++t)
    if (lexLess(img[t], nCur, n)) return;
  const int* out[8];
  int ne = 0;
  out[ne++] = nCur;
  if (passesFilter(nCur, n)) stagePush(nCur);
  for (int t = 1; t < 8; ++t) {
    bool dup = false;
    for (int k = 0; k < ne; ++k)
      if (lexEq(img[t], out[k], n)) { dup = true; break; }
    if (dup) continue;
    out[ne++] = img[t];
    if (passesFilter(img[t], n)) stagePush(img[t]);
  }
}

void dfsNormal(int row, unsigned cols, unsigned d1, unsigned d2) {
  unsigned avail = nAllow[row] & ~(cols | d1 | d2);
  {
    const unsigned bl = nBand & ~cols;
    if ((bl & (bl - 1)) == 0) avail &= ~bl;
  }
  if (row == nN - 2) {
    const unsigned lastAllow = nAllow[nN - 1];
    while (avail) {
      const unsigned bit = avail & (0u - avail);
      avail ^= bit;
      const unsigned a2 = lastAllow & ~(cols | bit | ((d1 | bit) << 1) | ((d2 | bit) >> 1));
      if (a2) {
        nCur[row] = __builtin_ctz(bit);
        nCur[nN - 1] = __builtin_ctz(a2);
        emitOrbit();
      }
    }
    return;
  }
  while (avail) {
    const unsigned bit = avail & (0u - avail);
    avail ^= bit;
    nCur[row] = __builtin_ctz(bit);
    dfsNormal(row + 1, cols | bit, (d1 | bit) << 1, (d2 | bit) >> 1);
  }
}

void normalStageImpl(int n) {
  stageReset(n);
  nN = n;
  nM = n - 1;
  const unsigned full = (1u << n) - 1u;
  for (int c0 = 0; c0 <= (n - 1) / 2; ++c0) {
    for (int r = 0; r < n; ++r) nAllow[r] = full;
    if (c0 > 0) {
      const unsigned edge = 1u | (1u << nM);
      for (int r = 0; r < n; ++r)
        if (r < c0 || r > nM - c0) nAllow[r] &= ~edge;
    }
    unsigned bandLast = 0;
    for (int c = c0; c <= nM - c0; ++c) bandLast |= 1u << c;
    nAllow[nM] &= bandLast;
    nBand = bandLast;
    nAllow[0] = 1u << c0;
    nCur[0] = c0;
    const unsigned bit = 1u << c0;
    dfsNormal(1, bit, bit << 1, bit >> 1);
  }
}

[[maybe_unused]] void normalStageFiltered(int n, const unsigned* dom) {
  for (int r = 0; r < n; ++r) nFilter[r] = dom[r];
  nUseFilter = true;
  normalStageImpl(n);
  nUseFilter = false;
}
[[maybe_unused]] void normalStage(int n) {
  nUseFilter = false;
  normalStageImpl(n);
}

int eN;
unsigned eDom[12];
int eCur[12];

void dfsEngine(unsigned freeRows, unsigned cols, unsigned d1, unsigned d2) {
  if (freeRows == 0) {
    stagePush(eCur);
    return;
  }
  const int n = eN;
  int bestRow = -1, bestPop = 99;
  unsigned bestAvail = 0;
  for (unsigned fr = freeRows; fr; fr &= fr - 1) {
    const int r = __builtin_ctz(fr);
    const unsigned av = eDom[r] & ~(cols | (d1 >> r) | (d2 >> (n - 1 - r)));
    const int pc = __builtin_popcount(av);
    if (pc == 0) return;
    if (pc < bestPop) { bestPop = pc; bestRow = r; bestAvail = av; }
  }
  const unsigned rest = freeRows & ~(1u << bestRow);
  for (unsigned av = bestAvail; av; av &= av - 1) {
    const unsigned b = av & (0u - av);
    const int c = __builtin_ctz(b);
    eCur[bestRow] = c;
    dfsEngine(rest, cols | b, d1 | (1u << (bestRow + c)), d2 | (1u << (c - bestRow + n - 1)));
  }
}

  std::vector<std::vector<int>> run(int n, const std::vector<std::pair<int, int>>& preplaced) {
    if (n < 4 || n > 12) return {};
    if (preplaced.empty()) {
      normalStage(n);
      return stageToColumns();
    }
    const unsigned full = (1u << n) - 1u;
    unsigned cols = 0, d1 = 0, d2 = 0, freeRows = full;
    int fixedCol[12];
    for (int r = 0; r < n; ++r) fixedCol[r] = -1;
    for (const auto& q : preplaced) {
      const int r = q.first, c = q.second;
      if (r < 0 || r >= n || c < 0 || c >= n) return {};
      if (fixedCol[r] >= 0) {
        if (fixedCol[r] == c) continue;
        return {};
      }
      const unsigned cb = 1u << c, a = 1u << (r + c), b = 1u << (c - r + n - 1);
      if ((cols & cb) || (d1 & a) || (d2 & b)) return {};
      cols |= cb; d1 |= a; d2 |= b;
      freeRows &= ~(1u << r);
      fixedCol[r] = c;
    }
    eN = n;
    for (int r = 0; r < n; ++r) {
      eDom[r] = full;
      if (fixedCol[r] >= 0) eCur[r] = fixedCol[r];
    }
    stageReset(n);
    dfsEngine(freeRows, cols, d1, d2);
    return stageToColumns();
  }
};

}

std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) {
  Core core;
  return core.run(n, preplaced);
}
