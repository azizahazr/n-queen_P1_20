// Holes N-Queens: bitmask backtracking. Lubang hanya mengurangi kandidat per baris (serangan tetap menembus lubang).
#include <string>
#include <vector>
#include "nqueens.h"

namespace {
struct Ctx {
  int n;
  unsigned full;
  unsigned freeMask[12];
  int cur[12];
  std::vector<std::vector<int>>* out;
};

void dfs(Ctx& s, int row, unsigned cols, unsigned d1, unsigned d2) {
  unsigned avail = s.freeMask[row] & ~(cols | d1 | d2);
  if (row == s.n - 1) {
    if (avail) {
      s.cur[row] = __builtin_ctz(avail);
      s.out->emplace_back(s.cur, s.cur + s.n);
    }
    return;
  }
  while (avail) {
    unsigned bit = avail & -avail;
    avail ^= bit;
    s.cur[row] = __builtin_ctz(bit);
    dfs(s, row + 1, cols | bit, ((d1 | bit) << 1) & s.full, (d2 | bit) >> 1);
  }
}
}  // namespace

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  std::vector<std::vector<int>> ans;
  if (n < 1 || n > 12 || static_cast<int>(grid.size()) != n) return ans;
  Ctx s;
  s.n = n;
  s.full = (1u << n) - 1;
  s.out = &ans;
  unsigned colAny = 0;
  for (int r = 0; r < n; ++r) {
    if (static_cast<int>(grid[r].size()) != n) return ans;
    unsigned m = 0;
    for (int c = 0; c < n; ++c)
      if (grid[r][c] != 'H') m |= 1u << c;
    if (!m) return ans;  // baris penuh lubang
    s.freeMask[r] = m;
    colAny |= m;
  }
  if (colAny != s.full) return ans;  // ada kolom penuh lubang
  dfs(s, 0, 0, 0, 0);
  return ans;
}