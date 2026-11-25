// Preplaced N-Queens: backtracking bitmask. Serangan semua ratu tetap dihitung di awal (blocked[r]),
// sehingga cabang yang pasti gagal terpotong sejak baris pertama, bukan baru saat sampai di baris ratu tetap.
#include <vector>
#include "nqueens.h"

namespace {
struct Ctx {
  int n;
  unsigned full;
  int fixedCol[12];     // -1 = baris bebas
  unsigned blocked[12]; // kolom yang diserang ratu tetap pada tiap baris
  int cur[12];
  std::vector<std::vector<int>>* out;
};

void dfs(Ctx& s, int row, unsigned cols, unsigned d1, unsigned d2) {
  if (row == s.n) {
    s.out->emplace_back(s.cur, s.cur + s.n);
    return;
  }
  if (s.fixedCol[row] >= 0) {  // ratu tetap: hanya geser diagonal, tanpa menambah ratu
    s.cur[row] = s.fixedCol[row];
    dfs(s, row + 1, cols, (d1 << 1) & s.full, d2 >> 1);
    return;
  }
  unsigned avail = s.full & ~(cols | d1 | d2 | s.blocked[row]);
  while (avail) {
    unsigned bit = avail & -avail;
    avail ^= bit;
    s.cur[row] = __builtin_ctz(bit);
    dfs(s, row + 1, cols | bit, ((d1 | bit) << 1) & s.full, (d2 | bit) >> 1);
  }
}
}  // namespace

std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) {
  std::vector<std::vector<int>> ans;
  if (n < 1 || n > 12) return ans;
  Ctx s;
  s.n = n;
  s.full = (1u << n) - 1;
  s.out = &ans;
  for (int r = 0; r < n; ++r) { s.fixedCol[r] = -1; s.blocked[r] = 0; }
  for (const auto& q : preplaced) {
    int r = q.first, c = q.second;
    if (r < 0 || r >= n || c < 0 || c >= n) return ans;
    if (s.fixedCol[r] != -1 && s.fixedCol[r] != c) return ans;
    s.fixedCol[r] = c;
  }
  // Ratu tetap tidak boleh saling menyerang; sekaligus isi blocked[] untuk baris bebas.
  for (int r = 0; r < n; ++r) {
    if (s.fixedCol[r] < 0) continue;
    int c = s.fixedCol[r];
    for (int r2 = 0; r2 < n; ++r2) {
      if (r2 == r) continue;
      int dr = r2 - r;
      unsigned m = 1u << c;
      if (c + dr < n) m |= 1u << (c + dr);
      if (c - dr >= 0) m |= 1u << (c - dr);
      if (s.fixedCol[r2] >= 0) {
        if (m & (1u << s.fixedCol[r2])) return ans;  // dua ratu tetap bentrok
      } else {
        s.blocked[r2] |= m;
      }
    }
  }
  for (int r = 0; r < n; ++r)
    if (s.fixedCol[r] < 0 && (s.blocked[r] & s.full) == s.full) return ans;
  dfs(s, 0, 0, 0, 0);
  return ans;
}