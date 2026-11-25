// Normal N-Queens: backtracking dengan bitmask + simetri cermin (hanya separuh kolom baris-0 yang dicari).
#include <vector>
#include "nqueens.h"

namespace {
// Jumlah solusi N-Queens (OEIS A000170), dipakai hanya untuk reserve() agar vektor hasil tidak realokasi.
const int kCount[13] = {1, 1, 0, 0, 2, 10, 4, 40, 92, 352, 724, 2680, 14200};

struct Ctx {
  int n;
  unsigned full;
  int cur[12];
  std::vector<std::vector<int>>* out;
  bool mirror;  // true: tiap solusi ikut ditulis bayangan cerminnya
};

inline void emit(Ctx& s) {
  s.out->emplace_back(s.cur, s.cur + s.n);
  if (s.mirror) {
    std::vector<int> m(s.n);
    for (int i = 0; i < s.n; ++i) m[i] = s.n - 1 - s.cur[i];
    s.out->push_back(std::move(m));
  }
}

void dfs(Ctx& s, int row, unsigned cols, unsigned d1, unsigned d2) {
  unsigned avail = s.full & ~(cols | d1 | d2);
  if (row == s.n - 1) {  // baris terakhir: tidak perlu rekursi lagi
    if (avail) {
      s.cur[row] = __builtin_ctz(avail);
      emit(s);
    }
    return;
  }
  while (avail) {
    unsigned bit = avail & -avail;
    avail ^= bit;
    s.cur[row] = __builtin_ctz(bit);
    dfs(s, row + 1, cols | bit, ((d1 | bit) << 1) & s.full | 0, (d2 | bit) >> 1);
  }
}
}  // namespace

std::vector<std::vector<int>> solveNQueens(int n) {
  std::vector<std::vector<int>> ans;
  if (n < 1 || n > 12) return ans;
  ans.reserve(kCount[n]);
  Ctx s;
  s.n = n;
  s.full = (1u << n) - 1;
  s.out = &ans;
  if (n == 1) { s.cur[0] = 0; s.mirror = false; emit(s); return ans; }

  // Baris 0 di kolom c < n/2: solusi bayangannya (kolom n-1-c) ikut dibangkitkan lewat cermin.
  s.mirror = true;
  for (int c = 0; c < n / 2; ++c) {
    s.cur[0] = c;
    unsigned bit = 1u << c;
    dfs(s, 1, bit, (bit << 1) & s.full, bit >> 1);
  }
  if (n & 1) {  // kolom tengah: himpunannya sudah simetris, cari semuanya tanpa cermin
    s.mirror = false;
    int c = n / 2;
    s.cur[0] = c;
    unsigned bit = 1u << c;
    dfs(s, 1, bit, (bit << 1) & s.full, bit >> 1);
  }
  return ans;
}