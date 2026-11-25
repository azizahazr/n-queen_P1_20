// Walled N-Queens: tembok memecah baris/kolom/diagonal menjadi "segmen"; dua ratu saling serang
// <=> berada pada segmen yang sama. Maksimalkan jumlah ratu dengan batas 1 ratu per segmen.
// Fase 1 mencari nilai maksimum M (hanya menerima perbaikan ketat), fase 2 mengumpulkan semua papan berukuran M.
#include <string>
#include <vector>
#include "nqueens.h"

namespace {
struct Search {
  int n, S;                       // S = jumlah segmen baris
  int segStart[160], segEnd[160]; // sel (indeks r*n+c) pertama..terakhir tiap segmen baris
  unsigned short colId[144], d1Id[144], d2Id[144];
  unsigned char used[512];
  int chosen[160];
  int best;       // fase 1: terbaik sejauh ini; fase 2: M
  bool collect;
  std::vector<std::vector<std::pair<int, int>>>* out;

  void rec(int i, int cnt) {
    if (collect ? (cnt + (S - i) < best) : (cnt + (S - i) <= best)) return;
    if (i == S) {
      if (!collect) { best = cnt; return; }
      std::vector<std::pair<int, int>> b;
      b.reserve(cnt);
      for (int k = 0; k < cnt; ++k) b.emplace_back(chosen[k] / n, chosen[k] % n);
      out->push_back(std::move(b));
      return;
    }
    for (int cell = segStart[i]; cell <= segEnd[i]; ++cell) {
      unsigned char& a = used[colId[cell]];
      unsigned char& b = used[d1Id[cell]];
      unsigned char& c = used[d2Id[cell]];
      if (a | b | c) continue;
      a = b = c = 1;
      chosen[cnt] = cell;
      rec(i + 1, cnt + 1);
      a = b = c = 0;
    }
    rec(i + 1, cnt);  // segmen ini tidak diisi
  }
};
}  // namespace

std::vector<std::vector<std::pair<int, int>>> solveWalled(int n, const std::vector<std::string>& grid) {
  std::vector<std::vector<std::pair<int, int>>> ans;
  if (n < 1 || n > 12 || static_cast<int>(grid.size()) != n) return ans;
  for (const auto& row : grid) if (static_cast<int>(row.size()) != n) return ans;

  Search s;
  s.n = n;
  s.out = &ans;
  int colSegs = 0, d1Segs = 0, d2Segs = 0;
  auto freeAt = [&](int r, int c) { return r >= 0 && c >= 0 && c < n && grid[r][c] != 'W'; };
  s.S = 0;
  for (int r = 0; r < n; ++r) {
    for (int c = 0; c < n; ++c) {
      if (!freeAt(r, c)) continue;
      int id = r * n + c;
      s.colId[id] = freeAt(r - 1, c) ? s.colId[id - n] : static_cast<unsigned short>(colSegs++);
      s.d1Id[id] = freeAt(r - 1, c - 1) ? s.d1Id[id - n - 1] : static_cast<unsigned short>(144 + d1Segs++);
      s.d2Id[id] = freeAt(r - 1, c + 1) ? s.d2Id[id - n + 1] : static_cast<unsigned short>(288 + d2Segs++);
      if (!freeAt(r, c - 1)) { s.segStart[s.S] = id; s.segEnd[s.S] = id; ++s.S; }
      else s.segEnd[s.S - 1] = id;
    }
  }
  if (s.S == 0) { ans.emplace_back(); return ans; }  // tidak ada sel bebas: satu papan kosong
  for (int k = 0; k < 512; ++k) s.used[k] = 0;

  s.collect = false;
  s.best = 0;
  s.rec(0, 0);
  s.collect = true;  // fase 2: semua papan dengan tepat M ratu
  s.rec(0, 0);
  return ans;
}