
#include <vector>
#include "nqueens.h"

namespace {

constexpr int kCount[13] = {
    1, 1, 0, 0, 2, 10, 4,
    40, 92, 352, 724, 2680, 14200
};

struct Ctx {
    int n;
    unsigned full;
    int cur[12];
    std::vector<std::vector<int>>* out;
    bool mirror;
};

inline void emit(Ctx& s) {
    // Simpan solusi asli
    s.out->emplace_back(s.cur, s.cur + s.n);

    // Simpan bayangan cermin jika diperlukan
    if (s.mirror) {
        auto& m = s.out->emplace_back(s.n);

        for (int i = 0; i < s.n; ++i) {
            m[i] = s.n - 1 - s.cur[i];
        }
    }
}

void dfs(
    Ctx& s,
    int row,
    unsigned cols,
    unsigned d1,
    unsigned d2
) {
    unsigned avail = s.full & ~(cols | d1 | d2);

    // Optimasi baris terakhir
    if (row == s.n - 1) {
        if (avail) {
            s.cur[row] = __builtin_ctz(avail);
            emit(s);
        }
        return;
    }

    while (avail) {
        // Ambil posisi kolom paling kanan yang tersedia
        unsigned bit = avail & -avail;

        // Hapus bit yang sudah diproses
        avail &= avail - 1;

        s.cur[row] = __builtin_ctz(bit);

        dfs(
            s,
            row + 1,
            cols | bit,
            ((d1 | bit) << 1) & s.full,
            (d2 | bit) >> 1
        );
    }
}

} // namespace

std::vector<std::vector<int>> solveNQueens(int n) {
    std::vector<std::vector<int>> ans;

    if (n < 1 || n > 12) {
        return ans;
    }

    ans.reserve(kCount[n]);

    Ctx s;
    s.n = n;
    s.full = (1u << n) - 1;
    s.out = &ans;

    // Kasus khusus N = 1
    if (n == 1) {
        s.cur[0] = 0;
        s.mirror = false;
        emit(s);
        return ans;
    }

    // Cari separuh kolom pertama
    s.mirror = true;

    for (int c = 0; c < n / 2; ++c) {
        s.cur[0] = c;

        unsigned bit = 1u << c;

        dfs(
            s,
            1,
            bit,
            (bit << 1) & s.full,
            bit >> 1
        );
    }

    // Jika N ganjil, proses kolom tengah tanpa mirror
    if (n & 1) {
        s.mirror = false;

        int c = n / 2;
        s.cur[0] = c;

        unsigned bit = 1u << c;

        dfs(
            s,
            1,
            bit,
            (bit << 1) & s.full,
            bit >> 1
        );
    }

    return ans;
}
