#include <cstdint>
#include <utility>
#include <vector>
#include "nqueens.h"

namespace {

int N;
int buf[12];
int mbuf[12];

// Normal fast solver for P=0
int g_cnt_norm;
void cnt_norm_dfs(int row, uint32_t cols, uint32_t ld, uint32_t rd, uint32_t full) {
    if (row == N - 1) {
        g_cnt_norm += __builtin_popcount(full & ~(cols | ld | rd));
        return;
    }
    uint32_t avail = full & ~(cols | ld | rd);
    while (avail) {
        uint32_t b = avail & (-avail);
        avail -= b;
        cnt_norm_dfs(row + 1, cols | b, (ld | b) << 1, (rd | b) >> 1, full);
    }
}

std::vector<std::vector<int>>* g_out;
bool g_mir;

void sol_norm_dfs(int row, uint32_t cols, uint32_t ld, uint32_t rd, uint32_t full) {
    if (row == N - 1) {
        uint32_t avail = full & ~(cols | ld | rd);
        while (avail) {
            uint32_t b = avail & (-avail);
            avail -= b;
            buf[N - 1] = __builtin_ctz(b);
            g_out->emplace_back(buf, buf + N);
            if (g_mir) {
                for (int i = 0; i < N; ++i) mbuf[i] = N - 1 - buf[i];
                g_out->emplace_back(mbuf, mbuf + N);
            }
        }
        return;
    }
    uint32_t avail = full & ~(cols | ld | rd);
    while (avail) {
        uint32_t b = avail & (-avail);
        avail -= b;
        buf[row] = __builtin_ctz(b);
        sol_norm_dfs(row + 1, cols | b, (ld | b) << 1, (rd | b) >> 1, full);
    }
}

std::vector<std::vector<int>> solveNormalInternal(int n) {
    std::vector<std::vector<int>> ans;
    if (n < 1 || n > 12) return ans;
    if (n == 1) { ans.push_back({0}); return ans; }

    N = n;
    uint32_t full = (1u << n) - 1;
    int half = n / 2;

    int total = 0;
    for (int c = 0; c < half; ++c) {
        g_cnt_norm = 0;
        uint32_t b = 1u << c;
        cnt_norm_dfs(1, b, b << 1, b >> 1, full);
        total += g_cnt_norm * 2;
    }
    if (n & 1) {
        g_cnt_norm = 0;
        uint32_t b = 1u << half;
        cnt_norm_dfs(1, b, b << 1, b >> 1, full);
        total += g_cnt_norm;
    }

    ans.reserve(total);
    g_out = &ans;

    for (int c = 0; c < half; ++c) {
        uint32_t b = 1u << c;
        buf[0] = c;
        g_mir = true;
        sol_norm_dfs(1, b, b << 1, b >> 1, full);
    }
    if (n & 1) {
        uint32_t b = 1u << half;
        buf[0] = half;
        g_mir = false;
        sol_norm_dfs(1, b, b << 1, b >> 1, full);
    }
    return ans;
}

// Pre-placed state on free rows
int free_rows[12];
int num_free;
int g_prep_cnt;

void cnt_prep_dfs(int idx, uint32_t cols, uint32_t d1, uint32_t d2, uint32_t full) {
    int r = free_rows[idx];
    uint32_t forbid = cols | (d1 >> r) | (d2 >> (N - 1 - r));
    uint32_t avail = full & ~forbid;
    if (idx == num_free - 1) {
        g_prep_cnt += __builtin_popcount(avail);
        return;
    }
    while (avail) {
        uint32_t b = avail & (-avail);
        avail -= b;
        int c = __builtin_ctz(b);
        cnt_prep_dfs(idx + 1, cols | b, d1 | (1u << (r + c)), d2 | (1u << (c - r + N - 1)), full);
    }
}

void sol_prep_dfs(int idx, uint32_t cols, uint32_t d1, uint32_t d2, uint32_t full) {
    int r = free_rows[idx];
    uint32_t forbid = cols | (d1 >> r) | (d2 >> (N - 1 - r));
    uint32_t avail = full & ~forbid;
    if (idx == num_free - 1) {
        while (avail) {
            uint32_t b = avail & (-avail);
            avail -= b;
            buf[r] = __builtin_ctz(b);
            g_out->emplace_back(buf, buf + N);
        }
        return;
    }
    while (avail) {
        uint32_t b = avail & (-avail);
        avail -= b;
        int c = __builtin_ctz(b);
        buf[r] = c;
        sol_prep_dfs(idx + 1, cols | b, d1 | (1u << (r + c)), d2 | (1u << (c - r + N - 1)), full);
    }
}

} // namespace

std::vector<std::vector<int>> solvePreplaced(
    int n, const std::vector<std::pair<int, int>>& preplaced) {
    if (n < 1 || n > 12) return {};
    if (preplaced.empty()) return solveNormalInternal(n);

    N = n;
    uint32_t full = (1u << n) - 1;
    uint32_t cols = 0;
    uint32_t d1 = 0;
    uint32_t d2 = 0;

    int fixed[12];
    for (int r = 0; r < n; ++r) fixed[r] = -1;

    for (const auto& q : preplaced) {
        int r = q.first, c = q.second;
        if (r < 0 || r >= n || c < 0 || c >= n) return {};
        if (fixed[r] != -1) return {}; // duplicate row or contradiction

        uint32_t col_bit = 1u << c;
        uint32_t d1_bit = 1u << (r + c);
        uint32_t d2_bit = 1u << (c - r + n - 1);

        if ((cols & col_bit) || (d1 & d1_bit) || (d2 & d2_bit)) return {}; // mutual conflict

        fixed[r] = c;
        buf[r] = c;
        cols |= col_bit;
        d1 |= d1_bit;
        d2 |= d2_bit;
    }

    num_free = 0;
    for (int r = 0; r < n; ++r) {
        if (fixed[r] == -1) free_rows[num_free++] = r;
    }

    if (num_free == 0) {
        return {std::vector<int>(buf, buf + n)};
    }

    // Phase 1: Count exact solutions
    g_prep_cnt = 0;
    cnt_prep_dfs(0, cols, d1, d2, full);

    if (g_prep_cnt == 0) return {};

    // Phase 2: Emit solutions
    std::vector<std::vector<int>> ans;
    ans.reserve(g_prep_cnt);
    g_out = &ans;
    sol_prep_dfs(0, cols, d1, d2, full);

    return ans;
}
