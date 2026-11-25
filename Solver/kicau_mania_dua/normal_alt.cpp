#include <cstdint>
#include <vector>
#include "nqueens.h"

namespace {

int N;
int buf[12];
int mbuf[12];

// ---- Phase 1: count-only DFS (zero allocation) ----
int g_cnt;

void cnt_dfs(int row, uint32_t cols, uint32_t ld, uint32_t rd, uint32_t full) {
    if (row == N - 1) {
        g_cnt += __builtin_popcount(full & ~(cols | ld | rd));
        return;
    }
    uint32_t avail = full & ~(cols | ld | rd);
    while (avail) {
        uint32_t b = avail & (-avail);
        avail -= b;
        cnt_dfs(row + 1, cols | b, (ld | b) << 1, (rd | b) >> 1, full);
    }
}

// ---- Phase 2: solution-emitting DFS ----
std::vector<std::vector<int>>* g_out;
bool g_mir;

void sol_dfs(int row, uint32_t cols, uint32_t ld, uint32_t rd, uint32_t full) {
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
        sol_dfs(row + 1, cols | b, (ld | b) << 1, (rd | b) >> 1, full);
    }
}

} // namespace

std::vector<std::vector<int>> solveNQueens(int n) {
    std::vector<std::vector<int>> ans;
    if (n < 1 || n > 12) return ans;
    if (n == 1) { ans.push_back({0}); return ans; }

    N = n;
    uint32_t full = (1u << n) - 1;
    int half = n / 2;

    // Phase 1: count solutions for exact reserve (mirror halves the search)
    int total = 0;
    for (int c = 0; c < half; ++c) {
        g_cnt = 0;
        uint32_t b = 1u << c;
        cnt_dfs(1, b, b << 1, b >> 1, full);
        total += g_cnt * 2; // each solution + its mirror
    }
    if (n & 1) { // odd N: middle column, no mirror
        g_cnt = 0;
        uint32_t b = 1u << half;
        cnt_dfs(1, b, b << 1, b >> 1, full);
        total += g_cnt;
    }

    ans.reserve(total);
    g_out = &ans;

    // Phase 2: emit solutions
    for (int c = 0; c < half; ++c) {
        uint32_t b = 1u << c;
        buf[0] = c;
        g_mir = true;
        sol_dfs(1, b, b << 1, b >> 1, full);
    }
    if (n & 1) {
        uint32_t b = 1u << half;
        buf[0] = half;
        g_mir = false;
        sol_dfs(1, b, b << 1, b >> 1, full);
    }

    return ans;
}
