#include <cstdint>
#include <string>
#include <vector>
#include "nqueens.h"

namespace {

int N;
int buf[12];
int mbuf[12];
uint32_t holeRow[12];

// Normal fast solver for H=0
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

// Holes DFS
int g_cnt_holes;

void cnt_holes_dfs(int row, uint32_t cols, uint32_t ld, uint32_t rd, uint32_t full) {
    uint32_t avail = full & ~(cols | ld | rd) & ~holeRow[row];
    if (row == N - 1) {
        g_cnt_holes += __builtin_popcount(avail);
        return;
    }
    while (avail) {
        uint32_t b = avail & (-avail);
        avail -= b;
        cnt_holes_dfs(row + 1, cols | b, (ld | b) << 1, (rd | b) >> 1, full);
    }
}

void sol_holes_dfs(int row, uint32_t cols, uint32_t ld, uint32_t rd, uint32_t full) {
    uint32_t avail = full & ~(cols | ld | rd) & ~holeRow[row];
    if (row == N - 1) {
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
    while (avail) {
        uint32_t b = avail & (-avail);
        avail -= b;
        buf[row] = __builtin_ctz(b);
        sol_holes_dfs(row + 1, cols | b, (ld | b) << 1, (rd | b) >> 1, full);
    }
}

} // namespace

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
    if (n < 1 || n > 12 || static_cast<int>(grid.size()) != n) return {};
    for (const auto& row : grid) {
        if (static_cast<int>(row.size()) != n) return {};
        for (char ch : row) if (ch != '.' && ch != 'H') return {};
    }

    N = n;
    uint32_t full = (1u << n) - 1;
    int total_holes = 0;
    uint32_t all_rows_and = full;

    for (int r = 0; r < n; ++r) {
        uint32_t mask = 0;
        for (int c = 0; c < n; ++c) {
            if (grid[r][c] == 'H') {
                mask |= (1u << c);
                ++total_holes;
            }
        }
        if (mask == full) return {}; // an entire row has only holes
        holeRow[r] = mask;
        all_rows_and &= mask;
    }

    if (all_rows_and != 0) return {}; // at least one column is entirely holes

    if (total_holes == 0) {
        return solveNormalInternal(n);
    }

    // Check horizontal symmetry
    bool sym = true;
    for (int r = 0; r < n; ++r) {
        uint32_t m = holeRow[r];
        uint32_t rev_m = 0;
        for (int i = 0; i < n; ++i) {
            if ((m >> i) & 1) rev_m |= (1u << (n - 1 - i));
        }
        if (m != rev_m) { sym = false; break; }
    }

    int half = sym ? (n / 2) : n;

    // Phase 1: count
    int total = 0;
    uint32_t r0_avail = full & ~holeRow[0];

    for (int c = 0; c < half; ++c) {
        if ((r0_avail & (1u << c)) == 0) continue;
        g_cnt_holes = 0;
        uint32_t b = 1u << c;
        cnt_holes_dfs(1, b, b << 1, b >> 1, full);
        total += sym ? (g_cnt_holes * 2) : g_cnt_holes;
    }
    if (sym && (n & 1)) {
        if (r0_avail & (1u << half)) {
            g_cnt_holes = 0;
            uint32_t b = 1u << half;
            cnt_holes_dfs(1, b, b << 1, b >> 1, full);
            total += g_cnt_holes;
        }
    }

    if (total == 0) return {};

    // Phase 2: emit
    std::vector<std::vector<int>> ans;
    ans.reserve(total);
    g_out = &ans;

    for (int c = 0; c < half; ++c) {
        if ((r0_avail & (1u << c)) == 0) continue;
        uint32_t b = 1u << c;
        buf[0] = c;
        g_mir = sym;
        sol_holes_dfs(1, b, b << 1, b >> 1, full);
    }
    if (sym && (n & 1)) {
        if (r0_avail & (1u << half)) {
            uint32_t b = 1u << half;
            buf[0] = half;
            g_mir = false;
            sol_holes_dfs(1, b, b << 1, b >> 1, full);
        }
    }

    return ans;
}
