#include <algorithm>
#include <cstdint>
#include <numeric>
#include <string>
#include <vector>
#include "nqueens.h"

namespace {

using Board = std::vector<std::pair<int, int>>;

// Normal fast solver for W=0 with mirror symmetry and count-first pass
struct NormalW0 {
    int N;
    uint32_t full;
    int g_cnt = 0;
    int buf[12];
    bool mir = false;
    std::vector<Board>* out_boards = nullptr;

    void count_dfs(int row, uint32_t cols, uint32_t ld, uint32_t rd) {
        if (row == N - 1) {
            g_cnt += __builtin_popcount(full & ~(cols | ld | rd));
            return;
        }
        uint32_t avail = full & ~(cols | ld | rd);
        while (avail) {
            uint32_t b = avail & (-avail);
            avail -= b;
            count_dfs(row + 1, cols | b, (ld | b) << 1, (rd | b) >> 1);
        }
    }

    void emit_dfs(int row, uint32_t cols, uint32_t ld, uint32_t rd) {
        if (row == N - 1) {
            uint32_t avail = full & ~(cols | ld | rd);
            while (avail) {
                uint32_t b = avail & (-avail);
                avail -= b;
                buf[N - 1] = __builtin_ctz(b);
                Board b1;
                b1.reserve(N);
                for (int r = 0; r < N; ++r) b1.emplace_back(r, buf[r]);
                out_boards->push_back(std::move(b1));
                if (mir) {
                    Board b2;
                    b2.reserve(N);
                    for (int r = 0; r < N; ++r) b2.emplace_back(r, N - 1 - buf[r]);
                    out_boards->push_back(std::move(b2));
                }
            }
            return;
        }
        uint32_t avail = full & ~(cols | ld | rd);
        while (avail) {
            uint32_t b = avail & (-avail);
            avail -= b;
            buf[row] = __builtin_ctz(b);
            emit_dfs(row + 1, cols | b, (ld | b) << 1, (rd | b) >> 1);
        }
    }

    std::vector<Board> solve(int n) {
        std::vector<Board> ans;
        if (n < 1 || n > 12) return ans;
        if (n == 1) { ans.push_back({{0, 0}}); return ans; }

        N = n;
        full = (1u << n) - 1;
        int half = n / 2;

        int total = 0;
        for (int c = 0; c < half; ++c) {
            g_cnt = 0;
            uint32_t b = 1u << c;
            count_dfs(1, b, b << 1, b >> 1);
            total += g_cnt * 2;
        }
        if (n & 1) {
            g_cnt = 0;
            uint32_t b = 1u << half;
            count_dfs(1, b, b << 1, b >> 1);
            total += g_cnt;
        }

        ans.reserve(total);
        out_boards = &ans;

        for (int c = 0; c < half; ++c) {
            uint32_t b = 1u << c;
            buf[0] = c;
            mir = true;
            emit_dfs(1, b, b << 1, b >> 1);
        }
        if (n & 1) {
            uint32_t b = 1u << half;
            buf[0] = half;
            mir = false;
            emit_dfs(1, b, b << 1, b >> 1);
        }
        for (auto& b : ans) std::sort(b.begin(), b.end());
        std::sort(ans.begin(), ans.end());
        return ans;
    }
};

// DSU for Connected Component Decomposition
struct DSU {
    int parent[144];
    DSU(int n) { for (int i = 0; i < n; ++i) parent[i] = i; }
    int find(int i) {
        if (parent[i] == i) return i;
        return parent[i] = find(parent[i]);
    }
    void unite(int i, int j) {
        int root_i = find(i), root_j = find(j);
        if (root_i != root_j) parent[root_i] = root_j;
    }
};

// Minimum degree greedy heuristic for fast tight initial lower bound
int min_degree_greedy(int n, const std::vector<std::string>& grid) {
    int cell_id[12][12];
    int V = 0;
    for (int r = 0; r < n; ++r)
        for (int c = 0; c < n; ++c)
            cell_id[r][c] = (grid[r][c] == '.') ? V++ : -1;
    if (V == 0) return 0;

    uint64_t conf[144][3] = {0};
    static const int dr[8] = {-1, -1, -1, 0, 0, 1, 1, 1};
    static const int dc[8] = {-1, 0, 1, -1, 1, -1, 0, 1};

    for (int r = 0; r < n; ++r) {
        for (int c = 0; c < n; ++c) {
            int u = cell_id[r][c];
            if (u == -1) continue;
            for (int d = 0; d < 8; ++d) {
                int cr = r + dr[d], cc = c + dc[d];
                while (cr >= 0 && cr < n && cc >= 0 && cc < n && grid[cr][cc] != 'W') {
                    int v = cell_id[cr][cc];
                    if (v != -1) {
                        conf[u][v / 64] |= (1ULL << (v % 64));
                    }
                    cr += dr[d]; cc += dc[d];
                }
            }
        }
    }

    uint64_t avail[3] = {0};
    for (int i = 0; i < V; ++i) avail[i / 64] |= (1ULL << (i % 64));

    int count = 0;
    while (avail[0] || avail[1] || avail[2]) {
        int best_v = -1;
        int min_deg = 999999;
        for (int w = 0; w < 3; ++w) {
            uint64_t cur = avail[w];
            while (cur) {
                uint64_t b = cur & (-cur);
                cur -= b;
                int u = w * 64 + __builtin_ctzll(b);
                int deg = __builtin_popcountll(conf[u][0] & avail[0]) +
                          __builtin_popcountll(conf[u][1] & avail[1]) +
                          __builtin_popcountll(conf[u][2] & avail[2]);
                if (deg < min_deg) {
                    min_deg = deg;
                    best_v = u;
                }
            }
        }
        if (best_v == -1) break;
        ++count;
        avail[0] &= ~conf[best_v][0];
        avail[1] &= ~conf[best_v][1];
        avail[2] &= ~conf[best_v][2];
        avail[best_v / 64] &= ~(1ULL << (best_v % 64));
    }
    return count;
}

// Single-board Branch & Bound solver
struct SingleBoardSolver {
    int N;
    uint32_t full;
    uint32_t wall[12];

    struct RowSeg {
        uint32_t mask;
    };
    int num_row_segs[12];
    RowSeg row_segs[12][12];
    int rem_row_segs[13];

    int M_best = 0;
    std::pair<int, int> board_buf[144];
    int board_len = 0;
    std::vector<Board>* out_boards = nullptr;

    struct RowPlacement {
        uint32_t mask;
        int count;
    };

    inline int surviving_row_segs(int from_r, uint32_t cols, uint32_t ld, uint32_t rd) {
        int alive = 0;
        for (int k = from_r; k < N; ++k) {
            cols &= ~wall[k];
            ld = (ld << 1) & full & ~wall[k];
            rd = (rd >> 1) & ~wall[k];
            uint32_t avail = full & ~wall[k] & ~(cols | ld | rd);
            for (int s = 0; s < num_row_segs[k]; ++s) {
                if (row_segs[k][s].mask & avail) ++alive;
            }
        }
        return alive;
    }

    void p1_dfs(int r, uint32_t cols, uint32_t ld, uint32_t rd, int cur_q) {
        if (r == N) {
            if (cur_q > M_best) M_best = cur_q;
            return;
        }

        uint32_t cols_cur = cols & ~wall[r];
        uint32_t ld_cur = (ld << 1) & full & ~wall[r];
        uint32_t rd_cur = (rd >> 1) & ~wall[r];
        uint32_t avail = full & ~wall[r] & ~(cols_cur | ld_cur | rd_cur);

        int max_in_row = 0;
        for (int s = 0; s < num_row_segs[r]; ++s) {
            if (avail & row_segs[r][s].mask) ++max_in_row;
        }
        if (cur_q + max_in_row + rem_row_segs[r + 1] <= M_best) return;

        RowPlacement local_placements[128];
        int local_num = 0;
        auto gen = [&](auto& self, int seg_idx, uint32_t cur_m, int cur_c) -> void {
            if (seg_idx == num_row_segs[r]) {
                local_placements[local_num++] = {cur_m, cur_c};
                return;
            }
            uint32_t sa = avail & row_segs[r][seg_idx].mask;
            while (sa) {
                uint32_t b = sa & (-sa);
                sa -= b;
                self(self, seg_idx + 1, cur_m | b, cur_c + 1);
            }
            self(self, seg_idx + 1, cur_m, cur_c);
        };
        gen(gen, 0, 0, 0);

        std::sort(local_placements, local_placements + local_num,
                  [](const RowPlacement& a, const RowPlacement& b) {
                      return a.count > b.count;
                  });

        for (int i = 0; i < local_num; ++i) {
            int cnt = local_placements[i].count;
            if (cur_q + cnt + rem_row_segs[r + 1] <= M_best) break;
            uint32_t next_cols = cols_cur | local_placements[i].mask;
            uint32_t next_ld = ld_cur | local_placements[i].mask;
            uint32_t next_rd = rd_cur | local_placements[i].mask;

            int next_row_ub = surviving_row_segs(r + 1, next_cols, next_ld, next_rd);
            if (cur_q + cnt + next_row_ub <= M_best) continue;

            p1_dfs(r + 1, next_cols, next_ld, next_rd, cur_q + cnt);
        }
    }

    void p2_dfs(int r, uint32_t cols, uint32_t ld, uint32_t rd, int cur_q) {
        if (r == N) {
            if (cur_q == M_best) {
                out_boards->emplace_back(board_buf, board_buf + board_len);
            }
            return;
        }

        uint32_t cols_cur = cols & ~wall[r];
        uint32_t ld_cur = (ld << 1) & full & ~wall[r];
        uint32_t rd_cur = (rd >> 1) & ~wall[r];
        uint32_t avail = full & ~wall[r] & ~(cols_cur | ld_cur | rd_cur);

        int max_in_row = 0;
        for (int s = 0; s < num_row_segs[r]; ++s) {
            if (avail & row_segs[r][s].mask) ++max_in_row;
        }
        if (cur_q + max_in_row + rem_row_segs[r + 1] < M_best) return;

        RowPlacement local_placements[128];
        int local_num = 0;
        auto gen = [&](auto& self, int seg_idx, uint32_t cur_m, int cur_c) -> void {
            if (seg_idx == num_row_segs[r]) {
                local_placements[local_num++] = {cur_m, cur_c};
                return;
            }
            uint32_t sa = avail & row_segs[r][seg_idx].mask;
            while (sa) {
                uint32_t b = sa & (-sa);
                sa -= b;
                self(self, seg_idx + 1, cur_m | b, cur_c + 1);
            }
            self(self, seg_idx + 1, cur_m, cur_c);
        };
        gen(gen, 0, 0, 0);

        std::sort(local_placements, local_placements + local_num,
                  [](const RowPlacement& a, const RowPlacement& b) {
                      return a.count > b.count;
                  });

        for (int i = 0; i < local_num; ++i) {
            int cnt = local_placements[i].count;
            if (cur_q + cnt + rem_row_segs[r + 1] < M_best) break;
            uint32_t next_cols = cols_cur | local_placements[i].mask;
            uint32_t next_ld = ld_cur | local_placements[i].mask;
            uint32_t next_rd = rd_cur | local_placements[i].mask;

            int next_row_ub = surviving_row_segs(r + 1, next_cols, next_ld, next_rd);
            if (cur_q + cnt + next_row_ub < M_best) continue;

            int saved_len = board_len;
            if (cnt > 0) {
                uint32_t m = local_placements[i].mask;
                while (m) {
                    uint32_t b = m & (-m);
                    m -= b;
                    board_buf[board_len++] = {r, __builtin_ctz(b)};
                }
            }
            p2_dfs(r + 1, next_cols, next_ld, next_rd, cur_q + cnt);
            board_len = saved_len;
        }
    }

    std::vector<Board> solve(int n, const std::vector<std::string>& grid) {
        N = n;
        full = (1u << n) - 1;

        for (int r = 0; r < n; ++r) {
            wall[r] = 0;
            for (int c = 0; c < n; ++c) {
                if (grid[r][c] == 'W') wall[r] |= (1u << c);
            }
        }

        for (int r = 0; r < n; ++r) {
            num_row_segs[r] = 0;
            int c = 0;
            while (c < n) {
                while (c < n && (wall[r] & (1u << c))) ++c;
                if (c < n) {
                    uint32_t m = 0;
                    while (c < n && !(wall[r] & (1u << c))) {
                        m |= (1u << c);
                        ++c;
                    }
                    row_segs[r][num_row_segs[r]++] = {m};
                }
            }
        }

        rem_row_segs[n] = 0;
        for (int r = n - 1; r >= 0; --r) {
            rem_row_segs[r] = rem_row_segs[r + 1] + num_row_segs[r];
        }

        M_best = min_degree_greedy(n, grid);
        if (M_best < rem_row_segs[0]) {
            p1_dfs(0, 0, 0, 0, 0);
        }

        if (M_best == 0) {
            return {{}};
        }

        std::vector<Board> ans;
        ans.reserve(1024);
        out_boards = &ans;
        board_len = 0;
        p2_dfs(0, 0, 0, 0, 0);
        return ans;
    }
};

} // namespace

std::vector<std::vector<std::pair<int, int>>> solveWalled(
    int n, const std::vector<std::string>& grid) {
    if (n < 1 || n > 12 || static_cast<int>(grid.size()) != n) return {};
    for (const auto& row : grid) {
        if (static_cast<int>(row.size()) != n) return {};
        for (char ch : row) if (ch != '.' && ch != 'W') return {};
    }

    int total_walls = 0;
    for (int r = 0; r < n; ++r)
        for (int c = 0; c < n; ++c)
            if (grid[r][c] == 'W') ++total_walls;

    if (total_walls == 0) {
        return NormalW0().solve(n);
    }
    if (total_walls == n * n) {
        return {{}};
    }

    int cell_id[12][12];
    std::pair<int, int> cell_coord[144];
    int V = 0;
    for (int r = 0; r < n; ++r) {
        for (int c = 0; c < n; ++c) {
            if (grid[r][c] == '.') {
                cell_id[r][c] = V;
                cell_coord[V] = {r, c};
                ++V;
            } else {
                cell_id[r][c] = -1;
            }
        }
    }

    DSU dsu(V);

    // 1. Row segments
    for (int r = 0; r < n; ++r) {
        int prev = -1;
        for (int c = 0; c < n; ++c) {
            if (grid[r][c] == '.') {
                int cur = cell_id[r][c];
                if (prev != -1) dsu.unite(prev, cur);
                prev = cur;
            } else prev = -1;
        }
    }

    // 2. Col segments
    for (int c = 0; c < n; ++c) {
        int prev = -1;
        for (int r = 0; r < n; ++r) {
            if (grid[r][c] == '.') {
                int cur = cell_id[r][c];
                if (prev != -1) dsu.unite(prev, cur);
                prev = cur;
            } else prev = -1;
        }
    }

    // 3. Diag1 segments (r - c = const)
    for (int start_c = 0; start_c < n; ++start_c) {
        int prev = -1;
        for (int r = 0, c = start_c; r < n && c < n; ++r, ++c) {
            if (grid[r][c] == '.') {
                int cur = cell_id[r][c];
                if (prev != -1) dsu.unite(prev, cur);
                prev = cur;
            } else prev = -1;
        }
    }
    for (int start_r = 1; start_r < n; ++start_r) {
        int prev = -1;
        for (int r = start_r, c = 0; r < n && c < n; ++r, ++c) {
            if (grid[r][c] == '.') {
                int cur = cell_id[r][c];
                if (prev != -1) dsu.unite(prev, cur);
                prev = cur;
            } else prev = -1;
        }
    }

    // 4. Diag2 segments (r + c = const)
    for (int start_c = 0; start_c < n; ++start_c) {
        int prev = -1;
        for (int r = 0, c = start_c; r < n && c >= 0; ++r, --c) {
            if (grid[r][c] == '.') {
                int cur = cell_id[r][c];
                if (prev != -1) dsu.unite(prev, cur);
                prev = cur;
            } else prev = -1;
        }
    }
    for (int start_r = 1; start_r < n; ++start_r) {
        int prev = -1;
        for (int r = start_r, c = n - 1; r < n && c >= 0; ++r, --c) {
            if (grid[r][c] == '.') {
                int cur = cell_id[r][c];
                if (prev != -1) dsu.unite(prev, cur);
                prev = cur;
            } else prev = -1;
        }
    }

    std::vector<int> comp_root(V);
    std::vector<int> unique_roots;
    for (int i = 0; i < V; ++i) {
        comp_root[i] = dsu.find(i);
        if (std::find(unique_roots.begin(), unique_roots.end(), comp_root[i]) == unique_roots.end()) {
            unique_roots.push_back(comp_root[i]);
        }
    }

    std::vector<Board> ans;
    if (unique_roots.size() <= 1) {
        ans = SingleBoardSolver().solve(n, grid);
    } else {
        std::vector<std::vector<Board>> comp_solutions;
        comp_solutions.reserve(unique_roots.size());
        for (int root : unique_roots) {
            std::vector<std::string> subgrid(n, std::string(n, 'W'));
            for (int i = 0; i < V; ++i) {
                if (comp_root[i] == root) {
                    subgrid[cell_coord[i].first][cell_coord[i].second] = '.';
                }
            }
            comp_solutions.push_back(SingleBoardSolver().solve(n, subgrid));
        }

        std::vector<Board> combined = {{}};
        for (const auto& comp_sols : comp_solutions) {
            std::vector<Board> next_combined;
            next_combined.reserve(combined.size() * comp_sols.size());
            for (const auto& b1 : combined) {
                for (const auto& b2 : comp_sols) {
                    Board nb = b1;
                    nb.insert(nb.end(), b2.begin(), b2.end());
                    next_combined.push_back(std::move(nb));
                }
            }
            combined = std::move(next_combined);
        }
        ans = std::move(combined);
    }

    for (auto& board : ans) std::sort(board.begin(), board.end());
    std::sort(ans.begin(), ans.end());
    return ans;
}
