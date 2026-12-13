
#include <vector>
#include <string>
#include "nqueens.h"

namespace {

void searchHolesMask(
    int n,
    int row,
    unsigned int full,
    const std::vector<unsigned int>& allowedMasks,
    unsigned int columns,
    unsigned int diagLeft,
    unsigned int diagRight,
    std::vector<int>& current,
    std::vector<std::vector<int>>& solutions
) {
    if (row == n) {
        solutions.push_back(current);
        return;
    }

    unsigned int available =
        full & allowedMasks[row] &
        ~(columns | diagLeft | diagRight);

    while (available != 0) {
        unsigned int bit = available & (~available + 1U);
        available ^= bit;

        int col = 0;

        while (((bit >> col) & 1U) == 0U) {
            ++col;
        }

        current[row] = col;

        searchHolesMask(
            n,
            row + 1,
            full,
            allowedMasks,
            columns | bit,
            ((diagLeft | bit) << 1) & full,
            (diagRight | bit) >> 1,
            current,
            solutions
        );
    }
}

}

std::vector<std::vector<int>> solveHoles(
    int n,
    const std::vector<std::string>& grid
) {
    std::vector<std::vector<int>> solutions;

    if (n < 1 || n > 12 ||
        static_cast<int>(grid.size()) != n) {
        return solutions;
    }

    unsigned int full = (1U << n) - 1U;
    std::vector<unsigned int> allowedMasks(n, 0);

    for (int row = 0; row < n; ++row) {
        if (static_cast<int>(grid[row].size()) != n) {
            return solutions;
        }

        for (int col = 0; col < n; ++col) {
            if (grid[row][col] == '.') {
                allowedMasks[row] |= (1U << col);
            } else if (grid[row][col] != 'H') {
                return solutions;
            }
        }
    }

    std::vector<int> current(n, -1);

    searchHolesMask(
        n,
        0,
        full,
        allowedMasks,
        0,
        0,
        0,
        current,
        solutions
    );

    return solutions;
}
