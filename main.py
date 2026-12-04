#!/usr/bin/env python3
"""64-Grid Sudoku Sprint — make.fun entry.

A fast pure-Python solver for a batch of standard 9x9 Sudoku
puzzles. It keeps one candidate bitmask per cell, updates the masks
incrementally whenever a digit is placed, forces naked singles
through a work queue, and branches on the emptiest cell (MRV).
It reads the batch from /input/<id>.in (the only file in /input)
and writes the solutions to /output/<id>.out; given two argv
paths it reads the first and writes the second (local testing).
"""

import os
import sys

ALL = 0x1FF  # nine digits, one bit each


def _peer_table():
    """For every cell, the 20 cells sharing its row, column or box."""
    table = []
    for cell in range(81):
        row, col = divmod(cell, 9)
        box = (row // 3) * 3 + col // 3
        peers = set()
        for k in range(9):
            peers.add(row * 9 + k)
            peers.add(k * 9 + col)
            peers.add((box // 3) * 27 + (box % 3) * 3 + (k // 3) * 9 + k % 3)
        peers.discard(cell)
        table.append(tuple(peers))
    return table


PEERS = _peer_table()


def _place(board, opts, cell, digit, todo):
    """Put digit in cell; strip it from the peers' candidate masks.

    Returns False on contradiction. A peer reduced to a single
    candidate is queued on todo.
    """
    bit = 1 << (digit - 1)
    board[cell] = digit
    opts[cell] = 0
    for peer in PEERS[cell]:
        if board[peer]:
            continue
        mask = opts[peer]
        if mask & bit:
            mask &= ~bit
            opts[peer] = mask
            if not mask:
                return False
            if mask & (mask - 1) == 0:
                todo.append(peer)
    return True


def _force(board, opts, todo):
    """Place every queued cell (each has exactly one candidate)."""
    while todo:
        cell = todo.pop()
        if board[cell]:
            continue
        mask = opts[cell]
        if not mask:
            return False
        if mask & (mask - 1):
            continue
        if not _place(board, opts, cell, mask.bit_length(), todo):
            return False
    return True


def _branch(board, opts):
    """Recurse on the empty cell with the fewest candidates (MRV)."""
    pick = -1
    pick_count = 10
    for cell in range(81):
        if board[cell]:
            continue
        count = opts[cell].bit_count()
        if not count:
            return False
        if count < pick_count:
            pick_count = count
            pick = cell
            if count == 1:
                break
    if pick == -1:
        return True
    mask = opts[pick]
    while mask:
        bit = mask & -mask
        mask -= bit
        board2 = board[:]
        opts2 = opts[:]
        todo = []
        if _place(board2, opts2, pick, bit.bit_length(), todo):
            if _force(board2, opts2, todo) and _branch(board2, opts2):
                board[:] = board2
                return True
    return False


def _solve_grid(text):
    """Solve one 81-character grid. Returns the 81-char solution."""
    board = [0] * 81
    opts = [ALL] * 81
    todo = []
    for cell, ch in enumerate(text):
        digit = ord(ch) - 48
        if digit:
            board[cell] = digit
            opts[cell] = 0
            bit = 1 << (digit - 1)
            for peer in PEERS[cell]:
                opts[peer] &= ~bit
    for cell in range(81):
        if board[cell]:
            continue
        if not opts[cell]:
            raise SystemExit("contradictory grid")
        if opts[cell] & (opts[cell] - 1) == 0:
            todo.append(cell)
    if not _force(board, opts, todo):
        raise SystemExit("contradictory grid")
    if not _branch(board, opts):
        raise SystemExit("no solution for grid")
    return "".join(chr(48 + d) for d in board)


def main(argv):
    if len(argv) >= 3:
        in_path, out_path = argv[1], argv[2]
    else:
        found = [f for f in os.listdir("/input") if f.endswith(".in")]
        if len(found) != 1:
            raise SystemExit("expected exactly one .in file in /input")
        in_path = os.path.join("/input", found[0])
        out_path = os.path.join("/output", found[0][:-3] + ".out")
    with open(in_path, "r", encoding="utf-8") as f:
        rows = [line.strip() for line in f if line.strip()]
    total = int(rows[0])
    if not 1 <= total <= 64:
        raise SystemExit("batch size is outside 1..64")
    grids = rows[1:1 + total]
    if len(grids) != total:
        raise SystemExit(f"expected {total} grids, found {len(grids)}")
    solved = []
    for grid in grids:
        if len(grid) != 81:
            raise SystemExit("grid is not 81 digits")
        if not all("0" <= ch <= "9" for ch in grid):
            raise SystemExit("grid holds a non-digit")
        solved.append(_solve_grid(grid))
    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(solved) + "\n")


if __name__ == "__main__":
    main(sys.argv)
