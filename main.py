#!/usr/bin/env python3
"""64-Grid Sudoku Sprint — make.fun entry (v3).

Vectorized pure-Python solver. Each digit's possible cells are a
single 81-bit integer, so placing a digit clears it from all 20
peers with one big-int operation. Naked singles come out of two
running bitwise accumulators (cells in at least one digit mask,
cells in at least two); hidden singles are found by AND-ing a
digit mask with a unit mask, scanning only units touched since
the last scan. Search branches on a cell with few candidates;
state copies are nine small ints plus the board.

It reads the batch from /input/<id>.in (the only file in /input)
and writes the solutions to /output/<id>.out; given two argv
paths it reads the first and writes the second (local testing).
"""

import os
import sys

ALL9 = 0x1FF
ALL81 = (1 << 81) - 1

ROW = [i // 9 for i in range(81)]
COL = [i % 9 for i in range(81)]
BOX = [(i // 27) * 3 + (i % 9) // 3 for i in range(81)]

BIT = [1 << i for i in range(81)]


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


_PEERS = _peer_table()

# Bitmask of a cell's 20 peers, and of its peers plus itself.
PEER_MASK = []
for _cell in range(81):
    _m = 0
    for _p in _PEERS[_cell]:
        _m |= BIT[_p]
    PEER_MASK.append(_m)
PEER_MASK = tuple(PEER_MASK)
PEER_SELF = tuple(PEER_MASK[_c] | BIT[_c] for _c in range(81))

UNITS = []
for _r in range(9):
    UNITS.append(tuple(_r * 9 + k for k in range(9)))
for _c in range(9):
    UNITS.append(tuple(k * 9 + _c for k in range(9)))
for _b in range(9):
    _br, _bc = (_b // 3) * 3, (_b % 3) * 3
    UNITS.append(tuple((_br + i) * 9 + _bc + j for i in range(3) for j in range(3)))
UNITS = tuple(UNITS)

# Bitmask of the nine cells in each unit (rows 0-8, cols 9-17, boxes 18-26).
UNIT_MASK = []
for _u in range(27):
    _m = 0
    for _cell in UNITS[_u]:
        _m |= BIT[_cell]
    UNIT_MASK.append(_m)
UNIT_MASK = tuple(UNIT_MASK)

# The three units (row 0-8, column 9-17, box 18-26) each cell belongs to.
CELL_UNITS = tuple((ROW[i], 9 + COL[i], 18 + BOX[i]) for i in range(81))


def _search(P, board, filled, remaining):
    """Propagate forced moves, then branch on a cell with few candidates.

    P holds nine 81-bit masks: bit k of P[d] is set when digit d+1
    can still go in cell k. Filled cells keep stale bits in the
    other digits' masks, so every read masks them out with ~filled.
    Returns True once board holds a full solution.
    """
    peer_self = PEER_SELF
    unit_mask = UNIT_MASK
    cell_units = CELL_UNITS
    bit_of = BIT
    todo = []
    dirty_flag = bytearray(b"\x01" * 27)
    dirty_list = list(range(27))
    while True:
        # Naked singles: cells in exactly one digit mask.
        acc_or = 0
        acc_two = 0
        acc_three = 0
        for d in range(9):
            pd = P[d]
            acc_three |= acc_two & pd
            acc_two |= acc_or & pd
            acc_or |= pd
        # An empty cell with no candidate at all is a contradiction.
        if (~filled & ALL81) & ~acc_or:
            return False
        singles = acc_or & ~acc_two & ~filled
        if singles:
            for d in range(9):
                s = singles & P[d]
                while s:
                    b = s & -s
                    s -= b
                    todo.append((b.bit_length() - 1, d + 1))
        elif remaining:
            # Stall: hidden singles, only in units touched since the
            # last scan. A digit with exactly one possible cell in a
            # unit must go there.
            found = False
            nf = ~filled
            for u in dirty_list:
                dirty_flag[u] = 0
                um = unit_mask[u]
                for d in range(9):
                    m = P[d] & um & nf
                    if m and (m & (m - 1)) == 0:
                        cell = m.bit_length() - 1
                        if not board[cell]:
                            todo.append((cell, d + 1))
                            found = True
            del dirty_list[:]
            if not found:
                break
        # Assign everything queued, validating each move: a queued
        # move that no longer fits means this state is contradictory.
        while todo:
            cell, digit = todo.pop()
            if board[cell]:
                if board[cell] != digit:
                    return False
                continue
            b = bit_of[cell]
            if not P[digit - 1] & b:
                return False
            P[digit - 1] &= ~peer_self[cell]
            board[cell] = digit
            filled |= b
            remaining -= 1
            u0, u1, u2 = cell_units[cell]
            if not dirty_flag[u0]:
                dirty_flag[u0] = 1
                dirty_list.append(u0)
            if not dirty_flag[u1]:
                dirty_flag[u1] = 1
                dirty_list.append(u1)
            if not dirty_flag[u2]:
                dirty_flag[u2] = 1
                dirty_list.append(u2)
        if not remaining:
            return True
    # Branch on an empty cell with few candidates. A cell with
    # exactly two candidates is the best MRV pick; otherwise take
    # the emptiest of the first few cells with at least two.
    exactly2 = acc_two & ~acc_three & ~filled
    pick = -1
    pick_count = 10
    pick_mask = 0
    if exactly2:
        b = exactly2 & -exactly2
        pick = b.bit_length() - 1
        pick_count = 2
        for d in range(9):
            if P[d] & b:
                pick_mask |= 1 << d
    else:
        cands2 = acc_two & ~filled
        if not cands2:
            return False
        checked = 0
        m = cands2
        while m and checked < 16:
            b = m & -m
            m -= b
            cell = b.bit_length() - 1
            checked += 1
            cm = 0
            for d in range(9):
                if P[d] & b:
                    cm |= 1 << d
            n = cm.bit_count()
            if n < pick_count:
                pick_count = n
                pick = cell
                pick_mask = cm
                if n == 2:
                    break
    if pick == -1:
        return False
    mask = pick_mask
    while mask:
        bit = mask & -mask
        mask -= bit
        d = bit.bit_length() - 1
        P2 = P[:]
        board2 = board[:]
        P2[d] &= ~peer_self[pick]
        board2[pick] = d + 1
        if _search(P2, board2, filled | BIT[pick], remaining - 1):
            board[:] = board2
            return True
    return False


def _solve_grid(text):
    """Solve one 81-character grid. Returns the 81-char solution."""
    P = [ALL81] * 9
    board = [0] * 81
    rows = [0] * 9
    cols = [0] * 9
    boxes = [0] * 9
    filled = 0
    for cell, ch in enumerate(text):
        digit = ord(ch) - 48
        if digit:
            bit = 1 << (digit - 1)
            r = ROW[cell]
            c = COL[cell]
            b = BOX[cell]
            if (rows[r] | cols[c] | boxes[b]) & bit:
                raise SystemExit("contradictory grid")
            board[cell] = digit
            rows[r] |= bit
            cols[c] |= bit
            boxes[b] |= bit
            P[digit - 1] &= ~PEER_SELF[cell]
            filled |= BIT[cell]
    remaining = board.count(0)
    if not _search(P, board, filled, remaining):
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
