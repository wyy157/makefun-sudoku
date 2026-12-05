#!/usr/bin/env python3
"""64-Grid Sudoku Sprint — make.fun entry (v6).

Digit-parallel propagation with hidden singles (rows + columns only),
plus locked candidates (pointing + claiming) run ONLY at the root of
each grid. State is nine 81-bit digit masks P[d] (bit k set when digit
d+1 can still go in cell k) plus a filled mask. Naked singles for ALL
cells are found with two running accumulators (acc_or / acc_two) — a
handful of big-int ops, no per-cell scan. Hidden singles are found by
a FULL scan of all 18 row/column units for every digit: box hidden
singles are skipped — measured on the public examples they cost more
scan time than the search nodes they save (nodes +5%, time -15%).

Fix vs v5: the naked-single placement loop used to place every cell in
a stale per-digit set Sd. Under a wrong branch two peer cells can both
be singleton-same-digit in Sd; placing both put duplicate digits in
one unit, which nothing ever detected, so a wrong branch could return
an invalid "solution". Now a cell is skipped when it is no longer a
candidate in P[d] or already filled, and the next round's contradiction
check catches the dead branch.
"""

import os
import sys

ALL9 = 0x1FF
ALL81 = (1 << 81) - 1
BIT = [1 << i for i in range(81)]
ROW = [i // 9 for i in range(81)]
COL = [i % 9 for i in range(81)]
BOX = [(i // 27) * 3 + (i % 9) // 3 for i in range(81)]


def _peer_table():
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
UNIT_MASK = []
for _u in range(27):
    _m = 0
    for _cell in UNITS[_u]:
        _m |= BIT[_cell]
    UNIT_MASK.append(_m)
UNIT_MASK = tuple(UNIT_MASK)
# The 3 unit indices of each cell.
CELL_UNITS = tuple((ROW[i], 9 + COL[i], 18 + BOX[i]) for i in range(81))
ROW_MASK = UNIT_MASK[0:9]
COL_MASK = UNIT_MASK[9:18]
BOX_MASK = UNIT_MASK[18:27]


def _locked(P, filled, unit_has):
    """Locked candidates (pointing + claiming). Eliminates candidates only.
    Returns 1 if any candidate was eliminated, 0 if none, -1 on contradiction."""
    nf = (~filled) & ALL81
    changed = False
    for d in range(9):
        bit = 1 << d
        Pd = P[d]
        # --- pointing: all d-candidates in a box lie in one row/col ---
        for b in range(9):
            if unit_has[18 + b] & bit:
                continue
            m = Pd & BOX_MASK[b] & nf
            if not m:
                return -1
            c0 = (m & -m).bit_length() - 1
            r = ROW[c0]
            if m & ~ROW_MASK[r] == 0:
                new = Pd & ~(ROW_MASK[r] & ~BOX_MASK[b] & nf)
                if new != Pd:
                    Pd = new
                    changed = True
            cc = COL[c0]
            if m & ~COL_MASK[cc] == 0:
                new = Pd & ~(COL_MASK[cc] & ~BOX_MASK[b] & nf)
                if new != Pd:
                    Pd = new
                    changed = True
        # --- claiming: all d-candidates in a row/col lie in one box ---
        for u in range(18):
            if unit_has[u] & bit:
                continue
            m = Pd & UNIT_MASK[u] & nf
            if not m:
                return -1
            c0 = (m & -m).bit_length() - 1
            b = BOX[c0]
            if m & ~BOX_MASK[b] == 0:
                new = Pd & ~(BOX_MASK[b] & ~UNIT_MASK[u] & nf)
                if new != Pd:
                    Pd = new
                    changed = True
        P[d] = Pd
    return 1 if changed else 0


def _propagate(P, filled, board, unit_has):
    """Propagate naked + hidden singles to a fixpoint. Returns filled or -1."""
    peer_self = PEER_SELF
    unit_mask = UNIT_MASK
    bit_of = BIT
    cell_units = CELL_UNITS
    while True:
        nf = (~filled) & ALL81
        # --- naked singles, all cells at once ---
        acc_or = 0
        acc_two = 0
        for d in range(9):
            pd = P[d]
            acc_two |= acc_or & pd
            acc_or |= pd
        # contradiction: an unfilled cell with no candidate left
        if (acc_or & nf) != nf:
            return -1
        S = acc_or & ~acc_two & nf
        if S:
            for d in range(9):
                Sd = S & P[d]
                if not Sd:
                    continue
                bit = 1 << d
                ps = peer_self
                while Sd:
                    lb = Sd & -Sd
                    Sd -= lb
                    c = lb.bit_length() - 1
                    if not (P[d] & lb) or (filled & lb):
                        continue
                    P[d] &= ~ps[c]
                    filled |= lb
                    board[c] = d + 1
                    u0, u1, u2 = cell_units[c]
                    unit_has[u0] |= bit
                    unit_has[u1] |= bit
                    unit_has[u2] |= bit
            continue
        # --- hidden singles, full scan of all 18 row/column units per
        # digit (box hidden singles skipped: measured net loss) ---
        found = False
        for d in range(9):
            bit = 1 << d
            Qd = P[d] & nf
            for u in range(18):
                if unit_has[u] & bit:
                    continue
                m = Qd & unit_mask[u]
                if not m:
                    return -1
                if m & (m - 1) == 0:
                    cc = m.bit_length() - 1
                    P[d] &= ~peer_self[cc]
                    filled |= bit_of[cc]
                    nf &= ~bit_of[cc]
                    board[cc] = d + 1
                    u0, u1, u2 = cell_units[cc]
                    unit_has[u0] |= bit
                    unit_has[u1] |= bit
                    unit_has[u2] |= bit
                    Qd &= ~peer_self[cc]
                    found = True
        if found:
            continue
        break
    return filled


def _search(P, filled, board, unit_has):
    """Propagate, then branch on an MRV cell. Returns True when solved."""
    filled = _propagate(P, filled, board, unit_has)
    if filled < 0:
        return False
    if filled == ALL81:
        return True
    nf = (~filled) & ALL81
    # MRV via accumulators: prefer an exactly-2 cell, then exactly-3.
    acc_or = 0
    acc_two = 0
    acc_three = 0
    acc_four = 0
    for d in range(9):
        pd = P[d]
        acc_four |= acc_three & pd
        acc_three |= acc_two & pd
        acc_two |= acc_or & pd
        acc_or |= pd
    exactly2 = acc_two & ~acc_three & nf
    best = -1
    if exactly2:
        best = (exactly2 & -exactly2).bit_length() - 1
    else:
        exactly3 = acc_three & ~acc_four & nf
        if exactly3:
            best = (exactly3 & -exactly3).bit_length() - 1
        else:
            # Fall back to a scan for the fewest-candidate cell.
            best_n = 10
            for c in range(81):
                if not board[c]:
                    cm = 0
                    bit = BIT[c]
                    for d in range(9):
                        if P[d] & bit:
                            cm |= 1 << d
                    n = cm.bit_count()
                    if n < best_n:
                        best_n = n
                        best = c
                        if n == 2:
                            break
            if best < 0 or best_n < 2:
                return False
    # Candidates of the branch cell.
    bit = BIT[best]
    cm = 0
    for d in range(9):
        if P[d] & bit:
            cm |= 1 << d
    while cm:
        lb = cm & -cm
        cm -= lb
        d = lb.bit_length() - 1
        P2 = P[:]
        board2 = board[:]
        uh2 = unit_has[:]
        # Place digit d+1 at cell best.
        P2[d] &= ~PEER_SELF[best]
        board2[best] = d + 1
        u0, u1, u2 = CELL_UNITS[best]
        b = 1 << d
        uh2[u0] |= b
        uh2[u1] |= b
        uh2[u2] |= b
        if _search(P2, filled | bit, board2, uh2):
            board[:] = board2
            return True
    return False


def _solve_grid(text):
    """Solve one 81-character grid. Returns the 81-char solution."""
    P = [ALL81] * 9
    board = [0] * 81
    unit_has = [0] * 27
    filled = 0
    for cell, ch in enumerate(text):
        digit = ord(ch) - 48
        if digit:
            bit = 1 << (digit - 1)
            r = ROW[cell]
            c = COL[cell]
            b = BOX[cell]
            if (unit_has[r] | unit_has[9 + c] | unit_has[18 + b]) & bit:
                raise SystemExit("contradictory grid")
            board[cell] = digit
            unit_has[r] |= bit
            unit_has[9 + c] |= bit
            unit_has[18 + b] |= bit
            P[digit - 1] &= ~PEER_SELF[cell]
            filled |= BIT[cell]
    # Root-only locked candidates to fixpoint (cheap: once per grid).
    while True:
        filled = _propagate(P, filled, board, unit_has)
        if filled < 0:
            raise SystemExit("no solution for grid")
        if filled == ALL81:
            break
        r = _locked(P, filled, unit_has)
        if r < 0:
            raise SystemExit("no solution for grid")
        if not r:
            break
    if filled != ALL81 and not _search(P, filled, board, unit_has):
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
