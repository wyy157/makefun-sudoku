#!/usr/bin/env python3
"""The 64-Grid Sudoku Sprint — make.fun entry.

Solves a batch of standard 9x9 Sudoku puzzles, fast. Pure Python 3.13
stdlib: candidate bitmasks updated incrementally (a placed digit is
removed from its 20 peers' masks), naked-single propagation through a
work stack, and MRV backtracking. Reads the batch from /input/<id>.in
(the only file in /input) and writes the solutions to /output/<id>.out;
with two argv paths it reads the first and writes the second (local
testing).
"""

import os
import sys

FULL = 0x1FF  # nine candidate bits


def _peers():
    out = []
    for i in range(81):
        r, c = divmod(i, 9)
        b = (r // 3) * 3 + c // 3
        s = set()
        for k in range(9):
            s.add(r * 9 + k)
            s.add(k * 9 + c)
            s.add((b // 3) * 27 + (b % 3) * 3 + (k // 3) * 9 + k % 3)
        s.discard(i)
        out.append(tuple(s))
    return out


PEERS = _peers()


def _assign(g, cand, i, d, stack):
    """Place digit d in cell i; remove it from peers' candidates.

    Returns False on contradiction. Cells reduced to one candidate are
    pushed onto the work stack.
    """
    bit = 1 << (d - 1)
    g[i] = d
    cand[i] = 0
    for p in PEERS[i]:
        if g[p]:
            continue
        cp = cand[p]
        if cp & bit:
            cp &= ~bit
            cand[p] = cp
            if not cp:
                return False
            if cp & (cp - 1) == 0:
                stack.append(p)
    return True


def _propagate(g, cand, stack):
    """Assign every cell on the stack (each has exactly one candidate)."""
    while stack:
        i = stack.pop()
        if g[i]:
            continue
        m = cand[i]
        if not m:
            return False
        if m & (m - 1):
            continue
        if not _assign(g, cand, i, m.bit_length(), stack):
            return False
    return True


def _search(g, cand):
    """Branch on the empty cell with the fewest candidates (MRV)."""
    best = -1
    best_count = 10
    for i in range(81):
        if g[i]:
            continue
        c = cand[i].bit_count()
        if not c:
            return False
        if c < best_count:
            best_count = c
            best = i
            if c == 1:
                break
    if best == -1:
        return True
    m = cand[best]
    while m:
        bit = m & -m
        m -= bit
        g2 = g[:]
        cand2 = cand[:]
        stack = []
        if _assign(g2, cand2, best, bit.bit_length(), stack):
            if _propagate(g2, cand2, stack) and _search(g2, cand2):
                g[:] = g2
                return True
    return False


def _solve_one(grid):
    """Solve one 81-char grid string. Returns the 81-char solution."""
    g = [0] * 81
    cand = [FULL] * 81
    stack = []
    for i, ch in enumerate(grid):
        d = ord(ch) - 48
        if d:
            g[i] = d
            cand[i] = 0
            bit = 1 << (d - 1)
            for p in PEERS[i]:
                cand[p] &= ~bit
    for i in range(81):
        if not g[i]:
            if not cand[i]:
                raise SystemExit("contradictory grid")
            if cand[i] & (cand[i] - 1) == 0:
                stack.append(i)
    if not _propagate(g, cand, stack):
        raise SystemExit("contradictory grid")
    if not _search(g, cand):
        raise SystemExit("no solution for grid")
    return "".join(chr(48 + d) for d in g)


def main(argv):
    if len(argv) >= 3:
        in_path, out_path = argv[1], argv[2]
    else:
        ins = [f for f in os.listdir("/input") if f.endswith(".in")]
        if len(ins) != 1:
            raise SystemExit("expected exactly one .in file in /input")
        in_path = os.path.join("/input", ins[0])
        out_path = os.path.join("/output", ins[0][:-3] + ".out")
    with open(in_path, "r", encoding="utf-8") as f:
        lines = [ln.strip() for ln in f if ln.strip()]
    n = int(lines[0])
    grids = lines[1:1 + n]
    if len(grids) != n:
        raise SystemExit(f"expected {n} grids, found {len(grids)}")
    out = []
    for grid in grids:
        if len(grid) != 81:
            raise SystemExit("grid is not 81 digits")
        if not all("0" <= ch <= "9" for ch in grid):
            raise SystemExit("grid holds a non-digit")
        out.append(_solve_one(grid))
    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main(sys.argv)
