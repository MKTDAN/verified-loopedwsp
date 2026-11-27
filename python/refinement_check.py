"""Empirical refinement check for Layer B/C: after every loop t, the network's search state equals the abstract wave.

Coordinate roles were read from the weights (structure.py):
  7, 8, 9   distance mod 3, one-hot (all zero = not visited)
  10..13    pointer D, L, R, U
  14        path flag
  15..34    scratch (zero between loops)
Checks, for every loop t and every cell:
  (W) visited_t(c)  <=>  dist(c) <= t + OFFSET, and then the one-hot equals dist(c) mod 3
  (S) all scratch coordinates are exactly 0 after the loop
  (P) at the end, pointers of visited cells point to a neighbour one step closer (first in D, L, R, U order)
OFFSET is found on the first maze and must then hold on all of them.
"""
from __future__ import annotations

import json
import sys

import numpy as np

from maze_block import MazeNet, block, embed, n_loops, tokens
from reference import DIRS, bfs_from_goal, random_maze

MOD3, PTR, PATH, SCRATCH = slice(7, 10), slice(10, 14), 14, slice(15, 35)


def check(net: MazeNet, maze: str, offset: int | None) -> tuple[int, dict]:
    n = len(maze.split("\n"))
    dist = bfs_from_goal(maze)
    D = np.full(n * n, -1)
    for (r, c), d in dist.items():
        D[r * n + c] = d
    toks = tokens(maze)
    h = embed(net, toks)
    bad = {"wave": 0, "scratch": 0, "pointer": 0}
    for t in range(n_loops(net, len(toks))):
        h = block(net, h)
        m = h[:, MOD3]
        visited = m.sum(1) > 0
        if offset is None:  # calibrate on the first loops of the first maze
            k = visited.sum()
            offset = next(o for o in range(-2, 3) if ((D >= 0) & (D <= t + o)).sum() == k)
        expect = (D >= 0) & (D <= t + offset)
        ok = np.array_equal(visited, expect)
        ok &= all(m[i, D[i] % 3] == 1 and m[i].sum() == 1 for i in np.nonzero(expect)[0])
        bad["wave"] += int(not ok)
        bad["scratch"] += int(np.any(h[:, SCRATCH] != 0))
    for i in np.nonzero(D > 0)[0]:
        r, c = divmod(i, n)
        want = next(k for k, (a, b) in enumerate(DIRS) if dist.get((r + a, c + b)) == D[i] - 1)
        bad["pointer"] += int(not (h[i, PTR][want] == 1 and h[i, PTR].sum() == 1))
    return offset, bad


def main() -> None:
    net = MazeNet.load(sys.argv[1])
    sizes = [int(s) for s in sys.argv[2:]] or [7, 9, 11, 13]
    offset = None
    passed = True
    for n in sizes:
        for seed in range(5):
            offset, bad = check(net, random_maze(n, seed), offset)
            print(json.dumps({"n": n, "seed": seed, "offset": offset, **bad}))
            passed &= offset == 1 and not any(bad.values())
    if not passed:
        sys.exit("A sampled maze failed the per-loop refinement check.")


if __name__ == "__main__":
    main()
