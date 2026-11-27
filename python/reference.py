"""Reference semantics, independent of any network: maze generation, BFS from the goal, and the expected output.

The tie-break (first neighbour one step closer in the order Down, Left, Right, Up) is the Maze-Hard convention
documented in the LoopedWSP post.
"""
from __future__ import annotations

import random

DIRS = ((1, 0), (0, -1), (0, 1), (-1, 0))  # D, L, R, U


def random_maze(n: int, seed: int) -> str:
    """Random spanning tree over odd cells, n extra openings, S and G on two distinct open cells."""
    rng = random.Random(seed)
    g = [["#"] * n for _ in range(n)]
    g[1][1] = " "
    stack = [(1, 1)]
    while stack:
        r, c = stack[-1]
        nxt = [(r + 2 * a, c + 2 * b) for a, b in DIRS
               if 0 < r + 2 * a < n - 1 and 0 < c + 2 * b < n - 1 and g[r + 2 * a][c + 2 * b] == "#"]
        if not nxt:
            stack.pop()
            continue
        r2, c2 = rng.choice(nxt)
        g[(r + r2) // 2][(c + c2) // 2] = g[r2][c2] = " "
        stack.append((r2, c2))
    for _ in range(n):
        g[rng.randrange(1, n - 1)][rng.randrange(1, n - 1)] = " "
    (a, b), (c, d) = rng.sample([(r, c) for r in range(n) for c in range(n) if g[r][c] == " "], 2)
    g[a][b], g[c][d] = "S", "G"
    return "\n".join("".join(row) for row in g)


def bfs_from_goal(maze: str) -> dict[tuple[int, int], int]:
    rows = maze.split("\n")
    n = len(rows)
    goal = next((r, c) for r in range(n) for c in range(n) if rows[r][c] == "G")
    dist, queue = {goal: 0}, [goal]
    for p in queue:
        for a, b in DIRS:
            x = (p[0] + a, p[1] + b)
            if 0 <= x[0] < n and 0 <= x[1] < n and rows[x[0]][x[1]] != "#" and x not in dist:
                dist[x] = dist[p] + 1
                queue.append(x)
    return dist


def expected_solution(maze: str) -> str:
    """The maze with the D<L<R<U-smallest shortest S->G path marked 'o' (unchanged if G is unreachable)."""
    rows = [list(r) for r in maze.split("\n")]
    n = len(rows)
    dist = bfs_from_goal(maze)
    p = next((r, c) for r in range(n) for c in range(n) if rows[r][c] == "S")
    if p not in dist:
        return maze
    while dist[p] > 0:
        p = next(x for x in ((p[0] + a, p[1] + b) for a, b in DIRS) if dist.get(x) == dist[p] - 1)
        if rows[p[0]][p[1]] == " ":
            rows[p[0]][p[1]] = "o"
    return "\n".join("".join(r) for r in rows)
