"""Measure float64 softmax leakage and residual integrality on sampled mazes.

Also reports the minimum score gap, the max |h| and end-to-end agreement with BFS.

Usage:  python check_exactness.py <LoopedWSP weights/networks dir> [sizes...]
"""
from __future__ import annotations

import json
import sys

import numpy as np

from maze_block import MazeNet, attention_probs, block, embed, n_loops, solve, tokens
from reference import expected_solution, random_maze


def analyse(net: MazeNet, maze: str) -> dict:
    toks = tokens(maze)
    h = embed(net, toks)
    stats = {"loops": n_loops(net, len(toks)), "onehot_violations": 0, "nonint_steps": 0,
             "min_gap": float("inf"), "max_abs_h": float(np.abs(h).max())}
    for _ in range(stats["loops"]):
        for P in attention_probs(net, h):
            stats["onehot_violations"] += int(not np.all((P == 0) | (P == 1)))
        Q, K = h @ net.Wq, h @ net.Wk
        q0 = 0
        for dk, _ in net.heads:
            s = np.sort(Q[:, q0:q0 + dk] @ K[:, q0:q0 + dk].T / np.sqrt(dk), axis=1)
            stats["min_gap"] = min(stats["min_gap"], float((s[:, -1] - s[:, -2]).min()))
            q0 += dk
        h = block(net, h)
        stats["max_abs_h"] = max(stats["max_abs_h"], float(np.abs(h).max()))
        stats["nonint_steps"] += int(not np.array_equal(h, np.round(h)))
    stats["correct"] = solve(net, maze) == expected_solution(maze)
    return stats


def main() -> None:
    net = MazeNet.load(sys.argv[1])
    sizes = [int(s) for s in sys.argv[2:]] or [7, 9, 11, 15]
    print(json.dumps({"weights": net.n_weights, "nonzero": net.n_nonzero, "heads": net.heads}))
    passed = True
    for n in sizes:
        for seed in range(3):
            stats = analyse(net, random_maze(n, seed))
            print(json.dumps({"n": n, "seed": seed, **stats}))
            passed &= stats["correct"] and stats["nonint_steps"] == 0
    if not passed:
        sys.exit("A sampled maze failed the solution or residual integrality check.")


if __name__ == "__main__":
    main()
