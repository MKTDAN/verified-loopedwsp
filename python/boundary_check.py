"""Small, deterministic boundary and reachability controls for the NumPy model."""

import sys

import numpy as np

from maze_block import MazeNet, embed, solve
from reference import expected_solution


def main() -> None:
    net = MazeNet.load(sys.argv[1])
    cases = [
        ("boundary tie", "S  \n   \n  G", "S  \no  \nooG"),
        ("disconnected endpoints", "S##\n###\n##G", "S##\n###\n##G"),
    ]
    for name, maze, want in cases:
        if expected_solution(maze) != want or solve(net, maze) != want:
            raise SystemExit(f"Failed: {name}")
        print(f"Passed: {name}")

    # Score a few queries against every key at the embedding limit without building
    # the full attention matrix or running the recurrent model.
    n = 128
    toks = np.array([(r, c, 1) for r in range(n) for c in range(n)])
    h = embed(net, toks)
    corner = h[-1]
    if tuple(corner[:4]) != (1, 127, 127, 2 * 127**2):
        raise SystemExit("Unexpected position encoding at the embedding limit.")
    print("Passed: embedding at (127, 127)")
    keys = h @ net.Wk
    positions = [(0, 0), (0, 127), (127, 0), (127, 127), (64, 64)]
    for row, col in positions:
        queries = h[row * n + col] @ net.Wq
        offset = 0
        for (dk, _), (dr, dc) in zip(net.heads, ((1, 0), (0, -1), (0, 1), (-1, 0)), strict=True):
            head = slice(offset, offset + dk)
            scores = keys[:, head] @ queries[head] / np.sqrt(dk)
            target_row = min(max(row + dr, 0), n - 1)
            target_col = min(max(col + dc, 0), n - 1)
            target = target_row * n + target_col
            runner_up = np.partition(scores, -2)[-2]
            if np.argmax(scores) != target or not np.isclose(scores[target] - runner_up, 100, rtol=0, atol=1e-8):
                raise SystemExit(f"Unexpected attention winner or score gap at ({row}, {col}), head offset {offset}.")
            offset += dk
    print("Passed: all four head winners and gaps at five positions on the 128×128 grid")


if __name__ == "__main__":
    main()
