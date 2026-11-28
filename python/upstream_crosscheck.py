"""Cross-check the independent NumPy model against the upstream LoopedWSP runner.

The Lean development formalizes the forward pass of ``maze_block.py``, which was written from the upstream
description without importing upstream code. This script closes that gap from the other side. It loads the
pinned upstream ``weights/run.py`` and compares, on the same mazes:

* the residual stream after every loop (upstream ``layer`` with its sparse matrices, ours with dense ones);
* the final logits and the decoded output;
* the decoded output with the independent BFS reference.

It also runs the upstream tokenizer, so the token encoding used here and in Lean is checked against the
upstream one. Before executing ``run.py``, the script checks its SHA-256 against the pinned commit.

Usage:  python upstream_crosscheck.py <LoopedWSP weights/networks dir>
"""
from __future__ import annotations

import hashlib
import importlib.util
import sys
from pathlib import Path

import numpy as np

from maze_block import CHARSET, MazeNet, block, embed, n_loops, solve, tokens
from reference import expected_solution, random_maze


# SHA-256 of weights/run.py at LoopedWSP commit 2752cd9f2d2e1e3e30e6686b3dbc23d8bcab875c, with LF line endings
# (a Windows checkout may convert them to CRLF, so they are normalized before hashing).
RUN_PY_SHA256 = "f014fe8fa479fd8df4822c43e8367594d14881ce2ab23d04a867b06ccf3965c2"


def load_upstream(networks_dir: Path):
    path = networks_dir.parent / "run.py"
    digest = hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
    if digest != RUN_PY_SHA256:
        raise SystemExit("run.py differs from the pinned upstream runner; refusing to execute it.")
    spec = importlib.util.spec_from_file_location("loopedwsp_run", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def compare(run, up_net, net: MazeNet, maze: str) -> float:
    """Return the largest difference between the two residual streams over all loops."""
    up_toks = run.prompt("maze", up_net["cfg"]["io"], maze)
    ours = tokens(maze)
    if not np.array_equal(np.asarray(up_toks), ours):
        raise SystemExit(f"Token encodings differ on:\n{maze}")
    if up_net["cfg"]["io"]["charset"] != CHARSET:
        raise SystemExit("Upstream character set differs from the one used here.")

    (L,) = up_net["layers"]
    h_up = up_net["emb"][0][ours[:, 0]].copy()
    for f in range(1, ours.shape[1]):
        h_up += up_net["emb"][f][ours[:, f]]
    h = embed(net, ours)
    worst = float(np.abs(h_up - h).max())
    loops = n_loops(net, len(ours))
    if loops != run.loops(up_net["cfg"]["loops"], len(ours), len(ours)):
        raise SystemExit("Loop counts differ.")
    for _ in range(loops):
        h_up = run.layer(L, h_up, None)
        h = block(net, h)
        worst = max(worst, float(np.abs(h_up - h).max()))

    logits_up = run.forward(up_net, up_toks, 0, loops)
    logits = h @ net.W_out + net.b_out
    worst = max(worst, float(np.abs(logits_up - logits).max()))
    decoded_up = run.answer("maze", up_net["cfg"]["io"], [int(i) for i in logits_up.argmax(-1)])
    if decoded_up != solve(net, maze) or decoded_up != expected_solution(maze):
        raise SystemExit(f"Decoded outputs differ on:\n{maze}")
    return worst


def main() -> None:
    networks = Path(sys.argv[1])
    run = load_upstream(networks)
    up_net = run.load("maze")
    net = MazeNet.load(networks)
    mazes = [("boundary tie", "S  \n   \n  G"), ("disconnected endpoints", "S##\n###\n##G")]
    mazes += [(f"random n={n} seed={seed}", random_maze(n, seed)) for n in (7, 9, 11, 13) for seed in range(3)]
    worst = 0.0
    for name, maze in mazes:
        diff = compare(run, up_net, net, maze)
        worst = max(worst, diff)
        if diff != 0.0:
            raise SystemExit(f"Residual streams differ on {name}: max |difference| = {diff}")
    print(f"Passed: upstream run.py and maze_block.py agree exactly on {len(mazes)} mazes "
          f"(every loop's residual stream, logits and decoded output)")


if __name__ == "__main__":
    main()
