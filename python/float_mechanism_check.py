"""Check, in float64, every fact the planned float64 proof relies on (see docs/FLOAT64.md).

Structural facts about the published weights (exact, checked once):
  * b2 and b_out are zero; W2 entries are +-1; Wk, Wv and Wo entries are 1;
  * W1 entries are in {-8, -2, -1, 1, 2}; b1 entries are half-integers in {-3.5, ..., -0.5} or 0;
  * each bias-0 neuron reads a single coordinate with weight +-1 (clean-up neurons);
  * Wo writes only the scratch slots 15..34, one entry per slot; each scratch slot has exactly two writers in W2.

Dynamic facts, on every loop of sampled mazes run exactly as upstream does (max-shifted softmax, float64):
  * every softmax denominator is exactly 1.0 and every row's largest weight is exactly 1.0;
  * after attention, every value is an exact integer or has magnitude below 2^-100 ("tiny");
  * every pre-activation of a half-bias neuron equals its ideal half-integer exactly;
  * every pre-activation of a bias-0 neuron is an exact integer or tiny;
  * after the MLP, the residual stream is exactly integral;
  * no intermediate value exceeds 2^20 in magnitude.

Usage:  python float_mechanism_check.py <LoopedWSP weights/networks dir>
"""
from __future__ import annotations

import sys

import numpy as np

from maze_block import MazeNet, embed, n_loops, tokens
from reference import random_maze

TINY = 2.0 ** -100


def require(cond: bool, what: str) -> None:
    if not cond:
        raise SystemExit(f"Failed: {what}")


def structure(net: MazeNet) -> tuple[np.ndarray, np.ndarray]:
    nz = lambda M: set(M[M != 0].tolist())
    require(not net.b2.any() and not net.b_out.any(), "b2 and b_out are zero")
    require(nz(net.W2) <= {-1.0, 1.0}, "W2 entries are +-1")
    require(nz(net.Wk) == nz(net.Wv) == nz(net.Wo) == {1.0}, "Wk, Wv, Wo entries are 1")
    require(nz(net.W1) <= {-8.0, -2.0, -1.0, 1.0, 2.0}, "W1 entries")
    require(set(net.b1.tolist()) <= {-3.5, -2.5, -1.5, -0.5, 0.0}, "b1 entries")
    zero, half = np.nonzero(net.b1 == 0)[0], np.nonzero(net.b1 != 0)[0]
    for j in zero:
        rows = np.nonzero(net.W1[:, j])[0]
        require(len(rows) == 1 and abs(net.W1[rows[0], j]) == 1.0, "clean-up neurons read one coordinate")
    written = np.nonzero((net.Wo != 0).any(0))[0].tolist()
    require(written == list(range(15, 35)) and ((net.Wo != 0).sum(0)[15:35] == 1).all(), "Wo writes each scratch slot once")
    require(((net.W2 != 0).sum(0)[15:35] == 2).all(), "two W2 writers per scratch slot")
    return zero, half


def run(net: MazeNet, maze: str, zero: np.ndarray, half: np.ndarray) -> int:
    toks = tokens(maze)
    h = embed(net, toks)
    loops = n_loops(net, len(toks))
    for _ in range(loops):
        Q, K, V = h @ net.Wq, h @ net.Wk, h @ net.Wv
        outs, q0 = [], 0
        for dk, dv in net.heads:
            s = Q[:, q0:q0 + dk] @ K[:, q0:q0 + dk].T / np.sqrt(dk)
            e = np.exp(s - s.max(axis=-1, keepdims=True))
            den = e.sum(axis=-1, keepdims=True)
            require((den == 1.0).all(), "softmax denominators are exactly 1")
            P = e / den
            require((P.max(axis=-1) == 1.0).all(), "winning weights are exactly 1")
            outs.append(P @ V[:, q0:q0 + dv])
            q0 += dv
        A = np.hstack(outs)
        require(((A == np.round(A)) | (np.abs(A) < TINY)).all(), "attention output is exact or tiny")
        h1 = h + A @ net.Wo
        z = h1 @ net.W1 + net.b1
        zh = z[:, half]
        require((zh == np.round(zh * 2) / 2).all() and (zh != 0).all(), "half-bias pre-activations are exact")
        zz = z[:, zero]
        require(((zz == np.round(zz)) | (np.abs(zz) < TINY)).all(), "clean-up pre-activations are exact or tiny")
        h = h1 + np.maximum(z, 0.0) @ net.W2 + net.b2
        require((h == np.round(h)).all(), "residual stream is integral after each loop")
        require(max(np.abs(h1).max(), np.abs(z).max(), np.abs(h).max()) <= 2.0 ** 20, "values stay below 2^20")
    return loops


def main() -> None:
    net = MazeNet.load(sys.argv[1])
    zero, half = structure(net)
    print(f"Passed: weight structure ({len(half)} half-bias neurons, {len(zero)} clean-up neurons)")
    total = 0
    cases = [(n, seed) for n in (7, 9, 11, 13) for seed in range(2)] + [(3, 99)]
    for n, seed in cases:
        maze = random_maze(n, seed) if n > 3 else "S##\n###\n##G"
        total += run(net, maze, zero, half)
    print(f"Passed: float64 absorption mechanism on every one of {total} loops over {len(cases)} mazes")


if __name__ == "__main__":
    main()
