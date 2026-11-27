"""Read the roles of the maze block's 35 residual coordinates straight from the weights (Layer B groundwork).

Prints, per coordinate: which embedding fields write it, the values it takes over a run, and which sub-modules
(Q, K, V, Wo output, W1 input, W2 output, readout) touch it.
"""
from __future__ import annotations

import sys

import numpy as np

from maze_block import MazeNet, block, embed, n_loops, tokens
from reference import random_maze


def main() -> None:
    net = MazeNet.load(sys.argv[1])
    seen = [set() for _ in range(35)]
    for seed in range(4):
        maze = random_maze(9, seed)
        toks = tokens(maze)
        h = embed(net, toks)
        for _ in range(n_loops(net, len(toks))):
            for i in range(35):
                seen[i].update(np.unique(h[:, i]).tolist())
            h = block(net, h)
    nz = lambda M, axis: set(np.nonzero(np.abs(M).sum(axis=axis))[0].tolist())
    roles = {"Q": nz(net.Wq, 1), "K": nz(net.Wk, 1), "V": nz(net.Wv, 1), "Wo->": nz(net.Wo, 0),
             "W1<-": nz(net.W1, 1), "W2->": nz(net.W2, 0), "out<-": nz(net.W_out, 1)}
    for i in range(35):
        emb = [f for f, E in zip(("row", "col", "char"), net.emb) if np.any(E[:, i])]
        vals = sorted(seen[i])
        vs = vals if len(vals) <= 6 else f"{len(vals)} values in [{vals[0]:g}, {vals[-1]:g}]"
        print(f"{i:2d} emb={','.join(emb) or '-':12s} {' '.join(k for k, s in roles.items() if i in s):30s} {vs}")
    print("MLP hidden:", net.W1.shape[1], "neurons;", "b1 values:", sorted(set(np.round(net.b1, 4).tolist())))
    print("W1 values:", sorted(set(np.round(net.W1[net.W1 != 0], 4).tolist())))
    print("W2 values:", sorted(set(np.round(net.W2[net.W2 != 0], 4).tolist())))
    print("Wq/Wk values:", sorted(set(np.round(np.r_[net.Wq[net.Wq != 0], net.Wk[net.Wk != 0]], 4).tolist())))
    print("Wv/Wo values:", sorted(set(np.round(np.r_[net.Wv[net.Wv != 0], net.Wo[net.Wo != 0]], 4).tolist())))


if __name__ == "__main__":
    main()
