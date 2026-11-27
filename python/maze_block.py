"""Independent re-implementation of the LoopedWSP maze transformer (Elsayed et al., 2026).

Reads only the published weight data (``maze.npz`` + ``maze.json``) with ``np.load(allow_pickle=False)`` and
re-implements the forward pass from the description in the upstream ``run.py`` docstring:

    h = sum_f E_f[token_f]
    repeat R times:  h += concat_heads(softmax(q k^T / sqrt(d_k)) v) W_o ;  h += relu(h W1 + b1) W2 + b2
    logits = h W_out + b_out   (every token)

No upstream code is imported or executed. The functions here are the reference semantics that the Lean
development (``lean/``) formalizes.
"""
from __future__ import annotations

import json
import math
from dataclasses import dataclass
from pathlib import Path

import numpy as np

CHARSET = "# SGo"  # token ids: 0 wall, 1 open, 2 start, 3 goal, 4 path (output only)


def _dense(z, key: str) -> np.ndarray:
    shape = tuple(int(s) for s in z[key + ".shape"])
    a = np.zeros(math.prod(shape))
    a[z[key + ".idx"].astype(np.int64)] = z[key + ".val"]
    return a.reshape(shape)


@dataclass(frozen=True)
class MazeNet:
    emb: tuple[np.ndarray, ...]          # per field: row, col, char
    heads: tuple[tuple[int, int], ...]   # (d_k, d_v) per head
    Wq: np.ndarray
    Wk: np.ndarray
    Wv: np.ndarray
    Wo: np.ndarray
    W1: np.ndarray
    b1: np.ndarray
    W2: np.ndarray
    b2: np.ndarray
    W_out: np.ndarray
    b_out: np.ndarray
    loops_rule: dict

    @staticmethod
    def load(weights_dir: str | Path) -> "MazeNet":
        d = Path(weights_dir)
        cfg = json.loads((d / "maze.json").read_text())
        z = np.load(d / "maze.npz", allow_pickle=False)
        (layer,) = cfg["layers"]
        return MazeNet(
            emb=tuple(_dense(z, f"emb.{f}") for f in cfg["fields"]),
            heads=tuple((int(a), int(b)) for a, b in layer),
            **{k: _dense(z, f"L0.{k}") for k in ("Wq", "Wk", "Wv", "Wo", "W1", "b1", "W2", "b2")},
            W_out=_dense(z, "out.W"), b_out=_dense(z, "out.b"), loops_rule=cfg["loops"],
        )

    @property
    def n_weights(self) -> int:
        mats = (*self.emb, self.Wq, self.Wk, self.Wv, self.Wo, self.W1, self.b1, self.W2, self.b2, self.W_out, self.b_out)
        return int(sum(m.size for m in mats))

    @property
    def n_nonzero(self) -> int:
        mats = (*self.emb, self.Wq, self.Wk, self.Wv, self.Wo, self.W1, self.b1, self.W2, self.b2, self.W_out, self.b_out)
        return int(sum(np.count_nonzero(m) for m in mats))


def softmax(s: np.ndarray) -> np.ndarray:
    s = s - s.max(axis=-1, keepdims=True)
    e = np.exp(s)
    return e / e.sum(axis=-1, keepdims=True)


def tokens(maze: str) -> np.ndarray:
    rows = maze.split("\n")
    n = len(rows)
    return np.array([[r, c, CHARSET.index(ch)] for r, row in enumerate(rows) for c, ch in enumerate(row.ljust(n))])


def embed(net: MazeNet, toks: np.ndarray) -> np.ndarray:
    return sum(net.emb[f][toks[:, f]] for f in range(toks.shape[1]))


def attention_probs(net: MazeNet, h: np.ndarray) -> list[np.ndarray]:
    Q, K = h @ net.Wq, h @ net.Wk
    out, q0 = [], 0
    for dk, _ in net.heads:
        out.append(softmax(Q[:, q0:q0 + dk] @ K[:, q0:q0 + dk].T / np.sqrt(dk)))
        q0 += dk
    return out


def block(net: MazeNet, h: np.ndarray) -> np.ndarray:
    """One loop of the shared block (attention + MLP, residual, no normalization)."""
    V = h @ net.Wv
    outs, v0 = [], 0
    for P, (_, dv) in zip(attention_probs(net, h), net.heads):
        outs.append(P @ V[:, v0:v0 + dv])
        v0 += dv
    h = h + np.hstack(outs) @ net.Wo
    return h + np.maximum(h @ net.W1 + net.b1, 0.0) @ net.W2 + net.b2


def n_loops(net: MazeNet, n_tokens: int) -> int:
    r = net.loops_rule
    return r["const"] + r["lin"] * -(-n_tokens // r["div"]) + r["log2"] * math.ceil(math.log2(max(n_tokens, 2)))


def solve(net: MazeNet, maze: str, loops: int | None = None) -> str:
    toks = tokens(maze)
    h = embed(net, toks)
    for _ in range(n_loops(net, len(toks)) if loops is None else loops):
        h = block(net, h)
    ids = (h @ net.W_out + net.b_out).argmax(-1)
    n = math.isqrt(len(toks))
    return "\n".join("".join(CHARSET[i] for i in ids[r * n:(r + 1) * n]) for r in range(n))
