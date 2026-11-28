"""Exact-rational error budget for maze attention scores through side 128.

Assume binary64 round-to-nearest for products, sums, division and sqrt(8).
Dot products may reorder their terms or fuse multiply-adds, with no
reassociation into a different algebraic expression. This analysis stops
before max subtraction, exponentiation, normalization and the MLP.
"""

import sys
from fractions import Fraction

from maze_block import MazeNet


def dot_roundoff(magnitude: Fraction, terms: int) -> Fraction:
    # At most 2*terms roundings. At each operation the new absolute error
    # is at most u*(1 + magnitude + total prior error), where the sum of
    # absolute exact products bounds every exact partial sum. Using u=2^-52
    # and the additive 1 also covers rounding of subnormal results to zero.
    u = Fraction(1, 2**52)
    return (magnitude + 1) * ((1 + u) ** (2 * terms) - 1)


def score_error(net: MazeNet) -> Fraction:
    coord = (1, 127, 127, 2 * 127**2)
    if net.Wq[4:].any() or net.Wk[4:].any():
        raise SystemExit("The query and key projections must depend only on position.")
    q_scale = max(abs(Fraction(float(x))) for x in net.Wq.flat) / 2
    if not q_scale or any(Fraction(float(x)) / q_scale not in (-2, -1, 0, 1, 2) for x in net.Wq.flat):
        raise SystemExit("Unexpected query coefficients.")
    if any(Fraction(float(x)).denominator != 1 for x in net.Wk.flat):
        raise SystemExit("Expected integral key coefficients.")

    q_bounds = [
        sum(abs(Fraction(float(w))) * c for w, c in zip(col, coord, strict=True))
        for col in net.Wq[:4].T
    ]
    k_bounds = [
        sum(abs(int(w)) * c for w, c in zip(col, coord, strict=True))
        for col in net.Wk[:4].T
    ]
    if max(k_bounds) >= 2**53:
        raise SystemExit("Cannot establish exact binary64 key projection.")
    # Rational enclosure of sqrt(8). The binary64 spacing throughout
    # [2, 4) is 2^-51, so the correctly rounded sqrt differs by <= 2^-52.
    lo = Fraction(282842712474619, 10**14)
    hi = lo + Fraction(1, 10**14)
    if not 2 < lo or not lo**2 < 8 < hi**2 or not hi < 4:
        raise SystemExit("Invalid sqrt(8) enclosure.")
    sqrt_roundoff = Fraction(1, 2**52)
    denom_min = lo - sqrt_roundoff
    scale_error = max(abs(q_scale - 100 * lo), abs(q_scale - 100 * hi))

    worst = Fraction(0)
    offset = 0
    for dk, _ in net.heads:
        if dk != 8:
            raise SystemExit("Expected key dimension 8.")
        qs, ks = q_bounds[offset:offset + dk], k_bounds[offset:offset + dk]
        raw = sum(q * k for q, k in zip(qs, ks, strict=True))
        q_error = sum(dot_roundoff(q, 4) * k for q, k in zip(qs, ks, strict=True))
        raw_error = q_error + dot_roundoff(raw + q_error, dk)
        div_roundoff = (1 + (raw + raw_error) / denom_min) / 2**52
        error = (
            raw_error / denom_min
            + raw * sqrt_roundoff / (lo * denom_min)
            + (raw / q_scale) * scale_error / lo
            + div_roundoff
        )
        worst = max(worst, error)
        offset += dk
    return worst


if __name__ == "__main__":
    bound = score_error(MazeNet.load(sys.argv[1]))
    if bound >= Fraction(1, 10**7):
        raise SystemExit("Score error exceeds the documented 1e-7 budget.")
    print("Passed: modeled binary64 score error is below 1e-7")
