"""Writes lean/VerifiedLoopedWSP/MlpSpec.lean: one theorem per MLP output coordinate. Run from lean/."""
M = [7, 8, 9]                      # own distance mod 3, one-hot
scr = lambda k, f: 15 + 5 * k + f  # neighbour k (0 D, 1 L, 2 R, 3 U), field f (0..2 mod bits, 3 path, 4 back-pointer)
DIRS = "DLRU"
def bins(coords):
    return "\n".join(f"  have b{c} := hb {c} (by omega) (by omega)" for c in sorted(set(coords)))
def eq1(c): return f"h {c} = 1"
def eq0(c): return f"h {c} = 0"
TAC = "  simp [step2, mlp2, mazeMLP, coef, dot, relu]\n  (repeat' split) <;> omega"
out = ["import VerifiedLoopedWSP.Weights", "",
"""/-!
# Layer B, part 1: what the published MLP computes

Each theorem pins down one output coordinate of `h + MLP(h)` for the published weights (`mazeMLP`, generated from
`maze.npz`), in exact integer arithmetic (`step2` is twice the update). Inputs are the state right after
attention. Coordinates:

* `4` wall flag; `7 8 9` the cell's distance mod 3 (one-hot; all zero = not yet reached);
* `10 11 12 13` the pointer to the neighbour below, left, right, above (D L R U); `14` the path flag;
* for neighbour `k` (0 D, 1 L, 2 R, 3 U), scratch `15+5k .. 19+5k` = that neighbour's three mod bits, its path
  flag, and whether its pointer points back at this cell (written there by attention head `k`).

The statements hold for **every** 0/1 input, not only for states the network reaches; the scratch and pointer
clean-up hold for every integer input. Proofs are mechanical (`simp` then `omega`).
-/""", "", "namespace VerifiedLoopedWSP", "",
"/-- The state coordinates the MLP reads all hold 0 or 1 (as integer bounds, which `omega` handles without case splits). -/",
"def Binary (h : Nat → Int) : Prop := ∀ i, 4 ≤ i → i ≤ 34 → 0 ≤ h i ∧ h i ≤ 1", ""]
names = ["m0", "m1", "m2"]
for i in range(3):
    prev = M[(i - 1) % 3] - 7
    nb = [scr(k, prev) for k in range(4)]
    cond = " ∧ ".join([eq0(4)] + [eq0(c) for c in M]) + " ∧ (" + " ∨ ".join(eq1(c) for c in nb) + ")"
    out += [f"/-- Wave step: an open, unreached cell with a neighbour labelled `{(i-1)%3}` gets label `{i}`; "
            f"other cells keep their label. -/",
            f"theorem mlp_{names[i]} (h : Nat → Int) (hb : Binary h) :",
            f"    step2 mazeMLP h {M[i]} = 2 * (h {M[i]} + if {cond} then 1 else 0) := by",
            bins([4] + M + nb), TAC, ""]
for k in range(4):
    terms, used = [], list(M)
    for i in range(3):
        p = (i - 1) % 3
        conj = [eq1(M[i])] + [eq0(scr(j, p)) for j in range(k)] + [eq1(scr(k, p))]
        used += [scr(j, p) for j in range(k + 1)]
        terms.append(f"(if {' ∧ '.join(conj)} then 1 else 0)")
    if k == 3:
        out.append("-- The U pointer reads 15 inputs, so omega needs more than the default budget.")
        out.append("set_option maxHeartbeats 1600000 in")
    out += [f"/-- Pointer `{DIRS[k]}` is recomputed from scratch: it is set when neighbour `{DIRS[k]}` is one step "
            f"closer (label one less mod 3) and no earlier direction in D L R U order is. The old value is erased "
            f"whatever it was. -/",
            f"theorem mlp_ptr{DIRS[k]} (h : Nat → Int) (hb : Binary h) :",
            f"    step2 mazeMLP h {10 + k} = 2 * ({' + '.join(terms)}) := by",
            bins(used), TAC, ""]
terms = [f"(if h 14 = 0 ∧ h {scr(k,3)} = 1 ∧ h {scr(k,4)} = 1 then 1 else 0)" for k in range(4)]
out += ["/-- Path tracing: a cell joins the path when a neighbour on the path points at it. -/",
        "theorem mlp_path (h : Nat → Int) (hb : Binary h) :",
        f"    step2 mazeMLP h 14 = 2 * (h 14 + {' + '.join(terms)}) := by",
        bins([14] + [scr(k, f) for k in range(4) for f in (3, 4)]), TAC, ""]
alts = " ∨ ".join(f"o = {o}" for o in range(15, 35))
out += ["/-- **Absorption.** The MLP erases every scratch coordinate exactly, whatever (integer) value attention left",
        "there. This is why attention's tiny off-target mass never accumulates across loops. -/",
        "theorem mlp_scratch_cleared (h : Nat → Int) (o : Nat) (h1 : 15 ≤ o) (h2 : o ≤ 34) :",
        "    step2 mazeMLP h o = 0 := by",
        f"  have : {alts} := by omega",
        "  rcases this with " + " | ".join(["rfl"] * 20) + " <;>",
        "    simp [step2, mlp2, mazeMLP, coef, dot, relu] <;> omega", "",
        "end VerifiedLoopedWSP", ""]
open("VerifiedLoopedWSP/MlpSpec.lean", "w", encoding="utf-8", newline="\n").write("\n".join(out))
