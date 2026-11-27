/-!
# Integer semantics of a sparse ReLU MLP

The maze block's MLP has integer weights and half-integer biases. Doubling the pre-activations gives an
all-integer description, which is what this file defines: `step2 ns h o = 2 * (h + MLP(h))_o`.
-/

namespace VerifiedLoopedWSP

/-- One hidden neuron: doubled bias, incoming weights `(input coordinate, weight)`, outgoing weights
`(output coordinate, weight)`. -/
structure Neuron where
  bias2 : Int
  ins : List (Nat × Int)
  outs : List (Nat × Int)
  deriving DecidableEq

def relu (x : Int) : Int := max x 0

def dot : List (Nat × Int) → (Nat → Int) → Int
  | [], _ => 0
  | (i, w) :: l, h => w * h i + dot l h

def coef : List (Nat × Int) → Nat → Int
  | [], _ => 0
  | (j, w) :: l, o => (if j = o then w else 0) + coef l o

/-- Sum over neurons of `W2[j, o] * relu(2 * pre_j)`. -/
def mlp2 : List Neuron → (Nat → Int) → Nat → Int
  | [], _, _ => 0
  | n :: ns, h, o => coef n.outs o * relu (n.bias2 + 2 * dot n.ins h) + mlp2 ns h o

/-- Twice the residual update `h + MLP(h)` at coordinate `o`, in exact integer arithmetic. -/
def step2 (ns : List Neuron) (h : Nat → Int) (o : Nat) : Int := 2 * h o + mlp2 ns h o

/-- A pair of neurons: `n` and its partner with bias lowered by one (doubled: two) and opposite output. -/
def partner (n : Neuron) : Neuron := ⟨n.bias2 - 2, n.ins, n.outs.map fun q => (q.1, -q.2)⟩

/-- How the maze MLP is built: neuron pairs computing a clamp, and clean-up pairs `relu(x) - relu(-x)`. -/
inductive Block
  | pair (n : Neuron)
  | clean (i : Nat)
  deriving DecidableEq

def Block.toList : Block → List Neuron
  | .pair n => [n, partner n]
  | .clean i => [⟨0, [(i, 1)], [(i, -1)]⟩, ⟨0, [(i, -1)], [(i, 1)]⟩]

end VerifiedLoopedWSP
