import Lake
open Lake DSL

/-! Verified LoopedWSP: formal proofs about LLM-written looped transformers.
Pinned to the same Lean release as TorchLean (v4.36.0). Layers A and B use only core Lean; Mathlib is required for
the real-number parts (the softmax bound, and Layer C). -/

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

package VerifiedLoopedWSP where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib VerifiedLoopedWSP
