import VerifiedLoopedWSP.Grid
import VerifiedLoopedWSP.MlpSpec
import VerifiedLoopedWSP.Wave
import VerifiedLoopedWSP.Attention
import VerifiedLoopedWSP.Softmax
import VerifiedLoopedWSP.Pointer
import VerifiedLoopedWSP.Path
import VerifiedLoopedWSP.Grid2D
import VerifiedLoopedWSP.Network
import VerifiedLoopedWSP.Robust
import VerifiedLoopedWSP.RealGrid
import VerifiedLoopedWSP.RoundingBudget
import VerifiedLoopedWSP.Final
import VerifiedLoopedWSP.Unreachable
import VerifiedLoopedWSP.FloatCore
import VerifiedLoopedWSP.FloatMLP
import VerifiedLoopedWSP.FloatAttn
import VerifiedLoopedWSP.FloatRun

-- Layer A
#print axioms VerifiedLoopedWSP.wave_iff_reach
#print axioms VerifiedLoopedWSP.visited_ok
#print axioms VerifiedLoopedWSP.mod3_pointer
#print axioms VerifiedLoopedWSP.mod3_closer
-- Layer B
#print axioms VerifiedLoopedWSP.mlp_m0
#print axioms VerifiedLoopedWSP.mlp_ptrU
#print axioms VerifiedLoopedWSP.mlp_path
#print axioms VerifiedLoopedWSP.mlp_scratch_cleared
#print axioms VerifiedLoopedWSP.wave_step
#print axioms VerifiedLoopedWSP.mlp_is_modStep
#print axioms VerifiedLoopedWSP.headScore_eq
#print axioms VerifiedLoopedWSP.attention_gap
#print axioms VerifiedLoopedWSP.softmax_winner_ge
#print axioms VerifiedLoopedWSP.maze_attention_off_target
#print axioms VerifiedLoopedWSP.ptr_correct
#print axioms VerifiedLoopedWSP.mlp_is_ptrStep
-- Many loops
#print axioms VerifiedLoopedWSP.path_correct
#print axioms VerifiedLoopedWSP.first_lt_card
#print axioms VerifiedLoopedWSP.grid_path_correct
-- Real numbers, end to end
#print axioms VerifiedLoopedWSP.net_step
#print axioms VerifiedLoopedWSP.robust_step
#print axioms VerifiedLoopedWSP.real_run_eq_ideal
-- Rounding budget
#print axioms VerifiedLoopedWSP.score_gap_under_error
#print axioms VerifiedLoopedWSP.perturbed_softmax_avg_close
/-- info: 'VerifiedLoopedWSP.published_net_solves_maze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLoopedWSP.published_net_solves_maze
/-- info: 'VerifiedLoopedWSP.published_net_unreachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLoopedWSP.published_net_unreachable
-- Float64: rounding model, absorption, MLP, attention, run
#print axioms VerifiedLoopedWSP.fsum_exact_or_tiny
#print axioms VerifiedLoopedWSP.float_mlp_step
#print axioms VerifiedLoopedWSP.float_attn_step
#print axioms VerifiedLoopedWSP.float_run_eq_ideal
/-- info: 'VerifiedLoopedWSP.float_net_solves_maze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLoopedWSP.float_net_solves_maze
/-- info: 'VerifiedLoopedWSP.float_net_unreachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VerifiedLoopedWSP.float_net_unreachable
