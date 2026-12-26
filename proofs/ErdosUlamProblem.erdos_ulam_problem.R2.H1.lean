import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_R2

-- Step ErdosUlamProblem.erdos_ulam_problem.R2.H1: hypothesis H1 of reduction ErdosUlamProblem.erdos_ulam_problem.R2
-- Credit: @ordinarybob

/-!
# Proof of `ErdosUlamProblem.erdos_ulam_problem.R2.H1`

Constructs a countable sequence of open balls in `ℝ²` centered along a dense sequence
with radii `1 / (m + 1)` witnessing second-countability / density.
-/

theorem OMA.solution : OMA.R_ErdosUlamProblem_erdos_ulam_problem_R2.H1 := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin 2))
  refine ⟨fun n => d (Nat.unpair n).1, fun n => 1 / (((Nat.unpair n).2 : ℝ) + 1), ?_, ?_⟩
  · intro n
    positivity
  · intro S hS
    rw [dense_iff_inter_open]
    intro U hU ⟨x, hxU⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    have hrpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hd x (1 / ((m : ℝ) + 1)) hrpos
    obtain ⟨y, hyS, hyB⟩ := hS (Nat.pair i m)
    dsimp only at hyB
    rw [Nat.unpair_pair] at hyB
    have hyB' : dist y (d i) < 1 / ((m : ℝ) + 1) := Metric.mem_ball.mp hyB
    have hyx : dist y x < ε := by
      calc dist y x ≤ dist y (d i) + dist (d i) x := dist_triangle y (d i) x
        _ = dist y (d i) + dist x (d i) := by rw [dist_comm (d i) x]
        _ < 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := add_lt_add hyB' hi
        _ < ε / 2 + ε / 2 := add_lt_add hm hm
        _ = ε := add_halves ε
    exact ⟨y, hball (Metric.mem_ball.mpr hyx), hyS⟩
