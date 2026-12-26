import OMAStatements.S_mo_283210

/-!
# Local finiteness of chambers bounds the models met along a convergent sequence

Source: https://mathoverflow.net/questions/283210
Credit: @Kay0k1

Proof: a neighbourhood of rho meeting finitely many chambers contains a tail of the sequence. The
example uses the singletons 1 / (n + 1). Scope: topological skeleton only. Partial fit.
-/

open OMA.S_mo_283210

theorem OMA.solution : type_of% @OMA.S_mo_283210.main := by
  constructor
  · intro V _ ι C hC x ρ hx
    obtain ⟨t, ht, hfin⟩ := hC ρ
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp (hx ht)
    refine ⟨hfin.toFinset, N, fun n hn i hi => ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨x n, hi, hN n hn⟩
  · refine ⟨fun n => {1 / ((n : ℝ) + 1)}, ?_, fun n => 1 / ((n : ℝ) + 1), ?_, fun n => rfl⟩
    · intro i j hij
      rw [Set.disjoint_singleton]
      intro h
      apply hij
      have hi : ((i : ℝ) + 1) ≠ 0 := by positivity
      have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
      rw [div_eq_div_iff hi hj] at h
      have h2 : (i : ℝ) = j := by linarith
      exact_mod_cast h2
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
