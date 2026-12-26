import OMAReductions.R_mo_262396_R1

open scoped BigOperators
open OMA.S_mo_262396

theorem OMA.solution : OMA.R_mo_262396_R1.H1 := by
  have hfloor2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hpi2 : Nat.primeCounting 2 = 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · unfold Li
    rw [intervalIntegral.integral_same, hfloor2, hpi2]
    norm_num
  · unfold theta
    rw [hfloor2]
    have hfilt : (Finset.range 3).filter Nat.Prime = {2} := by decide
    rw [hfilt, Finset.sum_singleton]
    have hexp : (2 : ℝ) < Real.exp 2 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by
        simpa [one_add_one_eq_two] using Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      have h2 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
      linarith
    calc Real.log 2 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) hexp
      _ = 2 := Real.log_exp 2
  · intro x hx
    unfold theta
    have hnn : ∀ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, 0 ≤ Real.log (p : ℝ) := by
      intro p hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      exact Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
    refine ⟨Finset.sum_nonneg hnn, ?_⟩
    have hle : ∀ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log (p : ℝ) ≤ Real.log x := by
      intro p hp
      obtain ⟨hr, hp_prime⟩ := Finset.mem_filter.mp hp
      have hp_le_fl : p ≤ ⌊x⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hp_le_x : (p : ℝ) ≤ x :=
        ( (by exact_mod_cast hp_le_fl : (p : ℝ) ≤ (⌊x⌋₊ : ℝ)) ).trans (Nat.floor_le (by linarith))
      exact Real.log_le_log (by exact_mod_cast hp_prime.pos) hp_le_x
    have hcard : ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime).card = Nat.primeCounting ⌊x⌋₊ := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    calc (∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log (p : ℝ))
        ≤ ∑ _p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log x := Finset.sum_le_sum hle
      _ = (((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime).card : ℝ) * Real.log x := by simp
      _ = (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x := by rw [hcard]
