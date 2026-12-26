import OMAStatements.S_mo_93973
-- Peel off both endpoint terms, let ring_nf cancel them, and bound the remaining terms one by one.
open OMA.S_mo_93973 Finset

theorem OMA.solution : type_of% @OMA.S_mo_93973.main := by
  refine fun p _ => ⟨by simp [powerSum]; omega, fun n => ?_⟩
  have s : ∑ i ∈ range (n+1), p.choose i ≤ 2^p := Nat.sum_range_choose p ▸ sum_le_sum_of_ne_zero (by simp [Nat.choose_eq_zero_iff])
  have t := sum_le_sum fun i (h : i ∈ range n) => (Nat.choose_le_pow p (i+1)).trans (by gcongr <;> grind : _ ≤ p^n)
  simp [powerSum, sum_range_succ _ (n+1), sum_range_succ'] at s t ⊢
  ring_nf
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i h => (?_ : _ ≤ (p.choose (i+1) : ℤ) * (n-1 : ℕ)^p)).trans ?_)
  · simp [abs_mul, add_comm 1]
    gcongr
    grind
  rw [← sum_mul, mul_comm]
  gcongr
  exact_mod_cast le_min s.le t
