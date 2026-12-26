import OMAStatements.S_mo_294613

open OMA.S_mo_294613

theorem OMA.solution : type_of% @OMA.S_mo_294613.main := by
  constructor
  · intro n α x h
    apply Finset.prod_congr rfl
    intro j _
    exact tsum_geometric_of_norm_lt_one (h j)
  · intro R _ α β
    let c : ℕ → R := fun m ↦ ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j)
    change c 0 = 1 ∧ c 1 = α + β ∧ _ ∧ _
    have hc0 : c 0 = 1 := by simp [c]
    have step (m : ℕ) : c (m + 1) = β * c m + α ^ (m + 1) := by
      dsimp only [c]
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [Nat.sub_self, pow_zero, mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hs : m + 1 - j = (m - j) + 1 := by omega
      rw [hs, pow_succ]
      ring
    have hc1 : c 1 = α + β := by
      simpa [hc0, add_comm] using step 0
    have hrec (m : ℕ) : c (m + 2) = (α + β) * c (m + 1) - α * β * c m := by
      have h := step (m + 1)
      rw [pow_succ] at h
      linear_combination h - α * step m
    refine ⟨hc0, hc1, hrec, ?_⟩
    intro x N
    change (1 - (α + β) * x + α * β * x ^ 2) *
      (∑ m ∈ Finset.range (N + 1), c m * x ^ m) =
      1 - c (N + 1) * x ^ (N + 1) + α * β * c N * x ^ (N + 2)
    induction N with
    | zero =>
      simp [hc0, hc1] <;> ring
    | succ N ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.succ_eq_add_one, pow_succ, pow_zero] at ih ⊢
      linear_combination ih + x ^ N * x * x * hrec N
