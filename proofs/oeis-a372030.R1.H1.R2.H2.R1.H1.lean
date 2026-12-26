import OMAReductions.R_oeis_a372030_R1_H1_R2_H2_R1

-- Step oeis-a372030.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a372030.R1.H1.R2.H2.R1
-- Credit: @huurou
-- H1 := ∀ v u : ℕ, v ≤ 300 → 0 < v → (∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) → (∀ n : ℕ, 0 < n → a n ≠ v) →     0 < u → (∀ n : ℕ, 0 < n → a n ≠ u) →     (∀ w : ℕ, 0 < w → w < u → ∃ n : ℕ, 0 < n ∧ a n = w) → 400 < u →     3 * (2 * u - (5 * u + 2) / 3) <       8 * ({y : ℕ | (5 * u + 2) / 3 ≤ y ∧ y < 2 * u ∧         ((∃ i : ℕ, 1 ≤ i ∧ a (2 * i) = y ∧           sInf {m : ℕ | 0 < m ∧ (∃ n : ℕ, 0 < n ∧ a n = m) ∧ m ∉ terms (i - 1)} = y) ∨          ∀ n : ℕ, 0 < n → a n ≠ y)} : Set ℕ).ncard

theorem OMA.solution : OMA.R_oeis_a372030_R1_H1_R2_H2_R1.H1 := by
  intro v u hv _ hOccurs _ _ hAbsent _ hu
  obtain ⟨n, hn, hEq⟩ := hOccurs u (by omega)
  exact (hAbsent n hn hEq).elim
