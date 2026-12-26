import OMAReductions.R_oeis_a355187_R1_H2_R1

open OMA.S_oeis_a355187

private lemma a_le_pow (n : ℕ) : a n ≤ 10 ^ n := by
  unfold a
  have hsub : {m : ℕ | 1 ≤ m ∧ m ≤ 10 ^ n ∧ Good m} ⊆ Set.Icc 1 (10 ^ n) := by
    rintro m ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  have hfin : (Set.Icc 1 (10 ^ n)).Finite := Set.finite_Icc 1 (10 ^ n)
  have hle := Set.ncard_le_ncard hsub hfin
  have hcard : (Set.Icc 1 (10 ^ n)).ncard = 10 ^ n := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    have : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by decide)
    omega
  exact hle.trans (le_of_eq hcard)

theorem OMA.solution : OMA.R_oeis_a355187_R1_H2_R1.H1 := by
  refine ⟨0, fun n _ => ?_⟩
  have hle : (a n : ℤ) ≤ (10 ^ n : ℕ) := by exact_mod_cast a_le_pow n
  have hnonneg : (0 : ℤ) ≤ (a n : ℤ) := Nat.cast_nonneg (a n)
  have hpow_pos : (0 : ℤ) < ((10 ^ n : ℕ) : ℤ) := by
    exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero n (by decide))
  rw [zero_add, one_mul, abs_lt]
  constructor <;> omega
