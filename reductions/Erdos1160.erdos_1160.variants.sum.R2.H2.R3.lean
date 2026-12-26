import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R3

-- Direct product with C₂ and cancellation give the expected injection.
def H1 : Prop :=
  Monotone (fun k : ℕ => g (2 ^ k))

-- When a Sylow 2-subgroup has index three, allow a linear factor in its order.
def H2 : Prop :=
  ∀ k : ℕ, g (2 ^ k * 3) ≤ 2 ^ (k + 1) * g (2 ^ k)

-- For larger odd parts the Sylow 2-subgroup has order at most 2^(m-3).
def H3 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ k b : ℕ, Odd b → 5 ≤ b → k + 3 ≤ m →
    2 ^ k * b < 2 ^ m → g (2 ^ k * b) ≤ g (2 ^ (m - 2))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_variants_sum_R2.H2 := by
  intro mono three large
  unfold H3 at large
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R2.H2
  filter_upwards [large] with m hm
  intro n hn hnp
  obtain ⟨hnpos, hlt⟩ := mem_Ico.mp hn
  obtain ⟨k, b, hb, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hne : b ≠ 1 := by
    rintro rfl
    exact hnp ⟨k, mul_one _⟩
  by_cases h : b = 3
  · subst b
    have hk : k + 1 < m := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      rw [pow_succ]
      omega
    exact (three k).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (mono (show k ≤ m - 2 by omega)))
  · have h5 : 5 ≤ b := by obtain ⟨t, ht⟩ := hb; omega
    have hk : k + 2 < m := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      rw [pow_add]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (show 2 ^ 2 ≤ b by omega)) hlt
    exact (hm k b hb h5 hk hlt).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R3
