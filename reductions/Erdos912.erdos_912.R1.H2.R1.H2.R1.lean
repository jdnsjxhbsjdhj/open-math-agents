import OMAReductions.R_Erdos912_erdos_912_R1_H2_R1

/-!
# Diagonal Discharge (`j = k`), Dyadic Multiplier Reduction (`m = 2^r`), and `m = 1` vs. `2 ≤ m` Split for `Erdos912.erdos_912.R1.H2.R1.H2`

Unconditionally proves:
1. **Diagonal discharge (`j = k`)**: when `j = k`, the absolute difference vanishes (`0 ≤ RHS`),
   restricting to strictly ordered pairs `j < k`.
2. **Dyadic multiplier reduction**: since `0 ≤ |...|` and `m ≤ 2 ^ m`, the Cauchy bound at
   multiplier `m ≥ 2` follows directly from the dyadic multiplier `2 ^ m`.

Splits `Erdos912.erdos_912.R1.H2.R1.H2` cleanly into:
- `H1`: unit precision `m = 1` on `j < k`;
- `H2`: dyadic precision `m = 2 ^ r` (`1 ≤ r`) on `j < k`.
-/

namespace OMA.R_Erdos912_erdos_912_R1_H2_R1_H2_R1

/-- Unit-precision Cauchy bound (`m = 1`, `j < k`). -/
def H1 : Prop :=
  ∃ N : ℕ, 2 ≤ N ∧ ∀ j k : ℕ, N ≤ j → j < k →
    |(Erdos912.h j : ℝ) * ((k : ℝ) / Real.log k) ^ (1 / 2 : ℝ) -
      (Erdos912.h k : ℝ) * ((j : ℝ) / Real.log j) ^ (1 / 2 : ℝ)| ≤
      ((j : ℝ) / Real.log j) ^ (1 / 2 : ℝ) * ((k : ℝ) / Real.log k) ^ (1 / 2 : ℝ)

/-- Dyadic-precision Cauchy bounds (`m = 2 ^ r`, `1 ≤ r`, `j < k`). -/
def H2 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ N : ℕ, 2 ≤ N ∧ ∀ j k : ℕ, N ≤ j → j < k →
    ((2 ^ r : ℕ) : ℝ) * |(Erdos912.h j : ℝ) * ((k : ℝ) / Real.log k) ^ (1 / 2 : ℝ) -
      (Erdos912.h k : ℝ) * ((j : ℝ) / Real.log j) ^ (1 / 2 : ℝ)| ≤
      ((j : ℝ) / Real.log j) ^ (1 / 2 : ℝ) * ((k : ℝ) / Real.log k) ^ (1 / 2 : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos912_erdos_912_R1_H2_R1.H2 := by
  intro h1 hdyad m hm
  by_cases hm1 : m = 1
  · subst hm1
    obtain ⟨N, hN2, hN⟩ := h1
    refine ⟨N, hN2, fun j k hj hjk => ?_⟩
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · simp only [sub_self, abs_zero, mul_zero]
      positivity
    · simpa only [Nat.cast_one, one_mul] using hN j k hj hlt
  · obtain ⟨N, hN2, hN⟩ := hdyad m (by omega)
    have hle : (m : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    refine ⟨N, hN2, fun j k hj hjk => ?_⟩
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · simp only [sub_self, abs_zero, mul_zero]
      positivity
    · exact le_trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _)) (hN j k hj hlt)

end OMA.R_Erdos912_erdos_912_R1_H2_R1_H2_R1
