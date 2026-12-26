import OMAReductions.R_Erdos376_erdos_376_R1

namespace OMA.R_Erdos376_erdos_376_R1_H2_R2

-- Simultaneous Dirichlet approximation for log_5 3 and log_7 3.
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, ∃ a b c : ℕ,
    L ≤ (3 : ℝ) ^ a ∧
    |(3 : ℝ) ^ a / 5 ^ b - 1| < ε ∧ |(3 : ℝ) ^ a / 7 ^ c - 1| < ε

-- Local coverage by the two ratios of three independent Cantor sets.
def H2 : Prop :=
  let survivor := fun (b : ℕ) (x : ℝ) =>
    0 ≤ x ∧ x ≤ 1 / 2 ∧
    ∀ j : ℕ, ∃ m : ℕ, (m : ℝ) ≤ x * b ^ j ∧ x * b ^ j ≤ m + 1 / 2
  ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
    ∀ r s : ℝ, |r - 1| < ε → |s - 1| < ε →
      ∃ x : ℝ, δ ≤ x ∧ survivor 3 x ∧ survivor 5 (r * x) ∧ survivor 7 (s * x)

lemma digits (p d a : ℕ) (hp : 1 < p) (hd : p = 2 * d + 1)
    (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1 / 2 ∧
    ∀ j : ℕ, ∃ m : ℕ, (m : ℝ) ≤ x * p ^ j ∧ x * p ^ j ≤ m + 1 / 2) (k : ℕ) :
    (⌊x * (p : ℝ) ^ a⌋₊ / p ^ k) % p ≤ d := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  rw [← Nat.floor_div_natCast, Nat.cast_pow]
  by_cases h : a ≤ k
  · have ht : x * (p : ℝ) ^ a / p ^ k < 1 := by
      rw [div_lt_iff₀ (by positivity), one_mul]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_left (by positivity) (by linarith [hx.2.1]))
        (pow_le_pow_right₀ hp'.le h)
    rw [Nat.floor_eq_zero.mpr ht]
    simp
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, a = j + 1 + k := ⟨a - k - 1, by omega⟩
    rw [hj, pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity), pow_succ,
      ← mul_assoc]
    obtain ⟨m, hm, hu⟩ := hx.2.2 j
    have hl : m * p ≤ ⌊x * (p : ℝ) ^ j * p⌋₊ := by
      apply Nat.le_floor
      push_cast
      exact mul_le_mul_of_nonneg_right hm hp0.le
    have hr : ⌊x * (p : ℝ) ^ j * p⌋₊ < m * p + d + 1 := by
      apply Nat.floor_lt (by have := hx.1; positivity) |>.mpr
      push_cast
      have he : (p : ℝ) = 2 * d + 1 := by exact_mod_cast hd
      linarith [mul_le_mul_of_nonneg_right hu hp0.le]
    generalize ⌊x * (p : ℝ) ^ j * p⌋₊ = n at *
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.mul_add_mod_self_right]
    exact (Nat.mod_le _ _).trans (by omega)

theorem main : H1 → H2 → OMA.R_Erdos376_erdos_376_R1.H2 := by
  intro ha hg N
  obtain ⟨ε, δ, he, hd, hg'⟩ := hg
  obtain ⟨a, b, c, hl, hr, hs⟩ := ha ε he (N / δ)
  obtain ⟨x, hx, h3, h5, h7⟩ := hg' _ _ hr hs
  refine ⟨⌊x * (3 : ℝ) ^ a⌋₊, Nat.le_floor ?_, digits 3 1 a (by decide) (by decide) x h3, ?_, ?_⟩
  · rw [mul_comm]
    exact ((div_le_iff₀ hd).mp hl).trans (mul_le_mul_of_nonneg_left hx (by positivity))
  · have ht := digits 5 2 b (by decide) (by decide) _ h5
    norm_num at ht
    rw [mul_comm _ x, mul_assoc, div_mul_cancel₀ _ (by positivity)] at ht
    exact ht
  · have ht := digits 7 3 c (by decide) (by decide) _ h7
    norm_num at ht
    rw [mul_comm _ x, mul_assoc, div_mul_cancel₀ _ (by positivity)] at ht
    exact ht

end OMA.R_Erdos376_erdos_376_R1_H2_R2
