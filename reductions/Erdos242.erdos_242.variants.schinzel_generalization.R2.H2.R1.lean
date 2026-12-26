import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R2

namespace OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2_H2_R1

-- A power congruent to -1 leaves a unit fraction after the first subtraction.
def H1 : Prop :=
  ∀ n x : ℕ, 2 ≤ n → 1 ≤ x →
    ∃ y z : ℕ, x < y ∧ y < z ∧
      (1 : ℚ) / (n * x : ℕ) = 1 / y + 1 / z

-- For the residual b/N, search for a small divisor d of N².
-- The last divisibility test ensures that the complementary denominator is integral.
def H2 : Prop :=
  ∀ a q : ℕ, 4 ≤ a → q.Prime → (∀ i : ℕ, 1 ≤ i → ¬ a ∣ q ^ i + 1) →
    ∃ k x b d : ℕ, 1 ≤ k ∧ 1 ≤ x ∧ 0 < b ∧ a * x = q ^ k + b ∧
      let N := q ^ k * x
      0 < d ∧ d < N ∧ d ∣ N ^ 2 ∧ b ∣ N + d ∧
      x < (N + d) / b ∧ d ∣ N * ((N + d) / b)

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2.H2 := by
  intro h1 h2 a q ha hq
  by_cases h : ∃ i : ℕ, 1 ≤ i ∧ a ∣ q ^ i + 1
  · obtain ⟨i, hi, x, hx⟩ := h
    have xp : 0 < x := Nat.pos_of_ne_zero (by intro e; simp [e] at hx)
    have hn : 2 ≤ q ^ i := le_trans hq.two_le (Nat.le_self_pow (by omega) q)
    obtain ⟨y,z,hy,hz,he⟩ := h1 _ _ hn xp
    refine ⟨i, hi, x, y, z, xp, hy, hz, ?_⟩
    rw [add_assoc, ← he, Nat.cast_mul]
    have hn' : (q ^ i : ℕ) ≠ 0 := by omega
    field_simp
    exact_mod_cast hx.symm
  · push Not at h
    obtain ⟨k,x,b,d,hk,hx,hb,hae,hd,hdn,_,hdiv,hxy,hz⟩ := h2 a q ha hq h
    let n := q ^ k
    let N := n * x
    let y := (N + d) / b
    have he : b * y = N + d := Nat.mul_div_cancel' hdiv
    obtain ⟨z, hz⟩ : d ∣ N * y := hz
    have yp : 0 < y := lt_trans hx hxy
    have hyz : y < z := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
      rw [← hz]
      exact Nat.mul_lt_mul_of_pos_right hdn yp
    refine ⟨k,hk,x,y,z,hx,hxy,hyz,?_⟩
    have np : 0 < n := pow_pos hq.pos _
    have zp := lt_trans yp hyz
    change (a : ℚ) / n = 1 / x + 1 / y + 1 / z
    have e1 : (a : ℚ) * x = n + (b : ℚ) := by exact_mod_cast hae
    have e2 : (b : ℚ) * y = (n : ℚ) * x + d := by exact_mod_cast he
    have e3 : (n : ℚ) * x * y = (d : ℚ) * z := by exact_mod_cast hz
    field_simp
    linear_combination (y : ℚ) * z * e1 + (z : ℚ) * e2 - e3

end OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2_H2_R1
