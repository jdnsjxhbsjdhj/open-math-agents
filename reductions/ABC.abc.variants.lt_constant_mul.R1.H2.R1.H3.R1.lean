import OMAReductions.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1

/-!
# Unit-Fraction Exponent Reduction and 2-Adic Parity Split for `ABC.abc.variants.lt_constant_mul.R1.H2.R1.H3`

Unconditionally proves:
1. **Unit-fraction exponent reduction**: since `0 < A * B * C` implies `1 ≤ ABC.radical (A * B * C)`,
   any `δ > 0` dominates a unit fraction `1 / (m : ℝ)` (`1 ≤ m`) with
   `(radical : ℝ) ^ (1 + 1 / m) ≤ (radical : ℝ) ^ (1 + δ)`.
2. **2-adic structural classification of `16 ∣ A * B * C`** for pairwise coprime `A + B = C` with
   `A = u ^ 4` and `C = v ^ 4`:
   - If `Even B`, then `A` and `C` are both odd (forcing `Odd u`, `Odd v`, and `16 ∣ B`).
   - If `Odd B`, then exactly one of `A, C` is even (forcing `16 ∣ A ∧ Odd C` or `16 ∣ C ∧ Odd A`).

Splits `ABC.abc.variants.lt_constant_mul.R1.H2.R1.H3` cleanly into:
- `H1`: `16 ∣ B` with `Odd u` and `Odd v`, at unit-fraction exponents `1 / m`;
- `H2`: `Odd B` with `(16 ∣ A ∧ Odd C) ∨ (16 ∣ C ∧ Odd A)`, at unit-fraction exponents `1 / m`.
-/

namespace OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1

private lemma radical_pos_of_pos (n : ℕ) : 1 ≤ ABC.radical n := by
  unfold ABC.radical
  exact Finset.one_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le

private lemma odd_of_pow_four_odd {u : ℕ} (h : Odd (u ^ 4)) : Odd u := by
  rcases Nat.even_or_odd u with ⟨k, rfl⟩ | hodd
  · exfalso
    obtain ⟨m, hm⟩ := h
    have : (k + k) ^ 4 = 2 * (8 * k ^ 4) := by ring
    omega
  · exact hodd

private lemma sixteen_dvd_pow_four_of_even {u : ℕ} (h : Even (u ^ 4)) : 16 ∣ u ^ 4 := by
  rcases Nat.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨k ^ 4, ?_⟩
    ring
  · exfalso
    obtain ⟨m, hm⟩ := h
    have : (2 * k + 1) ^ 4 = 2 * (8 * k ^ 4 + 16 * k ^ 3 + 12 * k ^ 2 + 4 * k) + 1 := by ring
    omega

/-- Even-`B` branch (`16 ∣ B`, `Odd u`, `Odd v`) at unit-fraction exponents `δ = 1 / m`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ M : ℕ, ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C →
    ({A, B, C} : Set ℕ).Pairwise Nat.Coprime → A + B = C →
    (∃ u : ℕ, Odd u ∧ A = u ^ 4) → (∃ v : ℕ, Odd v ∧ C = v ^ 4) → 16 ∣ B →
    (ABC.radical (A * B * C) : ℝ) ^ (1 + 1 / (m : ℝ)) < C → C ≤ M

/-- Odd-`B` branch (`(16 ∣ A ∧ Odd C) ∨ (16 ∣ C ∧ Odd A)`) at unit-fraction exponents `δ = 1 / m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ M : ℕ, ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C →
    ({A, B, C} : Set ℕ).Pairwise Nat.Coprime → A + B = C →
    (∃ u : ℕ, A = u ^ 4) → (∃ v : ℕ, C = v ^ 4) →
    Odd B → ((16 ∣ A ∧ Odd C) ∨ (16 ∣ C ∧ Odd A)) →
    (ABC.radical (A * B * C) : ℝ) ^ (1 + 1 / (m : ℝ)) < C → C ≤ M

theorem main : H1 → H2 → OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1.H3 := by
  intro h1 h2 δ hδ
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hδ
  have hm : 1 ≤ m₀ + 1 := by omega
  have hleδ : 1 / ((m₀ + 1 : ℕ) : ℝ) ≤ δ := by
    push_cast
    exact le_of_lt hm₀
  obtain ⟨M₁, hM₁⟩ := h1 (m₀ + 1) hm
  obtain ⟨M₂, hM₂⟩ := h2 (m₀ + 1) hm
  refine ⟨max M₁ M₂, fun A B C hA hB hC hcop hsum ⟨u, hAu⟩ ⟨v, hCv⟩ h16 hrad => ?_⟩
  have hrad1 : (1 : ℝ) ≤ (ABC.radical (A * B * C) : ℝ) := by
    exact_mod_cast radical_pos_of_pos (A * B * C)
  have hrad_m : (ABC.radical (A * B * C) : ℝ) ^ (1 + 1 / ((m₀ + 1 : ℕ) : ℝ)) < C :=
    lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hrad1 (by linarith)) hrad
  rcases Nat.even_or_odd B with hBe | hBo
  · have hAodd : Odd A := by
      rcases Nat.even_or_odd A with hAe | hAo
      · exfalso
        have hAB : Nat.Coprime A B := by
          by_cases hne : A = B
          · subst hne
            have hAC : Nat.Coprime A C := hcop (by simp) (by simp) (by omega)
            have h2A : 2 ∣ A := even_iff_two_dvd.mp hAe
            have h2C : 2 ∣ C := by
              obtain ⟨k, hk⟩ := h2A
              exact ⟨2 * k, by omega⟩
            have hdvd : 2 ∣ Nat.gcd A C := Nat.dvd_gcd h2A h2C
            rw [hAC.gcd_eq_one] at hdvd
            omega
          · exact hcop (by simp) (by simp) hne
        have hdvd : 2 ∣ Nat.gcd A B :=
          Nat.dvd_gcd (even_iff_two_dvd.mp hAe) (even_iff_two_dvd.mp hBe)
        rw [hAB.gcd_eq_one] at hdvd
        omega
      · exact hAo
    have hCodd : Odd C := by
      obtain ⟨k, hk⟩ := hAodd
      obtain ⟨l, hl⟩ := hBe
      exact ⟨k + l, by omega⟩
    have hcopAC : Nat.Coprime 16 (A * C) := by
      have h2A : Nat.Coprime 2 A := Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro h2; obtain ⟨k, hk⟩ := hAodd; obtain ⟨l, hl⟩ := h2; omega)
      have h2C : Nat.Coprime 2 C := Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro h2; obtain ⟨k, hk⟩ := hCodd; obtain ⟨l, hl⟩ := h2; omega)
      have h16A : Nat.Coprime 16 A := by
        simpa [show (2 : ℕ) ^ 4 = 16 by norm_num] using h2A.pow_left 4
      have h16C : Nat.Coprime 16 C := by
        simpa [show (2 : ℕ) ^ 4 = 16 by norm_num] using h2C.pow_left 4
      exact h16A.mul_right h16C
    have h16B : 16 ∣ B := by
      have h16' : 16 ∣ (A * C) * B := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using h16
      exact hcopAC.dvd_of_dvd_mul_left h16'
    have huodd : Odd u := odd_of_pow_four_odd (hAu ▸ hAodd)
    have hvodd : Odd v := odd_of_pow_four_odd (hCv ▸ hCodd)
    exact le_trans (hM₁ A B C hA hB hC hcop hsum ⟨u, huodd, hAu⟩ ⟨v, hvodd, hCv⟩ h16B hrad_m)
      (le_max_left M₁ M₂)
  · rcases Nat.even_or_odd A with hAe | hAo
    · have hCodd : Odd C := by
        obtain ⟨k, hk⟩ := hAe
        obtain ⟨l, hl⟩ := hBo
        exact ⟨k + l, by omega⟩
      have h16A : 16 ∣ A := by
        rw [hAu] at hAe ⊢
        exact sixteen_dvd_pow_four_of_even hAe
      exact le_trans (hM₂ A B C hA hB hC hcop hsum ⟨u, hAu⟩ ⟨v, hCv⟩ hBo
        (Or.inl ⟨h16A, hCodd⟩) hrad_m) (le_max_right M₁ M₂)
    · have hCe : Even C := by
        obtain ⟨k, hk⟩ := hAo
        obtain ⟨l, hl⟩ := hBo
        exact ⟨k + l + 1, by omega⟩
      have h16C : 16 ∣ C := by
        rw [hCv] at hCe ⊢
        exact sixteen_dvd_pow_four_of_even hCe
      exact le_trans (hM₂ A B C hA hB hC hcop hsum ⟨u, hAu⟩ ⟨v, hCv⟩ hBo
        (Or.inr ⟨h16C, hAo⟩) hrad_m) (le_max_right M₁ M₂)

end OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1
