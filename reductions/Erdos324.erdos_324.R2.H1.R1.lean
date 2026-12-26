import OMAReductions.R_Erdos324_erdos_324_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_Erdos324_erdos_324_R2_H1_R1

open NumberField IsDedekindDomain
open scoped Classical Polynomial

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
    ∃ P : MvPolynomial (Fin n) ℚ,
      P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧ (n = 2 → P = 1) ∧
      ∀ u : ℝ, 0 < u →
        ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
          (a : Fin (n + 1) → E),
          ∑ i, a i = 0 → (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
          Module.finrank F (IntermediateField.adjoin F {x : E | ∃ i j, a i / a j = x}) ≤ b →
            Height.logHeight a / Module.finrank ℚ E ≤
              (1 + ε) * ((∑ᶠ v : HeightOneSpectrum (𝓞 E),
                  if ∀ i j, v.valuation E (a i) = v.valuation E (a j) then (0 : ℝ)
                  else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E) +
                (∑ᶠ w : HeightOneSpectrum (𝓞 E),
                  ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm) /
                  Module.finrank ℚ E) +
              C * ((Module.finrank ℚ F : ℝ) ^ u *
                (1 + Real.log |NumberField.discr F| / Module.finrank ℚ F))

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
    ∃ P : MvPolynomial (Fin n) ℚ,
      P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧ (n = 2 → P = 1) ∧
      ∀ u : ℝ, 0 < u →
        ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
          (a : Fin (n + 1) → E),
          ∑ i, a i = 0 → (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
          Module.finrank F (IntermediateField.adjoin F {x : E | ∃ i j, a i / a j = x}) ≤ b →
            Height.logHeight a / Module.finrank ℚ E ≤
              (1 + ε) * ((∑ᶠ v : HeightOneSpectrum (𝓞 E),
                  if ∀ i j, v.valuation E (a i) = v.valuation E (a j) then (0 : ℝ)
                  else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E) +
                (∑ᶠ w : HeightOneSpectrum (𝓞 E),
                  ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm) /
                  Module.finrank ℚ E) +
              C * ((Module.finrank ℚ F : ℝ) ^ u *
                (1 + Real.log |NumberField.discr F| / Module.finrank ℚ F))

theorem main : H1 → H2 → OMA.R_Erdos324_erdos_324_R2.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_Erdos324_erdos_324_R2_H1_R1
