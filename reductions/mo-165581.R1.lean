import OMAStatements.S_mo_165581

/-!
# Dyadic-Logarithm Threshold Normalization (`Real.exp 2 ≤ X₀`) and Window Non-Degeneracy (mo-165581)

Normalizing `X₀` to `Real.exp 2 ≤ X₀` ensures `1 < X₀`, `2 ≤ Real.log X`, `0 < X ^ θ`, and strict
non-degeneracy `X ^ θ / Real.log X < X ^ θ * Real.log X` of the modulus search window for all `X₀ ≤ X`.
-/

namespace OMA.R_mo_165581_R1

/-- Threshold bounds `1 < Real.exp 2`, `2 ≤ Real.log X`, and `X ^ θ / Real.log X < X ^ θ * Real.log X`. -/
def H1 : Prop :=
  1 < Real.exp 2 ∧
  ∀ (θ X : ℝ), 0 < θ → Real.exp 2 ≤ X →
    2 ≤ Real.log X ∧ 0 < X ^ θ ∧ X ^ θ / Real.log X < X ^ θ * Real.log X

/-- Small modular remainder conjecture `mo-165581` normalized to `Real.exp 2 ≤ X₀`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ θ γ : ℝ, 0 < θ → θ < γ → γ < 1 →
      ∃ X₀ : ℝ, Real.exp 2 ≤ X₀ ∧
        ∀ X : ℝ, X₀ ≤ X →
          2 ≤ Real.log X → X ^ θ / Real.log X < X ^ θ * Real.log X →
          ∀ q : ℕ, X ^ γ < (q : ℝ) → (q : ℝ) < X →
            ∃ k r : ℕ, X ^ θ / Real.log X < (k : ℝ) ∧
              (k : ℝ) < X ^ θ * Real.log X ∧
              Nat.ModEq k q r ∧ (r : ℝ) ≤ C * Real.log X

theorem main : H1 → H2 → type_of% @OMA.S_mo_165581.main := by
  rintro ⟨he2, hwin⟩ ⟨C, hC, h2⟩
  refine ⟨C, hC, fun θ γ hθ hθγ hγ1 => ?_⟩
  obtain ⟨X₀, hX₀, hX⟩ := h2 θ γ hθ hθγ hγ1
  refine ⟨X₀, lt_of_lt_of_le he2 hX₀, fun X hXX₀ q hq1 hq2 => ?_⟩
  obtain ⟨hlog, _, hlt⟩ := hwin θ X hθ (hX₀.trans hXX₀)
  exact hX X hXX₀ hlog hlt q hq1 hq2

end OMA.R_mo_165581_R1
