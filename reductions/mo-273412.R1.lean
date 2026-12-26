import OMAStatements.S_mo_273412

/-!
# Short-Interval Width Positivity (`Real.exp 1 ≤ T₀`) and Barrier Positivity for Karatsuba's Conjecture (mo-273412)

Whenever `Real.exp 1 ≤ T` and `0 < A`, `1 ≤ Real.log T`, `0 < 1 / Real.log T ≤ 1`, and `0 < T ^ (-A)`,
ensuring the interval `Set.Icc T (T + 1 / Real.log T)` is nonempty of length at most `1`.
-/

namespace OMA.R_mo_273412_R1

/-- Positivity and `≤ 1` bound for `1 / Real.log T` and positivity of `T ^ (-A)` when `Real.exp 1 ≤ T`. -/
def H1 : Prop :=
  ∀ (A T : ℝ), 0 < A → Real.exp 1 ≤ T →
    0 < 1 / Real.log T ∧ 1 / Real.log T ≤ 1 ∧ 0 < T ^ (-A)

/-- Karatsuba's short-interval critical-line maximum conjecture normalized to `Real.exp 1 ≤ T₀`. -/
def H2 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ T₀ : ℝ, Real.exp 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    0 < 1 / Real.log T → 1 / Real.log T ≤ 1 → 0 < T ^ (-A) →
    ∃ t ∈ Set.Icc T (T + 1 / Real.log T),
      T ^ (-A) ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖

theorem main : H1 → H2 → type_of% @OMA.S_mo_273412.main := by
  rintro h1 ⟨A, hA, T₀, hT₀, h2⟩
  refine ⟨A, hA, T₀, fun T hT => ?_⟩
  obtain ⟨hw_pos, hw_le, hpow⟩ := h1 A T hA (hT₀.trans hT)
  exact h2 T hT hw_pos hw_le hpow

end OMA.R_mo_273412_R1
