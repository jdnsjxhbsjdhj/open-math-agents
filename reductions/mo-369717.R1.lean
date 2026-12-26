import OMAStatements.S_mo_369717
import Mathlib

/-!
# Base Evaluation `mertens 1 = 1` and Nonnegative Monotonicity of `weightSum` for mo-369717

Evaluates `mertens 1 = 1` and proves `0 ≤ weightSum a x ≤ weightSum a y` whenever `∀ n, 0 ≤ a n`
and `0 ≤ x ≤ y`.
-/

namespace OMA.R_mo_369717_R1

open Filter OMA.S_mo_369717

/-- Base value `mertens 1 = 1` and monotonicity `0 ≤ weightSum a x ≤ weightSum a y` for `0 ≤ x ≤ y`. -/
def H1 : Prop :=
  mertens 1 = 1 ∧
  ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) →
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → 0 ≤ weightSum a x ∧ weightSum a x ≤ weightSum a y

/-- Truncated Mertens oscillation lower bound equipped with `mertens 1 = 1` and `weightSum` monotonicity. -/
def H2 : Prop :=
  mertens 1 = 1 →
  ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) →
    (∀ x y : ℝ, 0 ≤ x → x ≤ y → 0 ≤ weightSum a x ∧ weightSum a x ≤ weightSum a y) →
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      c * Real.sqrt x / Real.log x ≤ weightSum a x) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ 1 < x ∧
        C * x ^ (zeroSupremum - ε) ≤ |truncated a x|

theorem main : H1 → H2 → type_of% @OMA.S_mo_369717.main := by
  rintro ⟨hm1, hws⟩ h2 a ha
  exact h2 hm1 a ha (hws a ha)

end OMA.R_mo_369717_R1
