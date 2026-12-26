import OMAStatements.S_mo_262396

/-!
# Counterexample at `x = 2` (`X > 2`) and Chebyshev Upper Bound `ϑ(x) ≤ π(x) log x` for mo-262396

At `x = 2`, `Li 2 = 0 ≤ 1 = π(2)` whereas `theta 2 = log 2 < 2`, forcing every valid threshold `X`
in `mo-262396` to satisfy `2 < X`; moreover, for all `2 ≤ x`, `0 ≤ theta x ≤ π(⌊x⌋₊) * log x`.
-/

namespace OMA.R_mo_262396_R1

open OMA.S_mo_262396

/-- Failure of the implication at `x = 2` and Chebyshev bound `theta x ≤ π(⌊x⌋₊) * Real.log x`. -/
def H1 : Prop :=
  Li 2 ≤ (Nat.primeCounting ⌊(2 : ℝ)⌋₊ : ℝ) ∧
  theta 2 < 2 ∧
  ∀ x : ℝ, 2 ≤ x → 0 ≤ theta x ∧ theta x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x

/-- `Li x ≤ π(⌊x⌋₊) → x ≤ theta x` equipped with `2 < X` and Chebyshev's upper inequality. -/
def H2 : Prop :=
  ∃ X : ℝ, 2 < X ∧ ∀ x : ℝ, X ≤ x →
    theta x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x →
    Li x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) → x ≤ theta x

theorem main : H1 → H2 → type_of% @OMA.S_mo_262396.main := by
  rintro ⟨_, _, hcheb⟩ ⟨X, hX2, h2⟩
  refine ⟨X, fun x hx hLi => ?_⟩
  exact h2 x hx (hcheb x (by linarith)).2 hLi

end OMA.R_mo_262396_R1
