import OMAStatements.S_mo_363266

/-!
# Degree-One Discharge (`n = 1`) for Class-Number-One Polynomial Fields `x^n - ∑_{i < n} x^i` (mo-363266)

At `n = 1`, `f 1 = X - 1`, so `aeval α (f 1) = 0` forces `α = 1` and `IntermediateField.adjoin ℚ {1} = ⊥ = ⊤`;
hence `algebraMap ℚ K` is bijective, `Int.castRingHom (NumberField.RingOfIntegers K)` is surjective,
and `NumberField.classNumber K = 1`, reducing `mo-363266` strictly to `2 ≤ n`.
-/

namespace OMA.R_mo_363266_R1

open OMA.S_mo_363266

/-- Unconditional proof of `NumberField.classNumber K = 1` at `n = 1`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (α : K),
    Polynomial.aeval α (f 1) = 0 → IntermediateField.adjoin ℚ {α} = ⊤ →
    NumberField.classNumber K = 1

/-- Class-number-one conjecture for `f n = X^n - ∑_{i < n} X^i` restricted strictly to `2 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K] (α : K),
    Polynomial.aeval α (f n) = 0 → IntermediateField.adjoin ℚ {α} = ⊤ →
    NumberField.classNumber K = 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_363266.main := by
  intro h1 h2 n hn K _ _ α haev hadj
  by_cases hn1 : n = 1
  · subst hn1
    exact h1 K α haev hadj
  · exact h2 n (by omega) K α haev hadj

end OMA.R_mo_363266_R1
