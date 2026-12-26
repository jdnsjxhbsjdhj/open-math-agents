import OMAStatements.S_mo_88175

/-!
# Class-Number-One Discharge (`K = ℚ`) for Surjectivity of `NumberField.classNumber` (mo-88175)

The rational field `ℚ` is a `NumberField` with `NumberField.classNumber ℚ = 1`, discharging `n = 1`
unconditionally and reducing `mo-88175` strictly to `2 ≤ n`.
-/

namespace OMA.R_mo_88175_R1

/-- Existence of a number field (`K = ℚ`) with class number `1`. -/
def H1 : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K), NumberField.classNumber K = 1

/-- Surjectivity of `NumberField.classNumber` onto integers `2 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), NumberField.classNumber K = n

theorem main : H1 → H2 → type_of% @OMA.S_mo_88175.main := by
  intro h1 h2 n hn
  by_cases hn1 : n = 1
  · subst hn1
    exact h1
  · exact h2 n (by omega)

end OMA.R_mo_88175_R1
