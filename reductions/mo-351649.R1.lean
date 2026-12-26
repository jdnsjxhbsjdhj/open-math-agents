import OMAStatements.S_mo_351649

/-!
# Twin-Prime Center Discharge (`radius n = 1`) for Goldbach Density Exponent in mo-351649

Whenever `2 ≤ n` and `IsPrimePairRadius n 1` holds (`radius n = 1`), `1 / 2 ≤ localDensity n` while
`0 < globalDensity n ≤ 1 / 2`, so `(globalDensity n)^2 ≤ 1 / 4 < localDensity n` and therefore
`densityExponent n < 2` unconditionally, reducing `mo-351649` strictly to centers with `2 ≤ radius n`.
-/

namespace OMA.R_mo_351649_R1

open Filter OMA.S_mo_351649

/-- Unconditional bound `densityExponent n < 2` for every center `n ≥ 2` with `radius n ≤ 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (∃ r : ℕ, IsPrimePairRadius n r) → radius n ≤ 1 →
    densityExponent n < 2

/-- Eventual bound `densityExponent n < 2` restricted to centers with `2 ≤ radius n`. -/
def H2 : Prop :=
  (∀ᶠ n : ℕ in atTop, ∃ r : ℕ, IsPrimePairRadius n r) →
    ∀ᶠ n : ℕ in atTop, 2 ≤ radius n → densityExponent n < 2

theorem main : H1 → H2 → type_of% @OMA.S_mo_351649.main := by
  intro h1 h2 hex
  filter_upwards [eventually_ge_atTop 2, hex, h2 hex] with n hn2 hrad hge2
  by_cases hle1 : radius n ≤ 1
  · exact h1 n hn2 hrad hle1
  · exact hge2 (by omega)

end OMA.R_mo_351649_R1
