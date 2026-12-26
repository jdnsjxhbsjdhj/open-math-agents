import FormalConjectures.ErdosProblems.«1146»

/-!
Splits the essential-component property for `3`-smooth numbers across low-density sets
`0 < σ(B) ≤ 1 / 2` (`H1`) and high-density sets `1 / 2 < σ(B) < 1` (`H2`).
-/

namespace OMA.R_Erdos1146_erdos_1146_R2

open scoped Pointwise Classical

/-- Low-density regime `0 < schnirelmannDensity B ≤ 1 / 2`. -/
def H1 : Prop :=
  ∀ B : Set ℕ,
    let b := schnirelmannDensity B
    0 < b → b ≤ 1 / 2 →
      schnirelmannDensity (({ k | ∃ m n : ℕ, k = 2 ^ m * 3 ^ n } ∪ {0}) + (B ∪ {0})) > b

/-- High-density regime `1 / 2 < schnirelmannDensity B < 1`. -/
def H2 : Prop :=
  ∀ B : Set ℕ,
    let b := schnirelmannDensity B
    1 / 2 < b → b < 1 →
      schnirelmannDensity (({ k | ∃ m n : ℕ, k = 2 ^ m * 3 ^ n } ∪ {0}) + (B ∪ {0})) > b

theorem main : H1 → H2 → type_of% @Erdos1146.erdos_1146 := by
  intro h1 h2 B b hb0 hb1
  by_cases hle : b ≤ 1 / 2
  · exact h1 B hb0 hle
  · exact h2 B (lt_of_not_ge hle) hb1

end OMA.R_Erdos1146_erdos_1146_R2
