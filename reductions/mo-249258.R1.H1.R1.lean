import OMAReductions.R_mo_249258_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_mo_249258_R1_H1_R1

open OMA.S_mo_249258 MulAction

def H1 : Prop :=
  ∀ (p : ℕ), p ≤ 300 → p.Prime → 2 < p →
    ∀ (X : Type) [MetricSpace X] [ProperSpace X] [Nonempty X],
      UniquelyGeodesic X → ∀ f : X → X, Isometry f → f^[p] = id → ∃ x, f x = x

def H2 : Prop :=
  ∀ (p : ℕ), 300 < p → p.Prime → 2 < p →
    ∀ (X : Type) [MetricSpace X] [ProperSpace X] [Nonempty X],
      UniquelyGeodesic X → ∀ f : X → X, Isometry f → f^[p] = id → ∃ x, f x = x

theorem main : H1 → H2 → OMA.R_mo_249258_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_mo_249258_R1_H1_R1
