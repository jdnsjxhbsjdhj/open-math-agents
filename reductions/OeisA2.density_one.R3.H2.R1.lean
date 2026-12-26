import OMAReductions.R_OeisA2_density_one_R3

/-!
Split H2 at k = 300.
-/

namespace OMA.R_OeisA2_density_one_R3_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ C : ℕ, ∀ m : ℕ,
    ((k : ℤ) + 1) * |∑ j ∈ Finset.range m, (-1 : ℤ) ^
      ((Finset.range j).filter (fun i => OeisA2.a (i + 1) = 2)).card| ≤ (m : ℤ) + C

-- The conversion from integer discrepancy to partial density adapts the proof
-- of OeisA2.density_one.R2.H1 by @PhantasticUniverse, pull request 211374.

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ C : ℕ, ∀ m : ℕ,
    ((k : ℤ) + 1) * |∑ j ∈ Finset.range m, (-1 : ℤ) ^
      ((Finset.range j).filter (fun i => OeisA2.a (i + 1) = 2)).card| ≤ (m : ℤ) + C

-- The conversion from integer discrepancy to partial density adapts the proof
-- of OeisA2.density_one.R2.H1 by @PhantasticUniverse, pull request 211374.

theorem main : H1 → H2 → OMA.R_OeisA2_density_one_R3.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_OeisA2_density_one_R3_H2_R1
