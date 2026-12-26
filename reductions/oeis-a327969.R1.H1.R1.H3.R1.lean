import OMAReductions.R_oeis_a327969_R1_H1_R1

/-!
Split H3 at y = 300.
-/

namespace OMA.R_oeis_a327969_R1_H1_R1_H3_R1

open OMA.S_oeis_a327969

def H1 : Prop :=
  ∀ y : ℕ, y ≤ 300 → Relation.ReflTransGen Move 128 y → ∀ k : ℕ, 0 < k →
    ad y ≠ ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

def H2 : Prop :=
  ∀ y : ℕ, 300 < y → Relation.ReflTransGen Move 128 y → ∀ k : ℕ, 0 < k →
    ad y ≠ ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

theorem main : H1 → H2 → OMA.R_oeis_a327969_R1_H1_R1.H3 := by
  intro h1 h2 y
  by_cases hle : y ≤ 300
  · exact h1 y hle
  · exact h2 y (by omega)

end OMA.R_oeis_a327969_R1_H1_R1_H3_R1
