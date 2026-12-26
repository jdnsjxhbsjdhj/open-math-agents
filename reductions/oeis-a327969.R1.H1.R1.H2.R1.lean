import OMAReductions.R_oeis_a327969_R1_H1_R1

/-!
Split H2 at u = 300.
-/

namespace OMA.R_oeis_a327969_R1_H1_R1_H2_R1

open OMA.S_oeis_a327969

def H1 : Prop :=
  ∀ u : ℕ, u ≤ 300 → Relation.ReflTransGen Move 128 u → ∀ k : ℕ, 0 < k →
    u ≠ ∑ i ∈ Finset.range k, ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j

def H2 : Prop :=
  ∀ u : ℕ, 300 < u → Relation.ReflTransGen Move 128 u → ∀ k : ℕ, 0 < k →
    u ≠ ∑ i ∈ Finset.range k, ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j

theorem main : H1 → H2 → OMA.R_oeis_a327969_R1_H1_R1.H2 := by
  intro h1 h2 u
  by_cases hle : u ≤ 300
  · exact h1 u hle
  · exact h2 u (by omega)

end OMA.R_oeis_a327969_R1_H1_R1_H2_R1
