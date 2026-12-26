import OMAReductions.R_Erdos749_erdos_749_R1_H2_R1

/-!
Split tail 2 ≤ k at k = 302.
-/

namespace OMA.R_Erdos749_erdos_749_R1_H2_R1_H2_R1

open Filter Set Pointwise AdditiveCombinatorics Asymptotics
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 302 → ∃ (A : Set ℕ) (C N0 : ℕ),
      (∀ n : ℕ, sumRep A n ≤ C) ∧
      (∀ N : ℕ, N0 ≤ N →
        (k - 1) * N ≤ k * ((Finset.range N).filter (fun n => n ∈ A + A)).card)

def H2 : Prop :=
  ∀ k : ℕ, 302 < k → ∃ (A : Set ℕ) (C N0 : ℕ),
      (∀ n : ℕ, sumRep A n ≤ C) ∧
      (∀ N : ℕ, N0 ≤ N →
        (k - 1) * N ≤ k * ((Finset.range N).filter (fun n => n ∈ A + A)).card)

theorem main : H1 → H2 → OMA.R_Erdos749_erdos_749_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 302
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos749_erdos_749_R1_H2_R1_H2_R1
