import OMAReductions.R_Erdos28_erdos_28_R1_H1_R1_H2_R1

/-!
Split tail 2 ≤ r at r = 302.
-/

namespace OMA.R_Erdos28_erdos_28_R1_H1_R1_H2_R1_H2_R1

open AdditiveCombinatorics

def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → r ≤ 302 → ∀ L : ℕ, ∃ M : ℕ, ∀ (d : ℕ) (S : Finset ℕ),
    S ⊆ Finset.Iic d → (∀ j ≤ d, ∃ u ∈ S, ∃ v ∈ S, u + v = j) → (∀ x ∈ S, ¬ (∀ j ≤ d, ∃ u ∈ (S.erase x), ∃ v ∈ (S.erase x), u + v = j)) →
    (∀ n, sumRep (S : Set ℕ) n ≤ 2*r+3) →
    (∃ n ≤ L, 2*r+1 < sumRep (S : Set ℕ) n) →
    ((Finset.Ioc L d).filter (fun n => sumRep (S : Set ℕ) n ≤ 2)).card ≤ M

def H2 : Prop :=
  ∀ r : ℕ, 302 < r → ∀ L : ℕ, ∃ M : ℕ, ∀ (d : ℕ) (S : Finset ℕ),
    S ⊆ Finset.Iic d → (∀ j ≤ d, ∃ u ∈ S, ∃ v ∈ S, u + v = j) → (∀ x ∈ S, ¬ (∀ j ≤ d, ∃ u ∈ (S.erase x), ∃ v ∈ (S.erase x), u + v = j)) →
    (∀ n, sumRep (S : Set ℕ) n ≤ 2*r+3) →
    (∃ n ≤ L, 2*r+1 < sumRep (S : Set ℕ) n) →
    ((Finset.Ioc L d).filter (fun n => sumRep (S : Set ℕ) n ≤ 2)).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 302
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_Erdos28_erdos_28_R1_H1_R1_H2_R1_H2_R1
