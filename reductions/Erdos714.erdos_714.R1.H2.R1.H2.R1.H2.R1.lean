import OMAReductions.R_Erdos714_erdos_714_R1_H2_R1_H2_R1

/-!
Split tail 4 ≤ r at r = 304.
-/

namespace OMA.R_Erdos714_erdos_714_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ r : ℕ, 4 ≤ r → r ≤ 304 → ∃ D K : ℕ, 1 ≤ D ∧ ∀ k : ℕ, K ≤ k →
    let q : ℕ := 2 ^ k
    ∃ B : Fin (q ^ r) → Finset (Fin (q ^ r)), (∀ I J : Finset (Fin (q ^ r)), I.card = r → J.card = r →
        ∃ i ∈ I, ∃ j ∈ J, j ∉ B i) ∧
      q ^ (2 * r - 1) ≤ D * ∑ i, (B i).card

def H2 : Prop :=
  ∀ r : ℕ, 304 < r → ∃ D K : ℕ, 1 ≤ D ∧ ∀ k : ℕ, K ≤ k →
    let q : ℕ := 2 ^ k
    ∃ B : Fin (q ^ r) → Finset (Fin (q ^ r)), (∀ I J : Finset (Fin (q ^ r)), I.card = r → J.card = r →
        ∃ i ∈ I, ∃ j ∈ J, j ∉ B i) ∧
      q ^ (2 * r - 1) ≤ D * ∑ i, (B i).card

theorem main : H1 → H2 → OMA.R_Erdos714_erdos_714_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 304
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_Erdos714_erdos_714_R1_H2_R1_H2_R1_H2_R1
