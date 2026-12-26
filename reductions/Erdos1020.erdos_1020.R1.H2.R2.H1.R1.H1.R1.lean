import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R2_H1_R1

/-!
Split H1 interval 3 ≤ r at r = 303.
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R2_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → r ≤ 303 → ∀ n k : ℕ, 2 ≤ k → r*k < n →
    (n.choose r - (n-k+1).choose r) ≤ (r*k-1).choose r →
    ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = r) →
    ¬ H.HasHypergraphMatching k →
    (∀ C : Finset (Fin n), C.card = k-1 → ∃ e ∈ H, Disjoint e C) →
    k * H.card ≤ n.choose r * (k-1) →
    (Finset.univ.filter (fun i : Fin n => i.val < r)) ∈ H →
    H.card ≤ (r*k-1).choose r

def H2 : Prop :=
  ∀ r : ℕ, 303 < r → ∀ n k : ℕ, 2 ≤ k → r*k < n →
    (n.choose r - (n-k+1).choose r) ≤ (r*k-1).choose r →
    ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = r) →
    ¬ H.HasHypergraphMatching k →
    (∀ C : Finset (Fin n), C.card = k-1 → ∃ e ∈ H, Disjoint e C) →
    k * H.card ≤ n.choose r * (k-1) →
    (Finset.univ.filter (fun i : Fin n => i.val < r)) ∈ H →
    H.card ≤ (r*k-1).choose r

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 303
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_Erdos1020_erdos_1020_R1_H2_R2_H1_R1_H1_R1
