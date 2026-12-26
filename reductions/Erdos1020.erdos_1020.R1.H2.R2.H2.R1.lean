import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R2

/-!
Split tail 3 ≤ r at r = 303.
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R2_H2_R1

open Finset
open scoped Pointwise

def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → r ≤ 303 → ∀ n k : ℕ, 2 ≤ k → r*k < n →
    (r*k-1).choose r < (n.choose r - (n-k+1).choose r) →
    ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = r) → ¬ H.HasHypergraphMatching k →
    (∀ C : Finset (Fin n), C.card = k-1 → ∃ e ∈ H, Disjoint e C) →
    k * H.card ≤ n.choose r * (k-1) → H.card ≤ (n.choose r - (n-k+1).choose r)

def H2 : Prop :=
  ∀ r : ℕ, 303 < r → ∀ n k : ℕ, 2 ≤ k → r*k < n →
    (r*k-1).choose r < (n.choose r - (n-k+1).choose r) →
    ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = r) → ¬ H.HasHypergraphMatching k →
    (∀ C : Finset (Fin n), C.card = k-1 → ∃ e ∈ H, Disjoint e C) →
    k * H.card ≤ n.choose r * (k-1) → H.card ≤ (n.choose r - (n-k+1).choose r)

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R2.H2 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 303
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_Erdos1020_erdos_1020_R1_H2_R2_H2_R1
