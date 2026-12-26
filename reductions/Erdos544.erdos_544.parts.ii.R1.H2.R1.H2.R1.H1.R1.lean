import OMAReductions.R_Erdos544_erdos_544_parts_ii_R1_H2_R1_H2_R1

/-!
Split H1 interval 2 ≤ m at m = 302.
-/

namespace OMA.R_Erdos544_erdos_544_parts_ii_R1_H2_R1_H2_R1_H1_R1

open Finset Classical

def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 302 → ∃ c K : ℕ, 0 < c ∧ ∀ k : ℕ, K ≤ k → ∀ N : ℕ,
    ∀ G : SimpleGraph (Fin N),
    (∀ a b d, ¬ (G.Adj a b ∧ G.Adj b d ∧ G.Adj a d)) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    (¬ ∃ I : Finset (Fin N), I.card = k+1 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) →
    (∀ A : Finset (Fin N), (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
      ∃ I : Finset (Fin N), I.card = k ∧ (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) ∧ Disjoint I A) →
    (∀ v, k/m ≤ (univ.filter (G.Adj v)).card ∧ (univ.filter (G.Adj v)).card ≤ k) →
    (∀ t : ℕ, 24*m^2*t * (1+2^(24*m^2*t)) ≤ k →
      ∀ A B : Finset (Fin N), k/m ≤ A.card → 2*B.card ≤ k/m →
        ∃ w ∉ B, t ≤ (A.filter (G.Adj w)).card) →
    (∀ x y, x ≠ y → c*(univ.filter (fun z => G.Adj x z ∧ G.Adj y z)).card < k) →
    ∃ D : Finset (Fin N), D.card ≤ k/m ∧ ∀ I : Finset (Fin N), I.card = k →
      (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) → ¬ Disjoint I D

def H2 : Prop :=
  ∀ m : ℕ, 302 < m → ∃ c K : ℕ, 0 < c ∧ ∀ k : ℕ, K ≤ k → ∀ N : ℕ,
    ∀ G : SimpleGraph (Fin N),
    (∀ a b d, ¬ (G.Adj a b ∧ G.Adj b d ∧ G.Adj a d)) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    (¬ ∃ I : Finset (Fin N), I.card = k+1 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) →
    (∀ A : Finset (Fin N), (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
      ∃ I : Finset (Fin N), I.card = k ∧ (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) ∧ Disjoint I A) →
    (∀ v, k/m ≤ (univ.filter (G.Adj v)).card ∧ (univ.filter (G.Adj v)).card ≤ k) →
    (∀ t : ℕ, 24*m^2*t * (1+2^(24*m^2*t)) ≤ k →
      ∀ A B : Finset (Fin N), k/m ≤ A.card → 2*B.card ≤ k/m →
        ∃ w ∉ B, t ≤ (A.filter (G.Adj w)).card) →
    (∀ x y, x ≠ y → c*(univ.filter (fun z => G.Adj x z ∧ G.Adj y z)).card < k) →
    ∃ D : Finset (Fin N), D.card ≤ k/m ∧ ∀ I : Finset (Fin N), I.card = k →
      (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) → ¬ Disjoint I D

theorem main : H1 → H2 → OMA.R_Erdos544_erdos_544_parts_ii_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 302
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_Erdos544_erdos_544_parts_ii_R1_H2_R1_H2_R1_H1_R1
