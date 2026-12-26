import OMAReductions.R_Erdos544_erdos_544_parts_ii_R1_H2_R1_H2_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_Erdos544_erdos_544_parts_ii_R1_H2_R1_H2_R1_H2_R1

open Finset Classical

def H1 : Prop :=
  ∀ m c : ℕ, m ≤ 300 → 2 ≤ m → 0 < c → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ N r : ℕ, k/m ≤ r →
    (∃ a : ℕ, N ≤ a+r+(k-1)/m+1 ∧ ∃ J : SimpleGraph (Fin a),
      (∀ x y z, ¬ (J.Adj x y ∧ J.Adj y z ∧ J.Adj x z)) ∧
      ¬ ∃ I : Finset (Fin a), I.card = k-1 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ J.Adj i j) →
    ∀ G : SimpleGraph (Fin N),
    (∀ a b d, ¬ (G.Adj a b ∧ G.Adj b d ∧ G.Adj a d)) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    (¬ ∃ I : Finset (Fin N), I.card = k+1 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) →
    (∀ A : Finset (Fin N), (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
      ∃ I : Finset (Fin N), I.card = k ∧ (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) ∧ Disjoint I A) →
    (∀ v, r ≤ (univ.filter (G.Adj v)).card ∧ (univ.filter (G.Adj v)).card ≤ k) →
    (∀ t : ℕ, 24*m^2*t * (1+2^(24*m^2*t)) ≤ k →
      ∀ A B : Finset (Fin N), k/m ≤ A.card → 2*B.card ≤ k/m →
        ∃ w ∉ B, t ≤ (A.filter (G.Adj w)).card) →
    (∃ x y, x ≠ y ∧ k ≤ c*(univ.filter (fun z => G.Adj x z ∧ G.Adj y z)).card) →
    ∃ D : Finset (Fin N), D.card ≤ r ∧ ∀ I : Finset (Fin N), I.card = k →
      (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) → ¬ Disjoint I D

def H2 : Prop :=
  ∀ m c : ℕ, 300 < m → 2 ≤ m → 0 < c → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ N r : ℕ, k/m ≤ r →
    (∃ a : ℕ, N ≤ a+r+(k-1)/m+1 ∧ ∃ J : SimpleGraph (Fin a),
      (∀ x y z, ¬ (J.Adj x y ∧ J.Adj y z ∧ J.Adj x z)) ∧
      ¬ ∃ I : Finset (Fin a), I.card = k-1 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ J.Adj i j) →
    ∀ G : SimpleGraph (Fin N),
    (∀ a b d, ¬ (G.Adj a b ∧ G.Adj b d ∧ G.Adj a d)) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    (¬ ∃ I : Finset (Fin N), I.card = k+1 ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) →
    (∀ A : Finset (Fin N), (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
      ∃ I : Finset (Fin N), I.card = k ∧ (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) ∧ Disjoint I A) →
    (∀ v, r ≤ (univ.filter (G.Adj v)).card ∧ (univ.filter (G.Adj v)).card ≤ k) →
    (∀ t : ℕ, 24*m^2*t * (1+2^(24*m^2*t)) ≤ k →
      ∀ A B : Finset (Fin N), k/m ≤ A.card → 2*B.card ≤ k/m →
        ∃ w ∉ B, t ≤ (A.filter (G.Adj w)).card) →
    (∃ x y, x ≠ y ∧ k ≤ c*(univ.filter (fun z => G.Adj x z ∧ G.Adj y z)).card) →
    ∃ D : Finset (Fin N), D.card ≤ r ∧ ∀ I : Finset (Fin N), I.card = k →
      (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) → ¬ Disjoint I D

theorem main : H1 → H2 → OMA.R_Erdos544_erdos_544_parts_ii_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m c
  by_cases hle : m ≤ 300
  · exact h1 m c hle
  · exact h2 m c (by omega)

end OMA.R_Erdos544_erdos_544_parts_ii_R1_H2_R1_H2_R1_H2_R1
