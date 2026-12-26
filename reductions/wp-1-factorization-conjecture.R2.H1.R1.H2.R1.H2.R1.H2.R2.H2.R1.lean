import OMAReductions.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Odd n → 3 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree n →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        3 * n - 3 < 2 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        n < 2 * ((A ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        3 * n < ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card +
          4 * max (A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card
            (Aᶜ.filter (fun x => ∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y)).card + 4) →
      (∀ A : Finset (Fin (2 * n)), A.card = n → ∀ w ∈ Aᶜ,
        2 * (Aᶜ.filter (fun x => x ≠ w ∧ ¬ G.Adj w x)).card + 1 = n →
        (∀ x ∈ Aᶜ, (∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y) → x = w ∨ ¬ G.Adj w x) →
        8 * n < 3 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card +
          4 * (A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card + 9) →
          Nonempty (G.lineGraph.Coloring (Fin n))

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → 3 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree n →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        3 * n - 3 < 2 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        n < 2 * ((A ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        3 * n < ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card +
          4 * max (A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card
            (Aᶜ.filter (fun x => ∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y)).card + 4) →
      (∀ A : Finset (Fin (2 * n)), A.card = n → ∀ w ∈ Aᶜ,
        2 * (Aᶜ.filter (fun x => x ≠ w ∧ ¬ G.Adj w x)).card + 1 = n →
        (∀ x ∈ Aᶜ, (∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y) → x = w ∨ ¬ G.Adj w x) →
        8 * n < 3 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card +
          4 * (A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card + 9) →
          Nonempty (G.lineGraph.Coloring (Fin n))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1
