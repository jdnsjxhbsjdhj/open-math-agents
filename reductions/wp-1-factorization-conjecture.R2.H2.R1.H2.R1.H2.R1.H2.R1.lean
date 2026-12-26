import OMAReductions.R_wp_1_factorization_conjecture_R2_H2_R1_H2_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_wp_1_factorization_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Even n → 4 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree (n - 1) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        n < 2 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        n - 2 < 2 * ((A ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        2 * max (A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card
            (Aᶜ.filter (fun x => ∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y)).card ≤ n →
          2 * n < ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card + 2) →
          Nonempty (G.lineGraph.Coloring (Fin (n - 1)))

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Even n → 4 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree (n - 1) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        n < 2 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        n - 2 < 2 * ((A ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        2 * max (A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card
            (Aᶜ.filter (fun x => ∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y)).card ≤ n →
          2 * n < ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card + 2) →
          Nonempty (G.lineGraph.Coloring (Fin (n - 1)))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_wp_1_factorization_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1
