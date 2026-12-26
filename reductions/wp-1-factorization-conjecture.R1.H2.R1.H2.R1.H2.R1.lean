import OMAReductions.R_wp_1_factorization_conjecture_R1_H2_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_wp_1_factorization_conjecture_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 4 ≤ n → ((Odd n ∧ n ≤ k) ∨ (Even n ∧ n - 1 ≤ k)) →
    7 * k < 12 * n → 2 ≤ k → k + 3 ≤ 2 * n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree k → G.Connected → ¬ G.Colorable 2 →
      ¬ (∃ A : Finset (Fin (2 * n)), ∃ σ : Equiv.Perm (Fin (2 * n)),
          (∀ x, σ (σ x) = x) ∧ (∀ x, x ∈ A ↔ σ x ∉ A) ∧
          (∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) ∧
          (∀ x, G.Adj x (σ x)) ∧ (∀ x ∈ A, ∀ y ∉ A, G.Adj x y → y = σ x)) →
      ¬ (∃ (A : Type) (_ : AddCommGroup A) (e : Fin (2 * n) ≃ A),
          ∀ (a : A) (x y : Fin (2 * n)),
            G.Adj (e.symm (e x + a)) (e.symm (e y + a)) ↔ G.Adj x y) →
      Nonempty (G.lineGraph.Coloring (Fin k))

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 4 ≤ n → ((Odd n ∧ n ≤ k) ∨ (Even n ∧ n - 1 ≤ k)) →
    7 * k < 12 * n → 2 ≤ k → k + 3 ≤ 2 * n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree k → G.Connected → ¬ G.Colorable 2 →
      ¬ (∃ A : Finset (Fin (2 * n)), ∃ σ : Equiv.Perm (Fin (2 * n)),
          (∀ x, σ (σ x) = x) ∧ (∀ x, x ∈ A ↔ σ x ∉ A) ∧
          (∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) ∧
          (∀ x, G.Adj x (σ x)) ∧ (∀ x ∈ A, ∀ y ∉ A, G.Adj x y → y = σ x)) →
      ¬ (∃ (A : Type) (_ : AddCommGroup A) (e : Fin (2 * n) ≃ A),
          ∀ (a : A) (x y : Fin (2 * n)),
            G.Adj (e.symm (e x + a)) (e.symm (e y + a)) ↔ G.Adj x y) →
      Nonempty (G.lineGraph.Coloring (Fin k))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_wp_1_factorization_conjecture_R1_H2_R1_H2_R1_H2_R1
