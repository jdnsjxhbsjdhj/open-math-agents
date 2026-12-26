import OMAReductions.R_wp_1_factorization_conjecture_R2_H2_R2

/-!
Split H4 at n = 300.
-/

namespace OMA.R_wp_1_factorization_conjecture_R2_H2_R2_H4_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Even n → 4 ≤ n → 2 * n < 2 ^ 94 →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree (n - 1) → Nonempty (G.lineGraph.Coloring (Fin (n - 1)))

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Even n → 4 ≤ n → 2 * n < 2 ^ 94 →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree (n - 1) → Nonempty (G.lineGraph.Coloring (Fin (n - 1)))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R2_H2_R2.H4 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_wp_1_factorization_conjecture_R2_H2_R2_H4_R1
