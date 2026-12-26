import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1

open SimpleGraph ReconstructionConjecture

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 4 ≤ n → ∀ (G H : SimpleGraph (Fin n)),
    (∃ left right : Fin n → ℝ, (∀ v, left v ≤ right v) ∧
      ∀ x y, G.Adj x y ↔ x ≠ y ∧ left x ≤ right y ∧ left y ≤ right x) →
    G.Connected →
    (∀ v : Fin n, (∃ u, G.Adj v u) ∧ (∃ u, u ≠ v ∧ ¬ G.Adj v u)) →
    Hypomorphic G H → Nonempty (G ≃g H)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 4 ≤ n → ∀ (G H : SimpleGraph (Fin n)),
    (∃ left right : Fin n → ℝ, (∀ v, left v ≤ right v) ∧
      ∀ x y, G.Adj x y ↔ x ≠ y ∧ left x ≤ right y ∧ left y ≤ right x) →
    G.Connected →
    (∀ v : Fin n, (∃ u, G.Adj v u) ∧ (∃ u, u ≠ v ∧ ¬ G.Adj v u)) →
    Hypomorphic G H → Nonempty (G ≃g H)

theorem main : H1 → H2 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1
