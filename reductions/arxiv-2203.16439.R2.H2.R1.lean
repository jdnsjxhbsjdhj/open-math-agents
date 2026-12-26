import OMAReductions.R_arxiv_2203_16439_R2

/-!
Split tail 0 < m at m = 300.
-/

namespace OMA.R_arxiv_2203_16439_R2_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → (¬ ∃ k : ℕ, m = 2 ^ k) →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ,
      ((∀ i j, H i j = 1 ∨ H i j = -1) ∧
        H * H.transpose = (((2 * m) ^ 2 : ℕ) : ℤ) • (1 : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ)) ∧
      ∃ X : Fin ((2 * m) ^ 2) → ℤ, (∀ i, X i = 1 ∨ X i = -1) ∧
        H.mulVec X = (2 * (m : ℤ)) • X

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → (¬ ∃ k : ℕ, m = 2 ^ k) →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ,
      ((∀ i j, H i j = 1 ∨ H i j = -1) ∧
        H * H.transpose = (((2 * m) ^ 2 : ℕ) : ℤ) • (1 : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ)) ∧
      ∃ X : Fin ((2 * m) ^ 2) → ℤ, (∀ i, X i = 1 ∨ X i = -1) ∧
        H.mulVec X = (2 * (m : ℤ)) • X

theorem main : H1 → H2 → OMA.R_arxiv_2203_16439_R2.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 300
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_arxiv_2203_16439_R2_H2_R1
