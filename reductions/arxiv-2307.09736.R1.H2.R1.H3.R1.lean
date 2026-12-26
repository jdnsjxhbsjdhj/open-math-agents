import OMAReductions.R_arxiv_2307_09736_R1_H2_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_arxiv_2307_09736_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Even n → (∀ k : ℕ, n ≤ 2 ^ k → n + 3 < 2 ^ k) →
    (∀ a p : ℕ, p.Prime → p % 4 = 3 → n ≠ 2 ^ a * (p + 1) ∧ n + 2 ≠ 2 ^ a * (p + 1)) →
    (∀ p : ℕ, p.Prime → p % 4 = 1 → n ≠ p + 1) →
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (3 : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Even n → (∀ k : ℕ, n ≤ 2 ^ k → n + 3 < 2 ^ k) →
    (∀ a p : ℕ, p.Prime → p % 4 = 3 → n ≠ 2 ^ a * (p + 1) ∧ n + 2 ≠ 2 ^ a * (p + 1)) →
    (∀ p : ℕ, p.Prime → p % 4 = 1 → n ≠ p + 1) →
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (3 : ℤ)

theorem main : H1 → H2 → OMA.R_arxiv_2307_09736_R1_H2_R1.H3 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_arxiv_2307_09736_R1_H2_R1_H3_R1
