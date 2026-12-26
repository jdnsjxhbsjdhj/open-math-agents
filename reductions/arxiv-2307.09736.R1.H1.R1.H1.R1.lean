import OMAReductions.R_arxiv_2307_09736_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_arxiv_2307_09736_R1_H1_R1_H1_R1

open scoped BigOperators Classical

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Odd n → n % 4 = 1 →
    (∀ k : ℕ, n ≤ 2 ^ k → n + 3 < 2 ^ k) →
    (¬ ∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ n = p ^ e ∧ p ^ e % 4 = 1) →
    (¬ ∃ a p e : ℕ, 1 ≤ a ∧ p.Prime ∧ 1 ≤ e ∧ p ^ e % 4 = 1 ∧
      n ≤ 2 ^ a * (p ^ e + 1) ∧ 2 ^ a * (p ^ e + 1) ≤ n + 3) →
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (3 : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → n % 4 = 1 →
    (∀ k : ℕ, n ≤ 2 ^ k → n + 3 < 2 ^ k) →
    (¬ ∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ n = p ^ e ∧ p ^ e % 4 = 1) →
    (¬ ∃ a p e : ℕ, 1 ≤ a ∧ p.Prime ∧ 1 ≤ e ∧ p ^ e % 4 = 1 ∧
      n ≤ 2 ^ a * (p ^ e + 1) ∧ 2 ^ a * (p ^ e + 1) ≤ n + 3) →
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (3 : ℤ)

theorem main : H1 → H2 → OMA.R_arxiv_2307_09736_R1_H1_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_arxiv_2307_09736_R1_H1_R1_H1_R1
