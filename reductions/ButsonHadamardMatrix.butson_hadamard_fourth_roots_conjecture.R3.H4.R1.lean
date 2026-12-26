import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3

/-!
Split H4 interval 165 < m at m = 465.
-/

namespace OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3_H4_R1

open ButsonHadamardMatrix
open scoped Kronecker
open ButsonHadamardMatrix

def H1 : Prop :=
  ∀ m : ℕ, 165 < m → m ≤ 465 → Odd m →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p ^ k + 1 = 2 * m) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p ^ k + 1 = 4 * m) →
    (∃ W : Fin 4 → Matrix (Fin m) (Fin m) ℤ,
      (∀ a i j, W a i j = 1 ∨ W a i j = -1) ∧
      (∀ a b i k, (∑ j, W a i j * W b k j) = ∑ j, W b i j * W a k j) ∧
      ∀ i k, (∑ j : Fin m, ((W 0 i j * W 0 k j + W 1 i j * W 1 k j) +
        (W 2 i j * W 2 k j + W 3 i j * W 3 k j))) =
          if i = k then 4 * (m : ℤ) else 0) ∨
    (∃ a b : Fin (m - 1) → ℂ,
      (∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1) ∧
      (∑ j, a j) = 0 ∧ (∑ j, b j) = 1 + Complex.I ∧
      ∀ i k : Fin (m - 1), i ≠ k →
        (∑ j : Fin (m - 1), (a (j+i) * star (a (j+k)) +
         b (j+i) * star (b (j+k)))) = -2)

def H2 : Prop :=
  ∀ m : ℕ, 465 < m → Odd m →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p ^ k + 1 = 2 * m) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p ^ k + 1 = 4 * m) →
    (∃ W : Fin 4 → Matrix (Fin m) (Fin m) ℤ,
      (∀ a i j, W a i j = 1 ∨ W a i j = -1) ∧
      (∀ a b i k, (∑ j, W a i j * W b k j) = ∑ j, W b i j * W a k j) ∧
      ∀ i k, (∑ j : Fin m, ((W 0 i j * W 0 k j + W 1 i j * W 1 k j) +
        (W 2 i j * W 2 k j + W 3 i j * W 3 k j))) =
          if i = k then 4 * (m : ℤ) else 0) ∨
    (∃ a b : Fin (m - 1) → ℂ,
      (∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1) ∧
      (∑ j, a j) = 0 ∧ (∑ j, b j) = 1 + Complex.I ∧
      ∀ i k : Fin (m - 1), i ≠ k →
        (∑ j : Fin (m - 1), (a (j+i) * star (a (j+k)) +
         b (j+i) * star (b (j+k)))) = -2)

theorem main : H1 → H2 → OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3.H4 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 465
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3_H4_R1
