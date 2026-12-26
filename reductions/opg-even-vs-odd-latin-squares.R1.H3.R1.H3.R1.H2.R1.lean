import OMAReductions.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H3_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → 66 ≤ m + 1 → Even (m + 1) →
    (¬ ∃ r p : ℕ, 1 ≤ r ∧ p.Prime ∧ Odd p ∧ m + 1 = 2 ^ r * p) →
    ¬ IsPrimePow m → ¬ IsPrimePow (m + 2) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ q ∧ p ∣ m ∧ q ∣ m) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ q ∧ p ∣ (m + 2) ∧ q ∣ (m + 2)) →
    ∑ A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤˣ,
      (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (A i j : ℤ)) *
        (Matrix.det (fun i j => (A i j : ℤ))) ^ (m + 1) ≠ 0

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → 66 ≤ m + 1 → Even (m + 1) →
    (¬ ∃ r p : ℕ, 1 ≤ r ∧ p.Prime ∧ Odd p ∧ m + 1 = 2 ^ r * p) →
    ¬ IsPrimePow m → ¬ IsPrimePow (m + 2) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ q ∧ p ∣ m ∧ q ∣ m) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ q ∧ p ∣ (m + 2) ∧ q ∣ (m + 2)) →
    ∑ A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤˣ,
      (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (A i j : ℤ)) *
        (Matrix.det (fun i j => (A i j : ℤ))) ^ (m + 1) ≠ 0

theorem main : H1 → H2 → OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H3_R1_H2_R1
