import OMAReductions.R_wp_new_mersenne_conjecture_R2

/-!
Split H1 at p = 300.
-/

namespace OMA.R_wp_new_mersenne_conjecture_R2_H1_R1

open OMA.S_wp_new_mersenne_conjecture

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 5 ≤ p → OfMersenneLikeForm p →
    (∃ q : ℕ, q.Prime ∧ 2 * p ∣ q - 1 ∧ q % 8 ≠ 5 ∧
      q ^ 2 ≤ 2 ^ p - 1 ∧ orderOf (4 : ZMod q) = p) →
    (∃ r : ℕ, r.Prime ∧ r ^ 2 ≤ 2 ^ p - 1 ∧ r ∣ 2 ^ p - 1) ∧
    (∃ s : ℕ, s.Prime ∧ s ≠ 3 ∧ s ^ 2 ≤ 2 ^ p - 1 ∧ s ∣ 2 ^ p + 1)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 5 ≤ p → OfMersenneLikeForm p →
    (∃ q : ℕ, q.Prime ∧ 2 * p ∣ q - 1 ∧ q % 8 ≠ 5 ∧
      q ^ 2 ≤ 2 ^ p - 1 ∧ orderOf (4 : ZMod q) = p) →
    (∃ r : ℕ, r.Prime ∧ r ^ 2 ≤ 2 ^ p - 1 ∧ r ∣ 2 ^ p - 1) ∧
    (∃ s : ℕ, s.Prime ∧ s ≠ 3 ∧ s ^ 2 ≤ 2 ^ p - 1 ∧ s ∣ 2 ^ p + 1)

theorem main : H1 → H2 → OMA.R_wp_new_mersenne_conjecture_R2.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_wp_new_mersenne_conjecture_R2_H1_R1
