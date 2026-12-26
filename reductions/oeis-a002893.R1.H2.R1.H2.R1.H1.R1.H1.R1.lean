import OMAReductions.R_oeis_a002893_R1_H2_R1_H2_R1_H1_R1

/-!
Split H1 interval 100 < n at n = 125.
-/

namespace OMA.R_oeis_a002893_R1_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a002893

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 125 → n ≤ 150 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) → ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
      n ≠ 2 * p ^ (r + 1)) →
    n ∉ [111, 123, 201, 213, 219, 237] →
    Irreducible (g n)

def H2 : Prop :=
  ∀ n : ℕ, 125 < n → n ≤ 150 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) → ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
      n ≠ 2 * p ^ (r + 1)) →
    n ∉ [111, 123, 201, 213, 219, 237] →
    Irreducible (g n)

theorem main : H1 → H2 → OMA.R_oeis_a002893_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 125
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a002893_R1_H2_R1_H2_R1_H1_R1_H1_R1
