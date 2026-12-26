import OMAReductions.R_oeis_a195465_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a195465_R1_H1_R1

open OMA.S_oeis_a195465

def H1 : Prop :=
  ∀ n B : ℕ, n ≤ 300 → 2 ≤ n →
    ∃ x y a b : ℕ, B ≤ x ∧ x ≤ a ∧ a < b ∧ b ≤ y ∧ a.Prime ∧ b.Prime ∧
      ∀ r : ℕ, n * x < r → r < n * y → ¬r.Prime

def H2 : Prop :=
  ∀ n B : ℕ, 300 < n → 2 ≤ n →
    ∃ x y a b : ℕ, B ≤ x ∧ x ≤ a ∧ a < b ∧ b ≤ y ∧ a.Prime ∧ b.Prime ∧
      ∀ r : ℕ, n * x < r → r < n * y → ¬r.Prime

theorem main : H1 → H2 → OMA.R_oeis_a195465_R1.H1 := by
  intro h1 h2 n B
  by_cases hle : n ≤ 300
  · exact h1 n B hle
  · exact h2 n B (by omega)

end OMA.R_oeis_a195465_R1_H1_R1
