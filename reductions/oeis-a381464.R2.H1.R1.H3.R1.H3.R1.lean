import OMAReductions.R_oeis_a381464_R2_H1_R1_H3_R1

/-!
Split H3 at m = 300.
-/

namespace OMA.R_oeis_a381464_R2_H1_R1_H3_R1_H3_R1

open OMA.S_oeis_a381464

def H1 : Prop :=
  ∀ m q t : ℕ, m ≤ 300 → 2 ≤ q → 2 ≤ m → a m = q → (¬ ∃ k : ℕ, q = k ^ 2) →
    (t + 1) ^ 2 ≠ q * (m * q) ^ 2 + 1

def H2 : Prop :=
  ∀ m q t : ℕ, 300 < m → 2 ≤ q → 2 ≤ m → a m = q → (¬ ∃ k : ℕ, q = k ^ 2) →
    (t + 1) ^ 2 ≠ q * (m * q) ^ 2 + 1

theorem main : H1 → H2 → OMA.R_oeis_a381464_R2_H1_R1_H3_R1.H3 := by
  intro h1 h2 m q t
  by_cases h : m ≤ 300
  · exact h1 m q t h
  · exact h2 m q t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a381464_R2_H1_R1_H3_R1_H3_R1
