import OMAReductions.R_oeis_a007917_R2

/-!
Split H1 interval 2 ≤ n at n = 302.
-/

namespace OMA.R_oeis_a007917_R2_H1_R1

open Finset
open OMA.S_oeis_a007917

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → ¬ ((2 * (n - a n) + 1) ^ 2 ≤ a n) →
    (∃ q : ℕ, q.Prime ∧ a n < q ^ 2 ∧ q ^ 2 ≤ n) →
    (a n : ℤ) = ⌊Real.log (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1))⌋

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → ¬ ((2 * (n - a n) + 1) ^ 2 ≤ a n) →
    (∃ q : ℕ, q.Prime ∧ a n < q ^ 2 ∧ q ^ 2 ≤ n) →
    (a n : ℤ) = ⌊Real.log (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1))⌋

theorem main : H1 → H2 → OMA.R_oeis_a007917_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a007917_R2_H1_R1
