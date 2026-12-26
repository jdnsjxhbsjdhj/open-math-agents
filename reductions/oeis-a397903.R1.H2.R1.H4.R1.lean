import OMAReductions.R_oeis_a397903_R1_H2_R1

/-!
Split H4 at n = 300.
-/

namespace OMA.R_oeis_a397903_R1_H2_R1_H4_R1

open OMA.S_oeis_a397903 ParallelA397903 Finset

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Odd n → 10 ^ 27 < n →
    12 * n < ((Finset.range n ×ˢ Finset.range n).filter
      (fun p : ℕ × ℕ => p.1 + p.2 ≤ n ∧
        p.1.Prime ∧ 2 < p.1 ∧ p.2.Prime ∧ 2 < p.2 ∧
        (n - p.1 - p.2).Prime ∧ 2 < n - p.1 - p.2)).card

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → 10 ^ 27 < n →
    12 * n < ((Finset.range n ×ˢ Finset.range n).filter
      (fun p : ℕ × ℕ => p.1 + p.2 ≤ n ∧
        p.1.Prime ∧ 2 < p.1 ∧ p.2.Prime ∧ 2 < p.2 ∧
        (n - p.1 - p.2).Prime ∧ 2 < n - p.1 - p.2)).card

theorem main : H1 → H2 → OMA.R_oeis_a397903_R1_H2_R1.H4 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a397903_R1_H2_R1_H4_R1
