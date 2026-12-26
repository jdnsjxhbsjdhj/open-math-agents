import OMAReductions.R_oeis_a335250_R1

namespace OMA.R_oeis_a335250_R1_H2_R1

open OMA.S_oeis_a335250

/-- Because `2m` is never an odd prime, ordered odd-prime Goldbach representations of `4m`
    have cardinality `2 * G(4m)`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ((Finset.range (4 * m + 1)).filter
      (fun p => p.Prime ∧ p ≠ 2 ∧ (4 * m - p).Prime ∧ 4 * m - p ≠ 2)).card =
    2 * G (4 * m)

/-- For every `n > 11749`, the ordered odd-prime Goldbach count of `4n` differs from `4 * G(2n)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 11749 < n →
    ((Finset.range (4 * n + 1)).filter
      (fun p => p.Prime ∧ p ≠ 2 ∧ (4 * n - p).Prime ∧ 4 * n - p ≠ 2)).card ≠
    4 * G (2 * n)

theorem main : H1 → H2 → OMA.R_oeis_a335250_R1.H2 := by
  intro h1 h2 n hn
  rcases hn with ⟨hn1, heq⟩
  by_contra hgt
  have hlt : 11749 < n := Nat.lt_of_not_le hgt
  have hcard := h1 n hn1
  have h4 : 2 * G (4 * n) = 4 * G (2 * n) := by omega
  exact h2 n hlt (hcard.trans h4)

end OMA.R_oeis_a335250_R1_H2_R1
