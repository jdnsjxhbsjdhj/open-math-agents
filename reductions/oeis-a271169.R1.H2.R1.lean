import OMAReductions.R_oeis_a271169_R1

-- Reduction oeis-a271169.R1.H2.R1 of step oeis-a271169.R1.H2
-- Credit: @jeremymccartycollective-ai

/-!
Split H2 of oeis-a271169.R1 at the largest claimed unique-representation value `2602`:

* `H1`: finite verification for `n ≤ 2602`, showing `a(n) = 1` implies `n ∈ {0, 1, 2602}`
  (since `5^5 = 3125 > 2602`, every variable is at most `4` and `H1` is a finite check).
* `H2`: exception-free tail for `2602 < n`, showing `a(n) ≠ 1`.

Combining the two halves at `n ≤ 2602` vs `2602 < n` recovers `OMA.R_oeis_a271169_R1.H2`.
-/

namespace OMA.R_oeis_a271169_R1_H2_R1

open OMA.S_oeis_a271169

/-- Finite range: up to `2602`, the only values with `a n = 1` are `0`, `1`, and `2602`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 2602 → a n = 1 → n ∈ ({0, 1, 2602} : Finset ℕ)

/-- Exception-free tail: no integer strictly above `2602` has `a n = 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2602 < n → a n ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a271169_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 2602
  · exact h1 n hle hn
  · exact False.elim (h2 n (Nat.lt_of_not_ge hle) hn)

end OMA.R_oeis_a271169_R1_H2_R1
