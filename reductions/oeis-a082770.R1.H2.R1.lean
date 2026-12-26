import OMAReductions.R_oeis_a082770_R1

namespace OMA.R_oeis_a082770_R1_H2_R1

open OMA.S_oeis_a082770

/-- Power-of-10 magnitude bridge eliminating `digitCount`: `10 ^ (2 * k + 2) ≤ p` implies `2 * digitCount (d * 10 ^ k + r) < digitCount p`. -/
def H1 : Prop :=
  ∀ d ∈ ({1, 3, 7, 9} : Finset ℕ), ∀ k r p : ℕ, r < 10 ^ k →
    10 ^ (2 * k + 2) ≤ p → 2 * digitCount (d * 10 ^ k + r) < digitCount p

/-- `digitCount`-free palindromic prime existence for prefixes `d * 10 ^ k + r` with `2 < k`. -/
def H2 : Prop :=
  ∀ d ∈ ({1, 3, 7, 9} : Finset ℕ), ∀ k : ℕ, 2 < k → ∀ r : ℕ, r < 10 ^ k →
    ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p (d * 10 ^ k + r) ∧
      10 ^ (2 * k + 2) ≤ p

theorem main : H1 → H2 → OMA.R_oeis_a082770_R1.H2 := by
  intro h1 h2 d hd k hk r hr
  obtain ⟨p, hp, hpal, hbeg, hpow⟩ := h2 d hd k hk r hr
  exact ⟨p, hp, hpal, hbeg, h1 d hd k r p hr hpow⟩

end OMA.R_oeis_a082770_R1_H2_R1
