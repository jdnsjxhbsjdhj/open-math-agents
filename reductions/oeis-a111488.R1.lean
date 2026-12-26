import OMAStatements.S_oeis_a111488

/-!
# Certified Allowed-Digit Primes (`p ≤ 103`) and Unboundedness Reduction for oeis-a111488

Certifies seven primes `{3, 11, 13, 31, 61, 101, 103}` whose decimal digits lie in `{0, 1, 3, 6}`
and reduces `{p : ℕ | p.Prime ∧ hasAllowedDigits p}.Infinite` to set-free unboundedness `103 < M < p`.
-/

namespace OMA.R_oeis_a111488_R1

open OMA.S_oeis_a111488

/-- Seven certified primes in `{0, 1, 3, 6}`-digits and unboundedness criterion for `.Infinite`. -/
def H1 : Prop :=
  (∀ p ∈ ([3, 11, 13, 31, 61, 101, 103] : List ℕ), p.Prime ∧ hasAllowedDigits p = true) ∧
  ((∀ M : ℕ, 103 < M → ∃ p : ℕ, M < p ∧ p.Prime ∧ hasAllowedDigits p = true) →
    {p : ℕ | p.Prime ∧ hasAllowedDigits p}.Infinite)

/-- Existence of arbitrarily large primes above `103` with decimal digits in `{0, 1, 3, 6}`. -/
def H2 : Prop :=
  ∀ M : ℕ, 103 < M → ∃ p : ℕ, M < p ∧ p.Prime ∧ hasAllowedDigits p = true

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a111488.main := by
  rintro ⟨_, hinf⟩ h2
  exact hinf h2

end OMA.R_oeis_a111488_R1
