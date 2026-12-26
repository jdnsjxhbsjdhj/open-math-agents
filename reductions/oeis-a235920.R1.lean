import OMAStatements.S_oeis_a235920

/-!
# Even-Prime Exclusion (`Odd p ∧ 3 ≤ p`) and Unboundedness Reduction for oeis-a235920

At `p = 2`, `(2^2 - 1) / 4 = 0`, so `((2^2 - 1) / 4 - Nat.nth Nat.Prime 1)` is `0` and not prime;
thus every member of `oeis-a235920` satisfies `Odd p ∧ 3 ≤ p`, and `.Infinite` reduces to unboundedness.
-/

namespace OMA.R_oeis_a235920_R1

/-- Every prime in `oeis-a235920` is odd (`3 ≤ p`), and unboundedness implies `.Infinite`. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → ((p ^ 2 - 1) / 4 - Nat.nth Nat.Prime (p - 1)).Prime → Odd p ∧ 3 ≤ p) ∧
  ((∀ M : ℕ, 3 ≤ M → ∃ p : ℕ, M < p ∧ Odd p ∧ p.Prime ∧
      (Nat.nth Nat.Prime (p - 1) - p + 1).Prime ∧
      ((p ^ 2 - 1) / 4 - Nat.nth Nat.Prime (p - 1)).Prime) →
    {p : ℕ | p.Prime ∧ (Nat.nth Nat.Prime (p - 1) - p + 1).Prime ∧
      ((p ^ 2 - 1) / 4 - Nat.nth Nat.Prime (p - 1)).Prime}.Infinite)

/-- Unboundedness of odd primes `p` meeting both primality conditions of `oeis-a235920`. -/
def H2 : Prop :=
  ∀ M : ℕ, 3 ≤ M → ∃ p : ℕ, M < p ∧ Odd p ∧ p.Prime ∧
    (Nat.nth Nat.Prime (p - 1) - p + 1).Prime ∧
    ((p ^ 2 - 1) / 4 - Nat.nth Nat.Prime (p - 1)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235920.main := by
  rintro ⟨_, hinf⟩ h2
  exact hinf h2

end OMA.R_oeis_a235920_R1
