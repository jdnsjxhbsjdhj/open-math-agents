import OMAStatements.S_erdos_634

/-!
# Residue-Mod-12 Split (`p ≡ 7` vs. `p ≡ 11 (mod 12)`) for Erdős Problem 634 (`R2`)

Unconditionally proves that every prime `p > 3` with `p % 4 = 3` satisfies `p % 12 = 7` or
`p % 12 = 11` (since `3 ∤ p` implies `p % 3 ∈ {1, 2}`), splitting `erdos-634` into:
- `H1`: primes `p ≡ 7 (mod 12)`,
- `H2`: primes `p ≡ 11 (mod 12)`.
-/

namespace OMA.R_erdos_634_R2

open OMA.S_erdos_634

/-- Erdős Problem 634 for primes `p ≡ 7 (mod 12)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 12 = 7 → ¬ HasCongruentTriangleCut p

/-- Erdős Problem 634 for primes `p ≡ 11 (mod 12)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 12 = 11 → ¬ HasCongruentTriangleCut p

theorem main : H1 → H2 → type_of% @OMA.S_erdos_634.main := by
  intro h1 h2 p hp h4 h3
  have hnot3 : p % 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have heq : 3 = p := (hp.eq_one_or_self_of_dvd 3 hdvd).resolve_left (by decide)
    omega
  have h12 : p % 12 = 7 ∨ p % 12 = 11 := by omega
  rcases h12 with h7 | h11
  · exact h1 p hp h7
  · exact h2 p hp h11

end OMA.R_erdos_634_R2
