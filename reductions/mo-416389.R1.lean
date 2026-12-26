import OMAStatements.S_mo_416389

/-!
# Even-Prime Exclusion (`p ≠ 2`) and Unboundedness Reduction for Polignac's Conjecture (mo-416389)

For every positive even `k`, `2 + k ≥ 4` is even and therefore not prime, excluding `p = 2` from
Polignac's gap-`k` prime set and reducing `Set.Infinite` to set-free odd-prime unboundedness `3 ≤ M ≤ p`.
-/

namespace OMA.R_mo_416389_R1

/-- Non-primality of `2 + k` for positive even `k` and unboundedness criterion for `Set.Infinite`. -/
def H1 : Prop :=
  (∀ k : ℕ, 0 < k → Even k → ¬ (2 + k).Prime) ∧
  ∀ k : ℕ, ((∀ M : ℕ, 3 ≤ M → ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ (p + k).Prime ∧
      ∀ m : ℕ, p < m → m < p + k → ¬ m.Prime) →
    Set.Infinite {p : ℕ | p.Prime ∧ (p + k).Prime ∧
      ∀ m : ℕ, p < m → m < p + k → ¬ m.Prime})

/-- Existence of arbitrarily large consecutive-prime pairs `(p, p + k)` (`3 ≤ p`) for every even `k > 0`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → Even k → ∀ M : ℕ, 3 ≤ M →
    ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ (p + k).Prime ∧
      ∀ m : ℕ, p < m → m < p + k → ¬ m.Prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_416389.main := by
  rintro ⟨_, hinf⟩ h2 k hk0 hev
  exact hinf k (h2 k hk0 hev)

end OMA.R_mo_416389_R1
