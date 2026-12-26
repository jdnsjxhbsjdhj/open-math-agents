import Mathlib

namespace OMA.S_mo_401743

/-- Monomial basis of the mod p homology of the integers: a polynomial monomial in the
generators xi and a set of exterior generators tau, both indexed from zero. -/
abbrev Mon : Type := (ℕ →₀ ℕ) × Finset ℕ

/-- Topological degree: xi i has degree 2 p^(i+1) - 2 and tau i has degree 2 p^(i+1) - 1. -/
def deg (p : ℕ) (b : Mon) : ℕ :=
  (b.1.sum fun i e => e * (2 * p ^ (i + 1) - 2)) + ∑ i ∈ b.2, (2 * p ^ (i + 1) - 1)

variable (k : Type) [CommRing k]

/-- The Bockstein on a basis monomial: the odd derivation sending tau i to xi i. -/
noncomputable def bockMon (b : Mon) : Mon →₀ k :=
  ∑ i ∈ b.2, Finsupp.single (b.1 + Finsupp.single i 1, b.2.erase i)
    ((-1) ^ (b.2.filter (· < i)).card)

noncomputable def bock : (Mon →₀ k) →ₗ[k] (Mon →₀ k) := Finsupp.linearCombination k (bockMon k)

/-- Homogeneous part of degree n. -/
noncomputable def part (p n : ℕ) : Submodule k (Mon →₀ k) :=
  Finsupp.supported k k {b | deg p b = n}

/-- Rank of the boundaries in degree n. -/
noncomputable def rk (p n : ℕ) : ℕ := Module.finrank k ((part k p (n + 1)).map (bock k))

theorem main :
    ∀ p : ℕ, 2 ≤ p →
      (∀ (k : Type) [CommRing k],
        (∀ x, bock k (bock k x) = 0) ∧
        (∀ n, ∀ x ∈ part k p (n + 1), bock k x ∈ part k p n) ∧
        (∀ n, 1 ≤ n → ∀ x ∈ part k p n, bock k x = 0 → ∃ y ∈ part k p (n + 1), bock k y = x) ∧
        (∀ x ∈ part k p 1, x = 0)) ∧
      (∀ (F : Type) [Field F],
        rk F p 0 = 0 ∧
        (∀ n, Module.finrank F (part F p n) = Nat.card {b : Mon // deg p b = n}) ∧
        (∀ n, rk F p (n + 1) + rk F p n = Nat.card {b : Mon // deg p b = n + 1})) := by
  sorry

end OMA.S_mo_401743
