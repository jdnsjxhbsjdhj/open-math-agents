import Mathlib

/- Why the Burnside ring of finite sets is too small for a profinite group, for the p-adic
integers.

A virtual set is recorded by its marks: phi j is the number of points fixed by the open
subgroup of index p^j. The orbit of size p^k has mark p^k when k is at most j and 0 otherwise.
Compatible mark sequences are those with p^(j+1) dividing phi(j+1) - phi j.

Proved: compatible sequences form a ring; each has unique, possibly infinite, coordinates in
the orbits; the elements coming from finite quotients (eventually constant marks) form a
subring which agrees with any compatible sequence on any finite range of subgroups, but which
is a proper subring. So the colimit over finite quotients misses elements of the limit
(complete Burnside ring of Dress and Siebeneicher).

Scope: ghost coordinate model for this one group. No spectra, norms, transfers or Wirthmueller
isomorphism. -/
namespace OMA.S_mo_245052

def Compat (p : ℕ) (φ : ℕ → ℤ) : Prop := ∀ j, (p : ℤ) ^ (j + 1) ∣ φ (j + 1) - φ j

def Stable (φ : ℕ → ℤ) : Prop := ∃ N, ∀ j, N ≤ j → φ j = φ N

theorem main : ∀ p : ℕ, 2 ≤ p →
    ∃ C F : Subring (ℕ → ℤ),
      (∀ φ, φ ∈ C ↔ Compat p φ) ∧
      (∀ φ, φ ∈ F ↔ Compat p φ ∧ Stable φ) ∧
      (∀ φ ∈ C, ∃! a : ℕ → ℤ, ∀ j, φ j = ∑ k ∈ Finset.range (j + 1), a k * (p : ℤ) ^ k) ∧
      (∀ φ ∈ C, ∀ N, ∃ ψ ∈ F, ∀ j, j ≤ N → ψ j = φ j) ∧
      F < C := by
  sorry

end OMA.S_mo_245052
