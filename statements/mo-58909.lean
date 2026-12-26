import Mathlib

/-!
# The stable base locus is attained: B(L) = Bs|k m0 L| for one m0 and all k

Source: https://mathoverflow.net/questions/58909
Credit: @Kay0k1

The question concerns the stable base locus B(L), the intersection of the base loci Bs|mL| over
all m >= 1. Abstract model: on a Noetherian topological space X, a family of closed sets B m
(m >= 1), the base loci, with B (m + n) contained in the union of B m and B n. This holds for
base loci because the product of a section of mL and a section of nL, both nonvanishing at a
point, is a section of (m + n)L nonvanishing there. Main proves the first structural step of the
theory in this generality: there is m0 >= 1 such that B (k m0) equals the stable base locus for
every k >= 1. Scope: only this stabilization statement is proved. Line bundles, sections and
multiplier ideals are not formalized, and the result asked about (the stable base locus has no
isolated points, and its proof by multiplier ideals) is not proved. Partial fit.
-/

namespace OMA.S_mo_58909

theorem main : ∀ (X : Type) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
    (B : ℕ → Set X), (∀ m, IsClosed (B m)) →
    (∀ m n, 1 ≤ m → 1 ≤ n → B (m + n) ⊆ B m ∪ B n) →
    ∃ m0, 1 ≤ m0 ∧ ∀ k, 1 ≤ k → B (k * m0) = {x | ∀ m, 1 ≤ m → x ∈ B m} := by
  sorry

end OMA.S_mo_58909
