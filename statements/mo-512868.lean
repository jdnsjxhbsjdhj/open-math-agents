import Mathlib

/-!
# Intersection cohomology of the smallest singular Grassmannian Schubert variety

Source: https://mathoverflow.net/questions/512868
Credit: @Kay0k1

The post asks how explicitly one can compute the dimensions of the intersection cohomology of the
closure of a Schubert cell of a Grassmannian indexed by a Young diagram. The closure is a union of
the cells of the subdiagrams, so its ordinary Betti numbers count subdiagrams by size, and the
intersection cohomology adds, for each subdiagram, the coefficients of a Kazhdan-Lusztig polynomial
of degree at most half of the codimension minus one. Main works out the first singular case, the
diagram (2,1) in Gr(2,4): the subdiagram counts are 1, 1, 2, 1 in degrees 0..3 (and 0 above), they
fail Poincare duality, and a correction c q at the point cell (the only cell where the degree
bound allows a nonconstant polynomial) restores duality exactly when c = 1, giving intersection
Betti numbers 1, 2, 2, 1.
Scope: one worked example by finite enumeration. The cell decomposition, the degree bound and the
duality of intersection cohomology are used as the modelling input, and the general
Lascoux-Schutzenberger rule for all diagrams is not formalized. Weak partial fit, flagged.
-/

namespace OMA.S_mo_512868

/-- Young diagrams contained in (2,1): rows (a,b) with b ≤ a ≤ 2 and b ≤ 1. -/
def sub : Finset (ℕ × ℕ) :=
  ((Finset.range 3) ×ˢ (Finset.range 2)).filter (fun p => p.2 ≤ p.1)

/-- Number of Schubert cells of complex dimension d in the closure. -/
def h (d : ℕ) : ℕ := (sub.filter (fun p => p.1 + p.2 = d)).card

/-- Candidate intersection Betti numbers: correction c q at the point cell. -/
def ih (c : ℤ) (d : ℕ) : ℤ := (h d : ℤ) + if d = 1 then c else 0

theorem main :
    ∀ c : ℤ,
      (h 0 = 1 ∧ h 1 = 1 ∧ h 2 = 2 ∧ h 3 = 1 ∧ ∀ d, 4 ≤ d → h d = 0) ∧
      h 1 ≠ h 2 ∧
      ((∀ d, d ≤ 3 → ih c d = ih c (3 - d)) ↔ c = 1) ∧
      (ih 1 0 = 1 ∧ ih 1 1 = 2 ∧ ih 1 2 = 2 ∧ ih 1 3 = 1) := by
  sorry

end OMA.S_mo_512868
