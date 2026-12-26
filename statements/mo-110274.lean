import Mathlib

/-!
# Bousfield complement is an order-reversing involution turning joins into meets

Source: https://mathoverflow.net/questions/110274
Credit: @Kay0k1

The question concerns the Bousfield complement aX of a spectrum X. Abstract model: the Bousfield
lattice is a complete lattice L (join = wedge) with a commutative smash product m that distributes
over arbitrary joins, and whose order is detected by acyclics: x <= y as soon as every z killed by
y is killed by x. The complement is bcomp m x = the join of all y with m x y = bottom, which is the
largest class of X-acyclics, as guessed in the question. Main proves in this generality that
m x (a x) = bottom, that a (a x) = x, and that a turns arbitrary joins into meets and arbitrary
meets into joins. Scope: only these formal lattice properties of the complement are proved, for
every lattice satisfying the three stated hypotheses. No explicit model or homotopy computation of
aK(n), aBP or aT(n) is formalized, and spectra themselves are not formalized. Partial fit.
-/

namespace OMA.S_mo_110274

/-- The Bousfield complement: the join of all classes killed by x. -/
def bcomp {L : Type} [CompleteLattice L] (m : L → L → L) (x : L) : L :=
  sSup {y | m x y = ⊥}

theorem main : ∀ (L : Type) [CompleteLattice L] (m : L → L → L),
    (∀ x y, m x y = m y x) →
    (∀ x (S : Set L), m x (sSup S) = sSup (m x '' S)) →
    (∀ x y, (∀ z, m y z = ⊥ → m x z = ⊥) → x ≤ y) →
    (∀ x, m x (bcomp m x) = ⊥) ∧ (∀ x, bcomp m (bcomp m x) = x) ∧
    (∀ S : Set L, bcomp m (sSup S) = sInf (bcomp m '' S)) ∧
    (∀ S : Set L, bcomp m (sInf S) = sSup (bcomp m '' S)) := by
  sorry

end OMA.S_mo_110274
