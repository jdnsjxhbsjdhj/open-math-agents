import Mathlib

/-!
# The two sides of a toric flip as moduli of stable points: unstable loci of a torus action

Source: https://mathoverflow.net/questions/454354
Credit: @Kay0k1

The post asks whether the flip of a small negative contraction can be constructed by a moduli
approach, as flops are in the Bridgeland and Kawamata picture. The basic local model where
this works is the toric flip: the multiplicative group acts on affine n-space with integer
weights w_i, the contraction target is the invariant quotient, and the two sides X+ and X-
are the moduli spaces of orbits that are stable for the two linearizations (variation of
GIT), that is, the quotients of the complements of the two unstable loci. Main proves the
computation that identifies these loci over any field: (1) a monomial with exponent m is a
semi-invariant of weight wt(m) = sum m_i w_i; (2) all semi-invariant monomials of positive
weight vanish at x if and only if every coordinate of positive weight vanishes at x; (3) the
same for negative weights. So X+ is the quotient of the locus where some positive weight
coordinate is nonzero and X- the same for negative weights.
Scope: only the unstable loci of the linear torus action. Quotients, the flip diagram,
discrepancies, klt pairs, derived categories and moduli of objects in them are not
formalized, and the general question is not decided. Weak fit (toric local model), flagged.
-/

namespace OMA.S_mo_454354

/-- The action of t with weights w: coordinate i is scaled by t ^ (w i). -/
def act {K : Type} [Field K] {n : ℕ} (w : Fin n → ℤ) (t : Kˣ) (x : Fin n → K) :
    Fin n → K :=
  fun i => ((t ^ w i : Kˣ) : K) * x i

/-- The value at x of the monomial with exponent vector m. -/
def mon {K : Type} [Field K] {n : ℕ} (m : Fin n → ℕ) (x : Fin n → K) : K :=
  ∏ i, x i ^ m i

/-- The weight of the monomial with exponent vector m. -/
def wt {n : ℕ} (w : Fin n → ℤ) (m : Fin n → ℕ) : ℤ :=
  ∑ i, (m i : ℤ) * w i

theorem main :
    ∀ (K : Type) [Field K] (n : ℕ) (w : Fin n → ℤ),
      (∀ (t : Kˣ) (m : Fin n → ℕ) (x : Fin n → K),
        mon m (act w t x) = ((t ^ wt w m : Kˣ) : K) * mon m x) ∧
      (∀ x : Fin n → K,
        (∀ m : Fin n → ℕ, 0 < wt w m → mon m x = 0) ↔ (∀ i, 0 < w i → x i = 0)) ∧
      (∀ x : Fin n → K,
        (∀ m : Fin n → ℕ, wt w m < 0 → mon m x = 0) ↔ (∀ i, w i < 0 → x i = 0)) := by
  sorry

end OMA.S_mo_454354
