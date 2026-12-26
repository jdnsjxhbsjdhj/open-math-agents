import Mathlib

/-!
# A Poisson structure on the affine chart of (P^1)^N compatible with the standard Poisson Lie sl_2

Source: https://mathoverflow.net/questions/89915

The post asks, already for m = 2, for a natural Poisson structure on N-tuples of points of P^1
for which the diagonal action of PGL_2 with its standard Poisson Lie structure is a Poisson
action, and whether it passes to the quotient (the configuration space).

Setting. R is any commutative ring of functions on the affine chart with coordinates z_1..z_N
(for instance smooth, polynomial or rational functions), D i is the partial derivative in z_i:
commuting derivations with D i (z j) = delta_ij. The bracket is the biderivation with
{z_i, z_j} = z_i (z_i - z_j) for i < j. The fields vE = sum of D i, vH = sum of z_i D i and
vQ = sum of z_i^2 D i generate the diagonal Moebius action (translations, dilations, special
conformal maps).

main proves: the bracket has the stated values on coordinates, is antisymmetric, satisfies the
Leibniz rule and the Jacobi identity (so it is a Poisson bracket); the Lie derivatives of the
bracket along vE, vH, vQ are vH wedge vE, 0 and vH wedge vQ, which is the infinitesimal form of
a Poisson action for the standard Lie bialgebra structure of sl_2 (cobracket of h zero, cobrackets
of e and f proportional to e wedge h and f wedge h); twice the bracket is vQ wedge vE plus the
Moebius invariant bivector sum over i < j of (z_i - z_j)^2 D i wedge D j; hence invariant functions
are closed under the bracket, and on them twice the bracket is the invariant bivector.
-/

namespace OMA.S_mo_89915

/-- Coefficients: z_i (z_i - z_j) for i < j, extended antisymmetrically. -/
def coef {R : Type} [CommRing R] {N : ℕ} (z : Fin N → R) (i j : Fin N) : R :=
  if i < j then z i * (z i - z j) else if j < i then z j * (z i - z j) else 0

/-- The bracket of f and g. -/
def bracket {R : Type} [CommRing R] {N : ℕ} (D : Fin N → Derivation ℤ R R) (z : Fin N → R)
    (f g : R) : R :=
  ∑ i, ∑ j, coef z i j * (D i f * D j g)

/-- Generator of simultaneous translations. -/
def vE {R : Type} [CommRing R] {N : ℕ} (D : Fin N → Derivation ℤ R R) (f : R) : R :=
  ∑ i, D i f

/-- Generator of simultaneous dilations. -/
def vH {R : Type} [CommRing R] {N : ℕ} (D : Fin N → Derivation ℤ R R) (z : Fin N → R)
    (f : R) : R :=
  ∑ i, z i * D i f

/-- Generator of simultaneous special conformal maps. -/
def vQ {R : Type} [CommRing R] {N : ℕ} (D : Fin N → Derivation ℤ R R) (z : Fin N → R)
    (f : R) : R :=
  ∑ i, z i ^ 2 * D i f

/-- The Moebius invariant bivector: sum over i < j of (z_i - z_j)^2 D i wedge D j. -/
def invBracket {R : Type} [CommRing R] {N : ℕ} (D : Fin N → Derivation ℤ R R) (z : Fin N → R)
    (f g : R) : R :=
  ∑ i, ∑ j, (if i < j then (z i - z j) ^ 2 else if j < i then -(z i - z j) ^ 2 else 0) *
    (D i f * D j g)

theorem main : ∀ (R : Type) [CommRing R] (N : ℕ) (D : Fin N → Derivation ℤ R R) (z : Fin N → R),
    (∀ i j f, D i (D j f) = D j (D i f)) →
    (∀ i j, D i (z j) = if i = j then 1 else 0) →
    (∀ i j, i < j → bracket D z (z i) (z j) = z i * (z i - z j)) ∧
    (∀ f g, bracket D z f g = -bracket D z g f) ∧
    (∀ f g h, bracket D z (f * g) h = f * bracket D z g h + g * bracket D z f h) ∧
    (∀ f g h, bracket D z f (bracket D z g h) + bracket D z g (bracket D z h f) +
      bracket D z h (bracket D z f g) = 0) ∧
    (∀ f g, vE D (bracket D z f g) - bracket D z (vE D f) g - bracket D z f (vE D g) =
      vH D z f * vE D g - vE D f * vH D z g) ∧
    (∀ f g, vH D z (bracket D z f g) - bracket D z (vH D z f) g - bracket D z f (vH D z g) = 0) ∧
    (∀ f g, vQ D z (bracket D z f g) - bracket D z (vQ D z f) g - bracket D z f (vQ D z g) =
      vH D z f * vQ D z g - vQ D z f * vH D z g) ∧
    (∀ f g, 2 * bracket D z f g =
      vQ D z f * vE D g - vE D f * vQ D z g + invBracket D z f g) ∧
    (∀ f g, vE D f = 0 → vH D z f = 0 → vQ D z f = 0 →
      vE D g = 0 → vH D z g = 0 → vQ D z g = 0 →
      vE D (bracket D z f g) = 0 ∧ vH D z (bracket D z f g) = 0 ∧
      vQ D z (bracket D z f g) = 0 ∧ 2 * bracket D z f g = invBracket D z f g) := by
  sorry

end OMA.S_mo_89915
