import Mathlib

/-!
# No smoothness criterion from topological cohomology

Source: https://mathoverflow.net/questions/331173

The post asks for a condition on the cohomology of a proper variety, with its functorial extra structure, which is
equivalent to smoothness. For cohomology theories which depend only on the topology (singular cohomology, or
etale cohomology, which is invariant under universal homeomorphisms) the answer is negative, already for plane curves.

For coprime 0 < p < q let X(p,q) be the projective plane curve y^p z^(q-p) = x^q, and let nu from the projective line to
X(p,q) be [s:t] -> [s^(q-p) t^p : t^q : s^q], its normalisation. We prove:

* nu is a bijection on K-points for every field K, in every characteristic, so it is a universal homeomorphism;
* X(p,q) is singular as soon as q is at least 3, while the conic X(1,2) is smooth, over every field;
* over the complex numbers nu is a homeomorphism for the classical topology;
* consequently, for every functor from topological spaces to any category and every isomorphism invariant property S of
  its values, S does not detect smoothness, even among these rational curves.

Extra structure compatible with algebraic maps (mixed Hodge structures, Galois action) does not help, since the
isomorphism is induced by the algebraic map nu. The post allows also theories which are not topological
invariants of singular varieties; these are not covered.
-/

open CategoryTheory

namespace OMA.S_mo_331173

/-- The homogeneous equation y^p z^(q-p) - x^q, with x, y, z = X 0, X 1, X 2. -/
noncomputable def equation (p q : ℕ) (K : Type) [Field K] : MvPolynomial (Fin 3) K :=
  MvPolynomial.X 1 ^ p * MvPolynomial.X 2 ^ (q - p) - MvPolynomial.X 0 ^ q

/-- The K-points of the projective line. -/
abbrev Line (K : Type) [Field K] : Type := Projectivization K (Fin 2 → K)

/-- The K-points of the projective curve X(p,q). -/
def Curve (p q : ℕ) (K : Type) [Field K] : Type :=
  {P : Projectivization K (Fin 3 → K) // MvPolynomial.eval P.rep (equation p q K) = 0}

/-- Jacobian criterion: a K-point is singular when all partial derivatives of the equation vanish there. -/
def IsSingularPoint {p q : ℕ} {K : Type} [Field K] (P : Curve p q K) : Prop :=
  ∀ i, MvPolynomial.eval P.1.rep (MvPolynomial.pderiv i (equation p q K)) = 0

/-- The curve has no singular point. -/
def IsSmoothCurve (p q : ℕ) (K : Type) [Field K] : Prop := ∀ P : Curve p q K, ¬ IsSingularPoint P

/-- The coordinates of the normalisation. -/
def param (p q : ℕ) {K : Type} [Field K] (a : Fin 2 → K) : Fin 3 → K :=
  ![a 0 ^ (q - p) * a 1 ^ p, a 1 ^ q, a 0 ^ q]

/-- nu is the normalisation map [s:t] -> [s^(q-p) t^p : t^q : s^q]. -/
def IsNormalisation {p q : ℕ} {K : Type} [Field K] (nu : Line K → Curve p q K) : Prop :=
  ∀ (a : Fin 2 → K) (ha : a ≠ 0), ∃ hb : param p q a ≠ 0,
    (nu (Projectivization.mk K a ha)).1 = Projectivization.mk K (param p q a) hb

/-- The classical topology on projective space: the quotient topology. -/
noncomputable instance classicalTopology (n : ℕ) : TopologicalSpace (Projectivization ℂ (Fin n → ℂ)) :=
  TopologicalSpace.coinduced
    (fun v : {v : Fin n → ℂ // v ≠ 0} => Projectivization.mk ℂ v.1 v.2) inferInstance

noncomputable instance (p q : ℕ) : TopologicalSpace (Curve p q ℂ) := instTopologicalSpaceSubtype

universe v u

theorem main :
    (∀ p q : ℕ, 0 < p → p < q → Nat.Coprime p q →
      (∀ (K : Type) [Field K], ∃ nu : Line K → Curve p q K, IsNormalisation nu ∧ Function.Bijective nu) ∧
      (∀ (K : Type) [Field K], IsSmoothCurve p q K ↔ q = 2) ∧
      (∃ nu : Line ℂ ≃ₜ Curve p q ℂ, IsNormalisation nu)) ∧
    (∀ (D : Type u) [Category.{v} D] (H : TopCat.{0} ⥤ D) (S : D → Prop),
      (∀ A B : D, Nonempty (A ≅ B) → (S A ↔ S B)) →
      ¬ ∀ p q : ℕ, 0 < p → p < q → Nat.Coprime p q →
        (IsSmoothCurve p q ℂ ↔ S (H.obj (TopCat.of (Curve p q ℂ))))) := by
  sorry

end OMA.S_mo_331173
