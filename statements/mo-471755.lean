import Mathlib

/-!
# Modular perverse sheaves cannot be compared with D-modules: the example of the Springer correspondence

Source: https://mathoverflow.net/questions/471755

The question asks what perverse sheaves offer over D-modules and, as a specific example, whether the modular generalized
Springer correspondence could be proved solely with D-modules, and whether there would be an essential difference which is
not a consequence of the Riemann-Hilbert correspondence.

D-modules on a complex variety form a category linear over ℂ, while modular perverse sheaves form a category linear over a
field k of characteristic l. The Springer correspondence for a group with Weyl group W is governed by modules over k[W],
the endomorphism algebra of the Springer sheaf with coefficients in k. `main` states:
(1) every additive functor between a category linear over a field of characteristic l and a category linear over a field of
characteristic 0, in either direction, sends all objects to zero;
(2) if l divides the order of W then k[W] is not semisimple, while K[W] is semisimple for K of characteristic 0;
(3) if W is a commutative l-group, as for GL_2 and l = 2, then every simple k[W]-module is trivial, while in characteristic
0 there is a simple module which is not trivial as soon as W is not trivial.
-/

namespace OMA.S_mo_471755

open CategoryTheory Limits

/-- `W` acts trivially on the `k[W]`-module `V`. -/
def TrivialAction (k W V : Type) [Field k] [Group W] [AddCommGroup V] [Module (MonoidAlgebra k W) V] : Prop :=
  ∀ (w : W) (v : V), MonoidAlgebra.of k W w • v = v

theorem main : ∀ (l : ℕ) [Fact l.Prime] (k K : Type) [Field k] [CharP k l] [Field K] [CharZero K],
    (∀ (P D : Type 1) [Category.{0} P] [Preadditive P] [Linear k P] [Category.{0} D] [Preadditive D] [Linear K D],
      (∀ F : P ⥤ D, F.Additive → ∀ X, IsZero (F.obj X)) ∧ (∀ G : D ⥤ P, G.Additive → ∀ Y, IsZero (G.obj Y))) ∧
    (∀ (W : Type) [Group W] [Finite W],
      (l ∣ Nat.card W → ¬ IsSemisimpleRing (MonoidAlgebra k W)) ∧ IsSemisimpleRing (MonoidAlgebra K W)) ∧
    (∀ (W : Type) [Group W] [Finite W], (∀ a b : W, a * b = b * a) → IsPGroup l W →
      ∀ (V : Type) [AddCommGroup V] [Module (MonoidAlgebra k W) V], IsSimpleModule (MonoidAlgebra k W) V →
        TrivialAction k W V) ∧
    (∀ (W : Type) [Group W] [Finite W] [Nontrivial W], ∃ (V : Type) (_ : AddCommGroup V)
      (_ : Module (MonoidAlgebra K W) V), IsSimpleModule (MonoidAlgebra K W) V ∧ ¬ TrivialAction K W V) := by
  sorry

end OMA.S_mo_471755
