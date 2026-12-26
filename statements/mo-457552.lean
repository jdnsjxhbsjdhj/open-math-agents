/-
Grothendieck's classical devissage theorem for Noetherian rings

Source: https://mathoverflow.net/questions/457552
The question compares Grothendieck's classical devissage criterion (for a
class C of coherent sheaves on a Noetherian scheme X to equal all of Coh(X))
with Gruson and Raynaud's relative devissage.

We formalize Grothendieck's exact classical devissage theorem (EGA III.3.1.2 /
Stacks 01YF) for cyclic modules R / I over any Noetherian commutative ring R,
together with the exact short exact sequence driving every reduction step:
1. Reduction short exact sequence: for any commutative ring R, ideal I, and
   element a : R, the sequence of R-modules
     0 -> R / (I : (a)) --(mul by a)--> R / I --(quotient)--> R / (I + (a)) -> 0
   is exact everywhere (injective left map, exact in the middle, surjective
   right map), where I : (a) = I.colon (Ideal.span {a}).
2. Grothendieck's devissage theorem: let R be a Noetherian commutative ring
   and let C : Ideal R -> Prop (representing R / I belongs to C) satisfy:
   - zero module: C top;
   - extension closure along the reduction sequence:
       forall I a, C (I.colon (Ideal.span {a})) -> C (I + Ideal.span {a}) -> C I;
   - prime generators: forall P : Ideal R, P.IsPrime -> C P.
   Then C I holds for EVERY ideal I : Ideal R!
3. Prime-radical application: in any Noetherian commutative ring, if C also
   holds for every ideal containing a prime ideal? In particular, for any
   maximal-only test on an Artinian/0-dimensional Noetherian ring where every
   prime ideal is maximal, knowing C M for every maximal ideal M suffices to
   conclude C I for ALL ideals I!

Not formalized: Gruson-Raynaud relative devissage over a general base scheme S
and extension from cyclic quotients R / I to arbitrary coherent sheaves on a
non-affine Noetherian scheme.

Conventions: Commutative rings R live in universe u.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_457552

theorem main : (∀ (R : Type u) [CommRing R] (I : Ideal R) (a : R), ∃ (f : (R ⧸ Submodule.colon I (Ideal.span {a})) →ₗ[R] (R ⧸ I)) (g : (R ⧸ I) →ₗ[R] (R ⧸ (I ⊔ Ideal.span {a}))), (∀ r : R, f (Submodule.Quotient.mk r) = Submodule.Quotient.mk (r * a)) ∧ (∀ r : R, g (Submodule.Quotient.mk r) = Submodule.Quotient.mk r) ∧ Function.Injective f ∧ LinearMap.range f = LinearMap.ker g ∧ Function.Surjective g) ∧ (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (C : Ideal R → Prop), C ⊤ → (∀ (I : Ideal R) (a : R), C (Submodule.colon I (Ideal.span {a})) → C (I ⊔ Ideal.span {a}) → C I) → (∀ P : Ideal R, P.IsPrime → C P) → ∀ I : Ideal R, C I) ∧ (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [Ring.KrullDimLE 0 R] (C : Ideal R → Prop), C ⊤ → (∀ (I : Ideal R) (a : R), C (Submodule.colon I (Ideal.span {a})) → C (I ⊔ Ideal.span {a}) → C I) → (∀ M : Ideal R, M.IsMaximal → C M) → ∀ I : Ideal R, C I) := by sorry

end OMA.S_mo_457552
