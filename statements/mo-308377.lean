import Mathlib

/-!
# The first fppf direct image of a smooth affine group along a finite flat morphism is trivial

Source: https://mathoverflow.net/questions/308377

Let f : X' ⟶ X be finite, flat and of finite presentation, and A a smooth commutative group scheme over X'. The post asks for
criteria for the representability of the fppf sheaf R¹f_* A. This sheaf is associated to the presheaf that sends T over X to
the set of isomorphism classes of A-torsors on X' × T. We prove, for A affine over X', that R¹f_* A is trivial, so it is
always representable, by the trivial group: every A-torsor over X' × T becomes trivial over X' × T' for a smooth surjective
T' ⟶ T. In particular the case A = G_m says that the Picard functor of a finite flat X' over X is trivial as a sheaf.

The question is local on X and the hypotheses are stable under base change along T ⟶ X, so main is about an arbitrary
ring R (the affine scheme T) and an R-algebra S that is finite and projective as a module (the affine scheme X' × T; finite
projective is the same as finite, flat and of finite presentation). The group is the spectrum of a smooth Hopf algebra H over
S. Commutativity of the group is not needed. A torsor under an affine group scheme is affine, so it is given by an S-algebra
B with a coaction of H.
-/

open TensorProduct

namespace OMA.S_mo_308377

universe u

/-- Let P be the spectrum of B with the right action of the group G, the spectrum of H, given by ρ, and let σ be a T-point
of P. This is the map on functions of the orbit map from G_T to P_T that sends g to σ g. -/
noncomputable def orbitMap {S B H : Type u} [CommRing S] [CommRing B] [Algebra S B] [CommRing H] [Algebra S H]
    (ρ : B →ₐ[S] B ⊗[S] H) {T : Type u} [CommRing T] [Algebra S T] (σ : B →ₐ[S] T) : T ⊗[S] B →ₐ[T] T ⊗[S] H :=
  Algebra.TensorProduct.lift (Algebra.ofId T (T ⊗[S] H)) ((Algebra.TensorProduct.map σ (AlgHom.id S H)).comp ρ)
    fun _ _ => Commute.all _ _

/-- The spectrum of B with the coaction ρ is an fppf torsor over the spectrum of S under the spectrum of H: ρ is a coaction,
the structure morphism is an fppf cover, and the action is simply transitive, that is (p, g) ↦ (p, p g) is an
isomorphism. -/
structure IsTorsor (S H B : Type u) [CommRing S] [CommRing H] [HopfAlgebra S H] [CommRing B] [Algebra S B]
    (ρ : B →ₐ[S] B ⊗[S] H) : Prop where
  coassoc : ((Algebra.TensorProduct.assoc S S S B H H).toAlgHom.comp (Algebra.TensorProduct.map ρ (AlgHom.id S H))).comp ρ =
    (Algebra.TensorProduct.map (AlgHom.id S B) (Bialgebra.comulAlgHom S H)).comp ρ
  counit : ((Algebra.TensorProduct.rid S S B).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id S B) (Bialgebra.counitAlgHom S H))).comp ρ = AlgHom.id S B
  faithfullyFlat : Module.FaithfullyFlat S B
  finitePresentation : Algebra.FinitePresentation S B
  orbit_bijective : Function.Bijective (orbitMap ρ (AlgHom.id S B))

theorem main :
    ∀ (R S H : Type u) [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S] [Module.Projective R S]
      [CommRing H] [HopfAlgebra S H] [Algebra.Smooth S H]
      (B : Type u) [CommRing B] [Algebra S B] (ρ : B →ₐ[S] B ⊗[S] H), IsTorsor S H B ρ →
      ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R'),
        Algebra.Smooth R R' ∧ Module.FaithfullyFlat R R' ∧
        ∃ σ : B →ₐ[S] S ⊗[R] R', Function.Bijective (orbitMap ρ σ) := by
  sorry

end OMA.S_mo_308377
