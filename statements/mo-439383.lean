import Mathlib

/-!
# Two-periodic complexes of finite dimensional vector spaces up to quasi-isomorphism

Source: https://mathoverflow.net/questions/439383

The post asks for a moduli stack of objects of the derived category of two-periodic complexes in an abelian
category, and as a sanity check asks what it is for finite dimensional vector spaces.  main answers the sanity check
on the level of points: over a field K the objects up to quasi-isomorphism are classified by the two homology
dimensions, every pair of natural numbers occurs, and the difference of the two homology dimensions is the
difference of the dimensions of the two terms.

* TwoPer K V0 V1 is a two-periodic complex: maps d0 from V0 to V1 and d1 from V1 to V0 with both composites zero.
* C.H0 is the homology at V0, the kernel of d0 modulo the image of d1.  The homology at V1 is C.swap.H0.
* Hom C D is a morphism of complexes, and f.IsQuasiIso says that f induces bijections on both homologies.
-/

namespace OMA.S_mo_439383

/-- A two-periodic complex with terms V0 and V1. -/
structure TwoPer (K V0 V1 : Type) [Field K] [AddCommGroup V0] [Module K V0] [AddCommGroup V1] [Module K V1] where
  d0 : V0 →ₗ[K] V1
  d1 : V1 →ₗ[K] V0
  d10 : d1 ∘ₗ d0 = 0
  d01 : d0 ∘ₗ d1 = 0

variable {K V0 V1 W0 W1 : Type} [Field K] [AddCommGroup V0] [Module K V0] [AddCommGroup V1] [Module K V1]
  [AddCommGroup W0] [Module K W0] [AddCommGroup W1] [Module K W1]

/-- The same complex with the roles of the two terms exchanged. -/
def TwoPer.swap (C : TwoPer K V0 V1) : TwoPer K V1 V0 := ⟨C.d1, C.d0, C.d01, C.d10⟩

/-- The boundaries at V0, as a subspace of the cycles at V0. -/
def TwoPer.B0 (C : TwoPer K V0 V1) : Submodule K (LinearMap.ker C.d0) :=
  (LinearMap.range C.d1).comap (LinearMap.ker C.d0).subtype

/-- The homology at V0: cycles modulo boundaries. -/
abbrev TwoPer.H0 (C : TwoPer K V0 V1) : Type := (LinearMap.ker C.d0) ⧸ C.B0

/-- A morphism of two-periodic complexes. -/
structure Hom (C : TwoPer K V0 V1) (D : TwoPer K W0 W1) where
  f0 : V0 →ₗ[K] W0
  f1 : V1 →ₗ[K] W1
  c0 : f1 ∘ₗ C.d0 = D.d0 ∘ₗ f0
  c1 : f0 ∘ₗ C.d1 = D.d1 ∘ₗ f1

/-- The same morphism between the exchanged complexes. -/
def Hom.swap {C : TwoPer K V0 V1} {D : TwoPer K W0 W1} (f : Hom C D) : Hom C.swap D.swap :=
  ⟨f.f1, f.f0, f.c1, f.c0⟩

/-- The map induced by a morphism on the homology at V0. -/
def Hom.H0map {C : TwoPer K V0 V1} {D : TwoPer K W0 W1} (f : Hom C D) : C.H0 →ₗ[K] D.H0 :=
  Submodule.mapQ C.B0 D.B0
    (f.f0.restrict (p := LinearMap.ker C.d0) (q := LinearMap.ker D.d0) (fun x hx =>
      LinearMap.mem_ker.2 ((LinearMap.congr_fun f.c0 x).symm.trans
        ((congrArg f.f1 (LinearMap.mem_ker.1 hx)).trans (map_zero f.f1)))))
    (fun x hx => by
      obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 hx)
      exact Submodule.mem_comap.2 (Submodule.mem_comap.2 (LinearMap.mem_range.2
        ⟨f.f1 y, (LinearMap.congr_fun f.c1 y).symm.trans (congrArg f.f0 hy)⟩)))

/-- A morphism is a quasi-isomorphism if it induces bijections on the homology at V0 and at V1. -/
def Hom.IsQuasiIso {C : TwoPer K V0 V1} {D : TwoPer K W0 W1} (f : Hom C D) : Prop :=
  Function.Bijective f.H0map ∧ Function.Bijective f.swap.H0map

theorem main :
    -- classification: a quasi-isomorphism from C to D exists if and only if the homology dimensions agree
    (∀ (K V0 V1 W0 W1 : Type) [Field K]
        [AddCommGroup V0] [Module K V0] [FiniteDimensional K V0]
        [AddCommGroup V1] [Module K V1] [FiniteDimensional K V1]
        [AddCommGroup W0] [Module K W0] [FiniteDimensional K W0]
        [AddCommGroup W1] [Module K W1] [FiniteDimensional K W1]
        (C : TwoPer K V0 V1) (D : TwoPer K W0 W1),
        (∃ f : Hom C D, f.IsQuasiIso) ↔
          (Module.finrank K C.H0 = Module.finrank K D.H0 ∧
            Module.finrank K C.swap.H0 = Module.finrank K D.swap.H0)) ∧
    -- every pair of homology dimensions occurs
    (∀ (K : Type) [Field K] (a b : ℕ), ∃ C : TwoPer K (Fin a → K) (Fin b → K),
        Module.finrank K C.H0 = a ∧ Module.finrank K C.swap.H0 = b) ∧
    -- the Euler characteristic of the homology is that of the terms
    (∀ (K V0 V1 : Type) [Field K]
        [AddCommGroup V0] [Module K V0] [FiniteDimensional K V0]
        [AddCommGroup V1] [Module K V1] [FiniteDimensional K V1]
        (C : TwoPer K V0 V1),
        (Module.finrank K C.H0 : ℤ) - (Module.finrank K C.swap.H0 : ℤ) =
          (Module.finrank K V0 : ℤ) - (Module.finrank K V1 : ℤ)) := by
  sorry

end OMA.S_mo_439383
