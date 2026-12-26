import Mathlib

/-!
# Can a proper nonzero thick subcategory of the singularity category be strongly generated?

Source: https://arxiv.org/abs/2612.27638 (Yuki Mifune, Strong generation of subcategories in
module and singularity categories over local rings, v1), Question 1.1, with the convention on
page 2 and Definition 2.1 (3).
Credit: @Pampasgras

The question. Let R be a commutative noetherian local ring and let T be a nonzero thick
subcategory of the singularity category Dsg(R) = Db(mod R) / Perf(R) with dim T finite, that is,
T = ⟨G⟩_n for some object G of T and some n ≥ 1. Does it follow that T = Dsg(R)? We state the
affirmative answer for all R and T, as the paper asks it. The site asks the same thing in the form:
no nonzero proper thick subcategory of Dsg(R) is strongly generated.

Conventions.
* Db(mod R) is Mathlib's `DerivedCategory.Bounded` of the abelian category `FGModuleCat R` of
  finitely generated modules (abelian as R is noetherian). The class `HasDerivedCategory` only
  chooses a localization at the quasi-isomorphisms. It always exists
  (`HasDerivedCategory.standard`), and any two choices are equivalent.
* Perfect complexes are the objects isomorphic in the derived category to a bounded complex of
  finitely generated projective modules. The instance after `perf` proves that they form a
  triangulated subcategory. Mathlib needs this to give the quotient its triangulated structure.
  The proof follows the merged proof of mo-203919 on this site.
* The Verdier quotient is the localization at `(perf R).trW`, the morphisms with a perfect cone,
  with Mathlib's triangulated structure. Its distinguished triangles are those isomorphic to the
  image of a distinguished triangle.
* Subcategories are strictly full, as in the paper, so they are predicates on objects that respect
  isomorphisms (`ObjectProperty`). Thick means triangulated (contains zero, closed under shifts and
  extensions) and closed under direct summands (retracts; in a triangulated category each retract
  is a direct summand).
* ⟨G⟩_n is Mathlib's `(ObjectProperty.singleton G).triangEnvelopeIter (n - 1)`, which counts the
  extensions (cones) instead of the layers. Value 0 gives the summands of finite direct sums of
  shifts of G. Value k + 1 gives the summands of the objects M in a triangle X → M → Y → X[1]
  with X of value k and Y of value 0 (`ObjectProperty.triangEnvelopeIter_succ'`), as in the
  source. So n ≥ 1 in the source is k = n - 1 ≥ 0 here.
* Nonzero means that T contains an object that is not a zero object. If R is regular then Dsg(R) = 0
  and there is no such T.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe w u

namespace OMA.S_singularity_category_strong_generation_conjecture

section Definitions

variable (R : Type u) [CommRing R] [IsNoetherianRing R]

/-- A strictly perfect complex: a cochain complex of finitely generated modules that is zero outside
a finite range of degrees and has projective terms. -/
def IsStrictlyPerfect (K : CochainComplex (FGModuleCat.{u} R) ℤ) : Prop :=
  (∃ a b : ℤ, ∀ i : ℤ, i < a ∨ b < i → IsZero (K.X i)) ∧
    ∀ i : ℤ, Module.Projective R (K.X i)

variable [HasDerivedCategory.{w} (FGModuleCat.{u} R)]

/-- The perfect complexes Perf(R), as a full subcategory of Db(mod R). -/
def perf : ObjectProperty (DerivedCategory.Bounded.{w} (FGModuleCat.{u} R)) :=
  fun X => ∃ K : CochainComplex (FGModuleCat.{u} R) ℤ,
    IsStrictlyPerfect R K ∧ Nonempty (X.obj ≅ DerivedCategory.Q.obj K)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-203919.lean (adapted)
/-- Perfect complexes form a triangulated subcategory of Db(mod R). -/
instance : (perf.{w} R).IsTriangulated := by
  have hiso : (perf.{w} R).IsClosedUnderIsomorphisms :=
    ⟨fun e ⟨K, hK, ⟨eK⟩⟩ => ⟨K, hK, ⟨(ObjectProperty.ι _).mapIso e.symm ≪≫ eK⟩⟩⟩
  have hzero : (perf.{w} R).ContainsZero := by
    refine ⟨0, isZero_zero _, 0, ⟨⟨0, 0, fun i _ => ?_⟩, fun i => ?_⟩, ⟨?_⟩⟩
    · exact (HomologicalComplex.eval _ _ i).map_isZero (isZero_zero _)
    · have h : IsZero ((0 : CochainComplex (FGModuleCat.{u} R) ℤ).X i) :=
        (HomologicalComplex.eval _ _ i).map_isZero (isZero_zero _)
      have h' := ModuleCat.subsingleton_of_isZero ((forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)).map_isZero h)
      exact @Module.Projective.of_free _ _ _ _ _ (@Module.Free.of_subsingleton _ _ _ _ _ h')
    · exact ((ObjectProperty.ι _).map_isZero (isZero_zero _)).iso
        (DerivedCategory.Q.map_isZero (isZero_zero _))
  have hshift : (perf.{w} R).IsStableUnderShift ℤ :=
    ⟨fun n => ⟨fun X ⟨K, ⟨⟨a, b, hab⟩, hP⟩, ⟨eK⟩⟩ =>
      ⟨K⟦n⟧, ⟨⟨a - n, b - n, fun i hi => hab (i + n) (by omega)⟩, fun i => hP (i + n)⟩,
        ⟨((ObjectProperty.ι _).commShiftIso n).app X ≪≫ (shiftFunctor _ n).mapIso eK ≪≫
          ((DerivedCategory.Q.commShiftIso n).app K).symm⟩⟩⟩⟩
  have hcone : (perf.{w} R).IsTriangulatedClosed₃ := by
    refine ObjectProperty.IsTriangulatedClosed₃.mk' fun T hT h₁ h₂ => ?_
    obtain ⟨K, ⟨⟨a₁, b₁, hK⟩, hKP⟩, ⟨e₁⟩⟩ := h₁
    obtain ⟨L, ⟨⟨a₂, b₂, hL⟩, hLP⟩, ⟨e₂⟩⟩ := h₂
    have hproj : ∀ i, Projective (K.X i) := fun i => by
      have := hKP i
      refine ⟨fun {E X} f e he => ?_⟩
      have hs : Function.Surjective e.hom.hom :=
        (ModuleCat.epi_iff_surjective _).1
          (inferInstanceAs (Epi ((forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)).map e)))
      obtain ⟨g, hg⟩ := Module.projective_lifting_property e.hom.hom f.hom.hom hs
      exact ⟨ObjectProperty.homMk (ModuleCat.ofHom g), by ext x; exact LinearMap.congr_fun hg x⟩
    have : K.IsStrictlyLE b₁ := (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi => hK i (Or.inr hi)
    have : K.IsKProjective := CochainComplex.isKProjective_of_projective K b₁
    obtain ⟨fh, hfh⟩ := (CochainComplex.IsKProjective.Qh_map_bijective (K := K)
      (L := (HomotopyCategory.quotient _ _).obj L)).2 (e₁.inv ≫ T.mor₁.hom ≫ e₂.hom)
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective fh
    have hT₁ := (ObjectProperty.ι (DerivedCategory.TStructure.t
      (C := FGModuleCat.{u} R)).bounded).map_distinguished T hT
    have hT₂ := DerivedCategory.Qh.map_distinguished _
      (HomotopyCategory.mappingCone_triangleh_distinguished f)
    obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso _ _ hT₁ hT₂
      (Arrow.isoMk e₁ e₂ ((congrArg (e₁.hom ≫ ·) hfh).trans (e₁.hom_inv_id_assoc _)))
    refine ⟨CochainComplex.mappingCone f, ⟨⟨min (a₁ - 1) a₂, max (b₁ - 1) b₂, fun i hi => ?_⟩,
      fun i => ?_⟩, ⟨Triangle.π₃.mapIso e⟩⟩
    · rw [CochainComplex.mappingCone.isZero_X_iff f i]
      exact ⟨hK (i + 1) (by omega), hL i (by omega)⟩
    · have := preservesBinaryBiproducts_of_preservesBiproducts
        (forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R))
      have eb := (forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)).mapIso
        (HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i + 1) rfl) ≪≫
        (forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)).mapBiprod _ _ ≪≫
        ModuleCat.biprodIsoProd _ _
      have := hKP (i + 1)
      have := hLP i
      have : Module.Projective R (ModuleCat.of R
          ((forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)).obj (K.X (i + 1)) ×
            (forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)).obj (L.X i))) :=
        inferInstanceAs (Module.Projective R (K.X (i + 1) × L.X i))
      exact Module.Projective.of_equiv eb.toLinearEquiv.symm
  have := ObjectProperty.IsTriangulatedClosed₂.of_isTriangulatedClosed₃ (P := perf.{w} R)
  exact ⟨⟩

/-- The singularity category Dsg(R) = Db(mod R) / Perf(R). -/
abbrev SingularityCategory : Type (u + 1) := (perf.{w} R).trW.Localization

end Definitions

/-- Question 1.1 of arXiv:2612.27638 in the affirmative form: over a commutative noetherian local
ring R, a nonzero thick subcategory T of Dsg(R) that is strongly generated, T = ⟨G⟩_(k+1) with G in T,
is all of Dsg(R). -/
theorem main : ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [HasDerivedCategory.{w} (FGModuleCat.{u} R)]
    (T : ObjectProperty (SingularityCategory.{w} R))
    [T.IsTriangulated] [T.IsStableUnderRetracts],
    (∃ X, T X ∧ ¬ IsZero X) →
    (∃ G, T G ∧ ∃ k : ℕ, T = (ObjectProperty.singleton G).triangEnvelopeIter k) →
    T = ⊤ := by
  sorry

end OMA.S_singularity_category_strong_generation_conjecture
