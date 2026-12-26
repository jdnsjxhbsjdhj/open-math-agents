import OMAStatements.S_mo_393032
import Mathlib

open CategoryTheory

universe u

namespace OMA_Helpers

theorem part_one (ι : Type u) (Q : ι → CommRingCat.{u}) :
    ∃ (R K : CommRingCat.{u}) (f g : R ⟶ K),
      f ≠ g ∧ ∀ (i : ι) (h : K ⟶ Q i), f ≫ h = g ≫ h := by
  let S := Σ i, Q i
  let A := MvPolynomial (Set S) (ULift.{u} ℚ)
  let K := FractionRing A
  refine ⟨CommRingCat.of (Polynomial K), CommRingCat.of K,
    CommRingCat.ofHom (Polynomial.evalRingHom 0),
    CommRingCat.ofHom (Polynomial.evalRingHom 1), ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun t => t.hom Polynomial.X) h
    simp at h1
  · intro i h
    rcases subsingleton_or_nontrivial (Q i) with hs | hn
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact Subsingleton.elim _ _
    · exfalso
      have h1 : Function.Injective (h.hom : K →+* Q i) := RingHom.injective _
      have h2 : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
      have h3 : Function.Injective (MvPolynomial.X : Set S → A) :=
        MvPolynomial.X_injective
      refine Function.cantor_injective
        (fun s : Set S => (⟨i, h.hom (algebraMap A K (MvPolynomial.X s))⟩ : S)) ?_
      intro s t hst
      exact h3 (h2 (h1 (eq_of_heq (Sigma.mk.inj hst).2)))

theorem part_two (κ : Cardinal.{u}) [Fact κ.IsRegular]
    (hacc : IsCardinalAccessibleCategory CommRingCat.{u}ᵒᵖ κ) : False := by
  have := hacc.toHasCardinalFilteredGenerator
  obtain ⟨P, hP, hgen⟩ :=
    HasCardinalFilteredGenerator.exists_small_generator CommRingCat.{u}ᵒᵖ κ
  have : Small.{u} (Subtype P) := hP
  obtain ⟨R, K, f, g, hne, hfg⟩ := part_one (Shrink.{u} (Subtype P))
    (fun i => ((equivShrink (Subtype P)).symm i).1.unop)
  apply hne
  apply Quiver.Hom.op_inj
  refine hgen.isStrongGenerator.isSeparating _ _ ?_
  intro G hG h
  apply Quiver.Hom.unop_inj
  have key : ∀ (T : Subtype P) (k : K ⟶ T.1.unop), f ≫ k = g ≫ k := by
    intro T
    obtain ⟨i, rfl⟩ := (equivShrink (Subtype P)).symm.surjective T
    exact hfg i
  exact key ⟨G, hG⟩ h.unop

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_393032.main := by
  refine ⟨OMA_Helpers.part_one, ?_⟩
  intro κ _ hacc
  exact OMA_Helpers.part_two κ hacc
