import Mathlib

/-!
# Complexes that are locally constant along strata satisfy condition (∗) of SGA 7, Exposé XIV, 1.3.6

Source: https://mathoverflow.net/questions/498861

Let f be a map from X to the unit disc and K a complex of sheaves on X. Condition (∗) of SGA 7, XIV, 1.3.6 says that for
all i the punctured disc is covered by opens U with a homeomorphism φ from the inverse image of U to Y × U over U and a sheaf
G on Y such that the restriction of Hⁱ(K) is isomorphic to the pullback of G along the projection to Y. SGA 7 asserts that,
after shrinking the disc, Thom's theorem gives (∗) if every Hⁱ(K) is locally constant on the strata of a stratification.
The post accepts the shrinking and the fibration given by Thom's theorem and asks why the sheaves then have the required
form.

We prove this step. The conclusion of Thom's isotopy theorem is the hypothesis StratifiedTrivialization: near every point of
the punctured disc there is a trivialization of f which maps every stratum to a product of a subset of Y with the base.
We show that then (∗) holds, with opens U and homeomorphisms φ that do not depend on i, and with φ still compatible with the
strata. No further property of the stratification or of f is used, so they are not listed as hypotheses.

A sheaf on a space is called constant if it is a pullback of a sheaf on a point.
-/

open CategoryTheory TopologicalSpace

namespace OMA.S_mo_498861

/-- The punctured open unit disc. -/
def puncturedDisc : Set ℂ := {t | 0 < ‖t‖ ∧ ‖t‖ < 1}

/-- The inclusion of a subspace. -/
def inclusionOf {X : TopCat.{0}} (S : Set X) : TopCat.of S ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The map to a point. -/
def toPoint (X : TopCat.{0}) : X ⟶ TopCat.of PUnit.{1} := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩

/-- The inverse image of sheaves of abelian groups. -/
noncomputable abbrev inverseImage {X Y : TopCat.{0}} (h : X ⟶ Y) :
    TopCat.Sheaf AddCommGrpCat.{0} Y ⥤ TopCat.Sheaf AddCommGrpCat.{0} X :=
  TopCat.Sheaf.pullback AddCommGrpCat.{0} h

/-- The restriction of F to the subspace S is locally constant: every point of S has an open neighbourhood N such that the
restriction of F to S ∩ N is constant. -/
def IsLocallyConstantOn {X : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat.{0} X) (S : Set X) : Prop :=
  ∀ x ∈ S, ∃ N : Opens X, x ∈ N ∧ ∃ A : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of PUnit.{1}),
    Nonempty ((inverseImage (inclusionOf (S ∩ N))).obj F ≅ (inverseImage (toPoint _)).obj A)

/-- The conclusion of Thom's isotopy theorem for f and the strata S α over the punctured disc: f is locally trivial there, by
trivializations that map every stratum to a product. -/
def StratifiedTrivialization {X : TopCat.{0}} (f : X → ℂ) {I : Type} (S : I → Set X) : Prop :=
  ∀ t ∈ puncturedDisc, ∃ U : Set ℂ, IsOpen U ∧ t ∈ U ∧ U ⊆ puncturedDisc ∧
    ∃ (Y : Type) (_ : TopologicalSpace Y) (φ : (f ⁻¹' U : Set X) ≃ₜ Y × U),
      (∀ x, ((φ x).2 : ℂ) = f x.1) ∧ ∀ α, ∃ Yα : Set Y, ∀ x, x.1 ∈ S α ↔ (φ x).1 ∈ Yα

theorem main :
    ∀ (X : TopCat.{0}) (f : X → ℂ) (I : Type) (S : I → Set X),
      (∀ x, f x ∈ puncturedDisc → ∃ α, x ∈ S α) → StratifiedTrivialization f S →
      ∀ K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℤ,
        (∀ (i : ℤ) (α : I), IsLocallyConstantOn (K.homology i) (S α)) →
        ∀ t ∈ puncturedDisc, ∃ U : Set ℂ, IsOpen U ∧ t ∈ U ∧ U ⊆ puncturedDisc ∧
          ∃ (Y : Type) (_ : TopologicalSpace Y) (φ : (f ⁻¹' U : Set X) ≃ₜ Y × U),
            (∀ x, ((φ x).2 : ℂ) = f x.1) ∧ (∀ α, ∃ Yα : Set Y, ∀ x, x.1 ∈ S α ↔ (φ x).1 ∈ Yα) ∧
            ∀ i : ℤ, ∃ G : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Y),
              Nonempty ((inverseImage (inclusionOf (f ⁻¹' U))).obj (K.homology i) ≅
                (inverseImage (TopCat.ofHom ⟨φ, φ.continuous⟩ : TopCat.of (f ⁻¹' U : Set X) ⟶ TopCat.of (Y × U))).obj
                  ((inverseImage (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ : TopCat.of (Y × U) ⟶ TopCat.of Y)).obj G)) := by
  sorry

end OMA.S_mo_498861
