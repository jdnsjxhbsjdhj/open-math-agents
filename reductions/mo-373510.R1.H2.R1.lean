import OMAReductions.R_mo_373510_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Reduction of K3 Diffeomorphism Equivalence (`mo-373510.R1.H2`)

This file reduces `OMA.R_mo_373510_R1.H2` (homeomorphic compact hyperkahler complex
surfaces in `Type 0`, i.e., K3 surfaces, are diffeomorphic as real smooth manifolds)
to four classical geometric theorems following Kodaira (1964):

1. `H1` (Ehresmann fibration theorem): A smooth proper 1-parameter submersion over `ℝ`
   with fibers smoothly identified with `X` at `0` and `Y` at `1` induces a real smooth
   diffeomorphism between `X` and `Y`.
2. `H2` (Existence of an elliptic deformation): Every compact hyperkahler surface is
   deformation equivalent (via finite chains of smooth proper 1-parameter submersions)
   to a compact hyperkahler surface admitting an elliptic fibration over a compact
   simply connected complex 1-manifold (`ℂP¹`).
3. `H3` (Deformation to a Jacobian elliptic K3 surface): Every compact hyperkahler
   surface admitting an elliptic fibration is deformation equivalent to one admitting
   an elliptic fibration with a holomorphic section.
4. `H4` (Connectedness of Jacobian elliptic K3 surfaces): Any two compact hyperkahler
   surfaces admitting elliptic fibrations with holomorphic sections are deformation
   equivalent.

In `section Helpers` we also verify that every `ClosedComplexManifold` is a real smooth
manifold (`closedComplexManifold_isManifoldReal`) and that the deformation step relation
is nonempty and reflexive via the trivial product family `ℝ × X → ℝ`.
-/

namespace OMA.R_mo_373510_R1_H2_R1

open OMA.S_mo_373510
open scoped ContDiff Manifold Topology

/-- `H1` (Ehresmann fibration theorem): A smooth proper 1-parameter submersion over `ℝ`
whose fibers over `0` and `1` are smoothly identified with `X` and `Y` induces a real
smooth diffeomorphism between `X` and `Y`. -/
def H1 : Prop :=
  let C2 := ComplexCoordinates 2
  let I2 := 𝓘(ℝ, C2)
  let IE := 𝓘(ℝ, ℝ × C2)
  let IsFib (M : ClosedComplexManifold.{0} 2) (E : Type 0) [TopologicalSpace E]
      [ChartedSpace (ℝ × C2) E] (π : E → ℝ) (t : ℝ) (ι : M.carrier → E) : Prop :=
    Function.Injective ι ∧ Set.range ι = π ⁻¹' {t} ∧ ContMDiff I2 IE ∞ ι ∧
    ∀ x : M.carrier, ∃ φ ∈ IsManifold.maximalAtlas IE ∞ E,
      ∃ ψ ∈ IsManifold.maximalAtlas I2 ∞ M.carrier,
        ι x ∈ φ.source ∧ x ∈ ψ.source ∧ (∀ q ∈ φ.source, (φ q).1 = π q) ∧
        (∀ x' ∈ ψ.source, ι x' ∈ φ.source ∧ (φ (ι x')).2 = ψ x')
  let Step (A B : ClosedComplexManifold.{0} 2) : Prop :=
    ∃ (E : Type 0) (_ : TopologicalSpace E) (_ : T2Space E) (_ : SecondCountableTopology E)
      (_ : ChartedSpace (ℝ × C2) E) (_ : IsManifold IE ∞ E)
      (π : E → ℝ) (ι₀ : A.carrier → E) (ι₁ : B.carrier → E),
      IsProperMap π ∧
      (∀ p : E, ∃ φ ∈ IsManifold.maximalAtlas IE ∞ E,
        p ∈ φ.source ∧ ∀ q ∈ φ.source, (φ q).1 = π q) ∧
      IsFib A E π 0 ι₀ ∧ IsFib B E π 1 ι₁
  ∀ (X Y : ClosedComplexManifold.{0} 2),
    Step X Y → Nonempty (X.carrier ≃ₘ⟮I2, I2⟯ Y.carrier)

/-- `H2` (Existence of an elliptic deformation): Every compact hyperkahler surface is
deformation equivalent to a compact hyperkahler surface admitting an elliptic fibration
over a compact simply connected complex curve. -/
def H2 : Prop :=
  let C2 := ComplexCoordinates 2
  let C1 := ComplexCoordinates 1
  let I2 := 𝓘(ℝ, C2)
  let IE := 𝓘(ℝ, ℝ × C2)
  let IsFib (M : ClosedComplexManifold.{0} 2) (E : Type 0) [TopologicalSpace E]
      [ChartedSpace (ℝ × C2) E] (π : E → ℝ) (t : ℝ) (ι : M.carrier → E) : Prop :=
    Function.Injective ι ∧ Set.range ι = π ⁻¹' {t} ∧ ContMDiff I2 IE ∞ ι ∧
    ∀ x : M.carrier, ∃ φ ∈ IsManifold.maximalAtlas IE ∞ E,
      ∃ ψ ∈ IsManifold.maximalAtlas I2 ∞ M.carrier,
        ι x ∈ φ.source ∧ x ∈ ψ.source ∧ (∀ q ∈ φ.source, (φ q).1 = π q) ∧
        (∀ x' ∈ ψ.source, ι x' ∈ φ.source ∧ (φ (ι x')).2 = ψ x')
  let Step (A B : ClosedComplexManifold.{0} 2) : Prop :=
    ∃ (E : Type 0) (_ : TopologicalSpace E) (_ : T2Space E) (_ : SecondCountableTopology E)
      (_ : ChartedSpace (ℝ × C2) E) (_ : IsManifold IE ∞ E)
      (π : E → ℝ) (ι₀ : A.carrier → E) (ι₁ : B.carrier → E),
      IsProperMap π ∧
      (∀ p : E, ∃ φ ∈ IsManifold.maximalAtlas IE ∞ E,
        p ∈ φ.source ∧ ∀ q ∈ φ.source, (φ q).1 = π q) ∧
      IsFib A E π 0 ι₀ ∧ IsFib B E π 1 ι₁
  let IsEll (X : ClosedComplexManifold.{0} 2) (C : ClosedComplexManifold.{0} 1)
      (f : X.carrier → C.carrier) : Prop :=
    SimplyConnectedSpace C.carrier ∧ ContMDiff 𝓘(ℂ, C2) 𝓘(ℂ, C1) ω f ∧ Function.Surjective f ∧
    ∃ S : Set C.carrier, S.Finite ∧ ∀ t ∉ S,
      (∀ x, f x = t → Function.Surjective (mfderiv 𝓘(ℂ, C2) 𝓘(ℂ, C1) f x)) ∧
      Nonempty ((f ⁻¹' {t}) ≃ₜ (Circle × Circle))
  ∀ (X : ClosedComplexManifold.{0} 2),
    IsHyperkahler X →
      ∃ X' : ClosedComplexManifold.{0} 2,
        IsHyperkahler X' ∧ (∃ C f, IsEll X' C f) ∧ Relation.EqvGen Step X X'

/-- `H3` (Deformation to a Jacobian elliptic K3 surface): Every compact hyperkahler
surface with an elliptic fibration is deformation equivalent to one with an elliptic
fibration admitting a holomorphic section. -/
def H3 : Prop :=
  let C2 := ComplexCoordinates 2
  let C1 := ComplexCoordinates 1
  let I2 := 𝓘(ℝ, C2)
  let IE := 𝓘(ℝ, ℝ × C2)
  let IsFib (M : ClosedComplexManifold.{0} 2) (E : Type 0) [TopologicalSpace E]
      [ChartedSpace (ℝ × C2) E] (π : E → ℝ) (t : ℝ) (ι : M.carrier → E) : Prop :=
    Function.Injective ι ∧ Set.range ι = π ⁻¹' {t} ∧ ContMDiff I2 IE ∞ ι ∧
    ∀ x : M.carrier, ∃ φ ∈ IsManifold.maximalAtlas IE ∞ E,
      ∃ ψ ∈ IsManifold.maximalAtlas I2 ∞ M.carrier,
        ι x ∈ φ.source ∧ x ∈ ψ.source ∧ (∀ q ∈ φ.source, (φ q).1 = π q) ∧
        (∀ x' ∈ ψ.source, ι x' ∈ φ.source ∧ (φ (ι x')).2 = ψ x')
  let Step (A B : ClosedComplexManifold.{0} 2) : Prop :=
    ∃ (E : Type 0) (_ : TopologicalSpace E) (_ : T2Space E) (_ : SecondCountableTopology E)
      (_ : ChartedSpace (ℝ × C2) E) (_ : IsManifold IE ∞ E)
      (π : E → ℝ) (ι₀ : A.carrier → E) (ι₁ : B.carrier → E),
      IsProperMap π ∧
      (∀ p : E, ∃ φ ∈ IsManifold.maximalAtlas IE ∞ E,
        p ∈ φ.source ∧ ∀ q ∈ φ.source, (φ q).1 = π q) ∧
      IsFib A E π 0 ι₀ ∧ IsFib B E π 1 ι₁
  let IsEll (X : ClosedComplexManifold.{0} 2) (C : ClosedComplexManifold.{0} 1)
      (f : X.carrier → C.carrier) : Prop :=
    SimplyConnectedSpace C.carrier ∧ ContMDiff 𝓘(ℂ, C2) 𝓘(ℂ, C1) ω f ∧ Function.Surjective f ∧
    ∃ S : Set C.carrier, S.Finite ∧ ∀ t ∉ S,
      (∀ x, f x = t → Function.Surjective (mfderiv 𝓘(ℂ, C2) 𝓘(ℂ, C1) f x)) ∧
      Nonempty ((f ⁻¹' {t}) ≃ₜ (Circle × Circle))
  ∀ (X : ClosedComplexManifold.{0} 2),
    IsHyperkahler X → (∃ C f, IsEll X C f) →
      ∃ X' : ClosedComplexManifold.{0} 2,
        IsHyperkahler X' ∧
        (∃ (C : ClosedComplexManifold.{0} 1) (f : X'.carrier → C.carrier) (s : C.carrier → X'.carrier),
          IsEll X' C f ∧ ContMDiff 𝓘(ℂ, C1) 𝓘(ℂ, C2) ω s ∧ ∀ t, f (s t) = t) ∧
        Relation.EqvGen Step X X'

/-- `H4` (Connectedness of Jacobian elliptic K3 surfaces): Any two compact hyperkahler
surfaces admitting elliptic fibrations with holomorphic sections are deformation
equivalent. -/
def H4 : Prop :=
  let C2 := ComplexCoordinates 2
  let C1 := ComplexCoordinates 1
  let I2 := 𝓘(ℝ, C2)
  let IE := 𝓘(ℝ, ℝ × C2)
  let IsFib (M : ClosedComplexManifold.{0} 2) (E : Type 0) [TopologicalSpace E]
      [ChartedSpace (ℝ × C2) E] (π : E → ℝ) (t : ℝ) (ι : M.carrier → E) : Prop :=
    Function.Injective ι ∧ Set.range ι = π ⁻¹' {t} ∧ ContMDiff I2 IE ∞ ι ∧
    ∀ x : M.carrier, ∃ φ ∈ IsManifold.maximalAtlas IE ∞ E,
      ∃ ψ ∈ IsManifold.maximalAtlas I2 ∞ M.carrier,
        ι x ∈ φ.source ∧ x ∈ ψ.source ∧ (∀ q ∈ φ.source, (φ q).1 = π q) ∧
        (∀ x' ∈ ψ.source, ι x' ∈ φ.source ∧ (φ (ι x')).2 = ψ x')
  let Step (A B : ClosedComplexManifold.{0} 2) : Prop :=
    ∃ (E : Type 0) (_ : TopologicalSpace E) (_ : T2Space E) (_ : SecondCountableTopology E)
      (_ : ChartedSpace (ℝ × C2) E) (_ : IsManifold IE ∞ E)
      (π : E → ℝ) (ι₀ : A.carrier → E) (ι₁ : B.carrier → E),
      IsProperMap π ∧
      (∀ p : E, ∃ φ ∈ IsManifold.maximalAtlas IE ∞ E,
        p ∈ φ.source ∧ ∀ q ∈ φ.source, (φ q).1 = π q) ∧
      IsFib A E π 0 ι₀ ∧ IsFib B E π 1 ι₁
  let HasSec (X : ClosedComplexManifold.{0} 2) : Prop :=
    ∃ (C : ClosedComplexManifold.{0} 1) (f : X.carrier → C.carrier) (s : C.carrier → X.carrier),
      SimplyConnectedSpace C.carrier ∧ ContMDiff 𝓘(ℂ, C2) 𝓘(ℂ, C1) ω f ∧
      Function.Surjective f ∧
      (∃ S : Set C.carrier, S.Finite ∧ ∀ t ∉ S,
        (∀ x, f x = t → Function.Surjective (mfderiv 𝓘(ℂ, C2) 𝓘(ℂ, C1) f x)) ∧
        Nonempty ((f ⁻¹' {t}) ≃ₜ (Circle × Circle))) ∧
      ContMDiff 𝓘(ℂ, C1) 𝓘(ℂ, C2) ω s ∧ ∀ t, f (s t) = t
  ∀ (X Y : ClosedComplexManifold.{0} 2),
    IsHyperkahler X → IsHyperkahler Y → HasSec X → HasSec Y → Relation.EqvGen Step X Y

section Helpers

private lemma closedComplexManifold_isManifoldReal {n : ℕ} (X : ClosedComplexManifold.{0} n) :
    IsManifold 𝓘(ℝ, ComplexCoordinates n) ∞ X.carrier := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, ComplexCoordinates n) ∞ X.carrier fun e e' he he' => ?_
  have hcomp :=
    (HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, ComplexCoordinates n)) he he').1
  have hcont :
      ContDiffOn ℂ ω (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
    simpa [contDiffGroupoid, contDiffPregroupoid] using hcomp
  have hreal : ContDiffOn ℝ ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source :=
    (hcont.restrict_scalars ℝ).of_le le_top
  simpa using hreal

private lemma deformationEquiv_diffeomorph
    {Step : ClosedComplexManifold.{0} 2 → ClosedComplexManifold.{0} 2 → Prop}
    (hstep : ∀ X Y : ClosedComplexManifold.{0} 2, Step X Y →
      Nonempty (X.carrier ≃ₘ⟮𝓘(ℝ, ComplexCoordinates 2), 𝓘(ℝ, ComplexCoordinates 2)⟯ Y.carrier))
    {X Y : ClosedComplexManifold.{0} 2} (hdef : Relation.EqvGen Step X Y) :
    Nonempty (X.carrier ≃ₘ⟮𝓘(ℝ, ComplexCoordinates 2), 𝓘(ℝ, ComplexCoordinates 2)⟯ Y.carrier) := by
  induction hdef with
  | rel A B h => exact hstep A B h
  | refl A => exact ⟨Diffeomorph.refl _ _ _⟩
  | symm A B _ ih =>
    rcases ih with ⟨d⟩
    exact ⟨d.symm⟩
  | trans A B C _ _ ih1 ih2 =>
    rcases ih1 with ⟨d1⟩
    rcases ih2 with ⟨d2⟩
    exact ⟨d1.trans d2⟩

private lemma smoothStep_refl (X : ClosedComplexManifold.{0} 2) :
    let C2 := ComplexCoordinates 2
    let I2 := 𝓘(ℝ, C2)
    let IE := 𝓘(ℝ, ℝ × C2)
    let IsFib (M : ClosedComplexManifold.{0} 2) (E : Type 0) [TopologicalSpace E]
        [ChartedSpace (ℝ × C2) E] (π : E → ℝ) (t : ℝ) (ι : M.carrier → E) : Prop :=
      Function.Injective ι ∧ Set.range ι = π ⁻¹' {t} ∧ ContMDiff I2 IE ∞ ι ∧
      ∀ x : M.carrier, ∃ φ ∈ IsManifold.maximalAtlas IE ∞ E,
        ∃ ψ ∈ IsManifold.maximalAtlas I2 ∞ M.carrier,
          ι x ∈ φ.source ∧ x ∈ ψ.source ∧ (∀ q ∈ φ.source, (φ q).1 = π q) ∧
          (∀ x' ∈ ψ.source, ι x' ∈ φ.source ∧ (φ (ι x')).2 = ψ x')
    ∃ (E : Type 0) (_ : TopologicalSpace E) (_ : T2Space E) (_ : SecondCountableTopology E)
      (_ : ChartedSpace (ℝ × C2) E) (_ : IsManifold IE ∞ E)
      (π : E → ℝ) (ι₀ : X.carrier → E) (ι₁ : X.carrier → E),
      IsProperMap π ∧
      (∀ p : E, ∃ φ ∈ IsManifold.maximalAtlas IE ∞ E,
        p ∈ φ.source ∧ ∀ q ∈ φ.source, (φ q).1 = π q) ∧
      IsFib X E π 0 ι₀ ∧ IsFib X E π 1 ι₁ := by
  have : IsManifold 𝓘(ℝ, ComplexCoordinates 2) ∞ X.carrier :=
    closedComplexManifold_isManifoldReal X
  let hc : ChartedSpace (ℝ × ComplexCoordinates 2) (ℝ × X.carrier) :=
    prodChartedSpace ℝ ℝ (ComplexCoordinates 2) X.carrier
  have hprod : IsManifold 𝓘(ℝ, ℝ × ComplexCoordinates 2) ∞ (ℝ × X.carrier) := by
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (IsManifold (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ComplexCoordinates 2)) ∞ (ℝ × X.carrier))
  refine ⟨ℝ × X.carrier, inferInstance, inferInstance, inferInstance, hc, hprod,
    Prod.fst, fun x => ((0 : ℝ), x), fun x => ((1 : ℝ), x), isProperMap_fst_of_compactSpace, ?_, ?_, ?_⟩
  · intro p
    refine ⟨hc.chartAt p, ?_, hc.mem_chart_source p, fun q _ => rfl⟩
    rw [modelWithCornersSelf_prod]
    exact IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ComplexCoordinates 2)) p
  · refine ⟨fun x₁ x₂ h => congr_arg Prod.snd h, by ext ⟨t, x⟩; simp [eq_comm], ?_, ?_⟩
    · rw [modelWithCornersSelf_prod]
      exact (contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id
    · intro x
      refine ⟨hc.chartAt ((0 : ℝ), x), ?_,
        chartAt (ComplexCoordinates 2) x,
        IsManifold.chart_mem_maximalAtlas _,
        hc.mem_chart_source ((0 : ℝ), x),
        mem_chart_source _ x,
        fun q _ => rfl,
        fun x' hx' => ⟨⟨trivial, hx'⟩, rfl⟩⟩
      rw [modelWithCornersSelf_prod]
      exact IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ComplexCoordinates 2))
        ((0 : ℝ), x)
  · refine ⟨fun x₁ x₂ h => congr_arg Prod.snd h, by ext ⟨t, x⟩; simp [eq_comm], ?_, ?_⟩
    · rw [modelWithCornersSelf_prod]
      exact (contMDiff_const (c := (1 : ℝ))).prodMk contMDiff_id
    · intro x
      refine ⟨hc.chartAt ((1 : ℝ), x), ?_,
        chartAt (ComplexCoordinates 2) x,
        IsManifold.chart_mem_maximalAtlas _,
        hc.mem_chart_source ((1 : ℝ), x),
        mem_chart_source _ x,
        fun q _ => rfl,
        fun x' hx' => ⟨⟨trivial, hx'⟩, rfl⟩⟩
      rw [modelWithCornersSelf_prod]
      exact IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ComplexCoordinates 2))
        ((1 : ℝ), x)

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_373510_R1.H2 := by
  intro h1 h2 h3 h4 X Y hX hY _hhomeo
  have _hX_refl := smoothStep_refl X
  obtain ⟨X₁, hX₁_hk, hX₁_ell, hX_def1⟩ := h2 X hX
  obtain ⟨X₂, hX₂_hk, ⟨CX, fX, sX, hX₂_ell, hX₂_s, hX₂_fs⟩, hX_def2⟩ := h3 X₁ hX₁_hk hX₁_ell
  obtain ⟨Y₁, hY₁_hk, hY₁_ell, hY_def1⟩ := h2 Y hY
  obtain ⟨Y₂, hY₂_hk, ⟨CY, fY, sY, hY₂_ell, hY₂_s, hY₂_fs⟩, hY_def2⟩ := h3 Y₁ hY₁_hk hY₁_ell
  have hXY₂ := h4 X₂ Y₂ hX₂_hk hY₂_hk
    ⟨CX, fX, sX, hX₂_ell.1, hX₂_ell.2.1, hX₂_ell.2.2.1, hX₂_ell.2.2.2, hX₂_s, hX₂_fs⟩
    ⟨CY, fY, sY, hY₂_ell.1, hY₂_ell.2.1, hY₂_ell.2.2.1, hY₂_ell.2.2.2, hY₂_s, hY₂_fs⟩
  have hXY :=
    Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.trans _ _ _ hX_def1 hX_def2)
      (Relation.EqvGen.trans _ _ _ hXY₂
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ hY_def1 hY_def2)))
  exact deformationEquiv_diffeomorph h1 hXY

end OMA.R_mo_373510_R1_H2_R1
