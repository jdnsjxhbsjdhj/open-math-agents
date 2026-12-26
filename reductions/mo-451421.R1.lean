import OMAStatements.S_mo_451421
import Mathlib.Topology.MetricSpace.Isometry

namespace OMA.R_mo_451421_R1

open OMA.S_mo_451421 Set
open scoped NNReal

/-- The local problem for metrics on the fixed carrier of a copy of the round sphere.
The two continuity assumptions express compatibility of the new metric. -/
def H1 : Prop := ∀ d : MetricSpace (PLift FourSphere), letI := d
  Continuous (Equiv.plift : PLift FourSphere ≃ FourSphere) →
  Continuous (Equiv.plift : PLift FourSphere ≃ FourSphere).symm →
  HasLipschitzCharts (PLift FourSphere) →
  ∃ e : PLift FourSphere ≃ₜ FourSphere,
    LocallyLipschitz e ∧ LocallyLipschitz e.symm

/-- Local Lipschitz bounds for a homeomorphism and its inverse become global on compact spaces. -/
def H2 : Prop := ∀ (X : Type 1) (Y : Type) [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    [CompactSpace Y] (e : X ≃ₜ Y),
  LocallyLipschitz e → LocallyLipschitz e.symm → IsBiLipschitz e

/-- An isometric change of the domain preserves the existence of bi-Lipschitz charts. -/
theorem charts_of_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y] (e : Y ≃ᵢ X)
    (h : HasLipschitzCharts X) : HasLipschitzCharts Y := by
  intro y
  obtain ⟨U, V, hU, hy, hV, c, ⟨⟨K, hLip⟩, ⟨L, hAnti⟩⟩⟩ := h (e y)
  let r : (e ⁻¹' U) ≃ᵢ U :=
    { toFun := fun x => ⟨e x, x.property⟩
      invFun := fun x => ⟨e.symm x, by simpa using x.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val)
      isometry_toFun := fun x z => e.isometry_toFun x.val z.val }
  refine ⟨e ⁻¹' U, V, hU.preimage e.continuous, hy, hV, r.toEquiv.trans c, ?_⟩
  exact ⟨⟨K * 1, hLip.comp r.isometry_toFun.lipschitz⟩,
    ⟨1 * L, hAnti.comp r.isometry_toFun.antilipschitz⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_451421.main := by
  intro onCopy global X _ hX hCharts
  obtain ⟨initial⟩ := hX
  let base : PLift FourSphere ≃ FourSphere := Equiv.plift
  let equivalence : PLift FourSphere ≃ X := base.trans initial.symm.toEquiv
  let d : MetricSpace (PLift FourSphere) := MetricSpace.induced equivalence
    equivalence.injective inferInstance
  letI : MetricSpace (PLift FourSphere) := d
  let isom : PLift FourSphere ≃ᵢ X := ⟨equivalence, fun _ _ => rfl⟩
  have hDown : Continuous base := by
    apply (initial.continuous.comp isom.continuous).congr
    intro x
    exact initial.apply_symm_apply (base x)
  have hUp : Continuous base.symm := by
    apply (isom.symm.continuous.comp initial.symm.continuous).congr
    intro x
    exact congrArg base.symm (initial.apply_symm_apply x)
  obtain ⟨e, he, heInv⟩ := onCopy d hDown hUp (charts_of_isometry isom hCharts)
  letI : CompactSpace FourSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI : CompactSpace (PLift FourSphere) := e.symm.surjective.compactSpace e.symm.continuous
  obtain ⟨⟨K, hl⟩, ⟨L, ha⟩⟩ := global (PLift FourSphere) FourSphere e he heInv
  let result := isom.symm.toHomeomorph.trans e
  refine ⟨result, ⟨K * 1, hl.comp isom.symm.isometry_toFun.lipschitz⟩, ?_⟩
  exact ⟨1 * L, ha.comp isom.symm.isometry_toFun.antilipschitz⟩

end OMA.R_mo_451421_R1
