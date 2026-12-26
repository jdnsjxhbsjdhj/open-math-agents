import OMAReductions.R_mo_141131_R1

-- Credit: @Stewasev

/- Credit: @bigdegenenergy -/

open MeasureTheory Set Filter TopologicalSpace

theorem OMA.solution : OMA.R_mo_141131_R1.H1 := by
  classical
  intro G _ _ X _ _ ν _ _ _ hfin herg
  let := herg
  let := upgradeStandardBorel X
  let B := countableBasis X
  have : Countable B := (countable_countableBasis X).to_subtype
  -- The saturation of a basic open set is a countable union of measurable preimages.
  let S (U : B) : Set X := ⋃ g : G, (fun x : X => g • x) ⁻¹' (U : Set X)
  have hS (U : B) (x : X) : x ∈ S U ↔ ∃ g : G, g • x ∈ (U : Set X) := by
    simp [S]
  have hmeas (U : B) : MeasurableSet (S U) := by
    exact MeasurableSet.iUnion fun g =>
      (isOpen_of_mem_countableBasis U.property).measurableSet.preimage (measurable_const_smul g)
  have hinv (U : B) (g : G) : (fun x : X => g • x) ⁻¹' S U = S U := by
    ext x
    change g • x ∈ S U ↔ x ∈ S U
    rw [hS, hS]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k * g, by simpa only [mul_smul] using hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k * g⁻¹, by simpa only [mul_smul, inv_smul_smul] using hk⟩
  have hc (U : B) : ∃ p : Prop, ∀ᵐ x ∂ν, (x ∈ S U) = p := by
    have h := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := G) (μ := ν)
      (hmeas U) (fun g => (hinv U g).eventuallyEq)
    exact h.eventuallyEq_const
  choose p hp using hc
  have hall : ∀ᵐ x ∂ν, ∀ U : B, (x ∈ S U) = p U := ae_all_iff.mpr hp
  obtain ⟨x, hxfin, hx⟩ := (hfin.and hall).exists
  refine ⟨x, hall.mono fun y hy => ?_⟩
  by_contra hyx
  have hclosed : IsClosed (MulAction.orbit G x) := hxfin.isClosed
  obtain ⟨U, hUB, hyU, hU⟩ :=
    (isBasis_countableBasis X).exists_subset_of_mem_open
      (show y ∈ (MulAction.orbit G x)ᶜ from hyx) hclosed.isOpen_compl
  let V : B := ⟨U, hUB⟩
  have hyS : y ∈ S V := (hS V y).mpr ⟨1, by simpa only [one_smul] using hyU⟩
  have hxS : x ∈ S V := Eq.mpr ((hx V).trans (hy V).symm) hyS
  obtain ⟨g, hg⟩ := (hS V x).mp hxS
  exact hU hg (MulAction.mem_orbit x g)
