import OMAReductions.R_mo_454499_R2_H2_R1
import Mathlib

section

open Set TopologicalSpace

theorem OMA.solution : OMA.R_mo_454499_R2_H2_R1.H1 := by
  intro X _ _ _ U ho hm hcov _ _ hloc
  choose V hVopen hVx hVsep using hloc
  have href : ∀ n, ∃ w : U n → Set (U n), (∀ x, IsOpen (w x)) ∧ (⋃ x, w x) = univ ∧
      LocallyFinite w ∧ ∀ x, w x ⊆ Subtype.val ⁻¹' V x := fun n =>
    letI := metrizableSpaceMetric (U n)
    precise_refinement (fun x : U n => Subtype.val ⁻¹' V x)
      (fun x => (hVopen x).preimage continuous_subtype_val) (iUnion_eq_univ_iff.2 fun y => ⟨y, hVx y⟩)
  choose w hw_open hw_cov hw_lf hw_sub using href
  let I := Σ n : ℕ, U n
  let W (p : I) := Subtype.val '' w p.1 p.2
  have hW_open (p : I) : IsOpen (W p) := (ho p.1).isOpenMap_subtype_val _ (hw_open p.1 p.2)
  have hW_sc (p : I) : SecondCountableTopology (W p) := by
    have := (Topology.IsOpenEmbedding.inclusion (image_subset_iff.2 (hw_sub p.1 p.2) : W p ⊆ V p.2)
      ((hW_open p).preimage continuous_subtype_val)).separableSpace
    have := (Topology.IsEmbedding.inclusion (Subtype.coe_image_subset _ _ : W p ⊆ U p.1)).metrizableSpace
    let := metrizableSpaceMetric (W p)
    exact UniformSpace.secondCountable_of_separable (W p)
  have hpt_cnt (x : X) : {p : I | x ∈ W p}.Countable := by
    refine (countable_iUnion fun n => ?_).mono (fun ⟨n, y⟩ h => mem_iUnion.2 ⟨n, y, h, rfl⟩ :
      {p : I | x ∈ W p} ⊆ ⋃ n, Sigma.mk n '' {y : U n | x ∈ W ⟨n, y⟩})
    refine .image (.mono ?_ (((countable_singleton x).preimage Subtype.val_injective).biUnion
      fun z _ => ((hw_lf n).point_finite z).countable)) _
    rintro y ⟨z, hz, h⟩
    exact mem_biUnion h hz
  let Rel (p q : I) := (W p ∩ W q).Nonempty
  have hnbr_cnt (p : I) : {q | Rel p q}.Countable := by
    obtain ⟨D, hDcnt, hDdense⟩ := exists_countable_dense (W p)
    refine (hDcnt.biUnion fun d _ => hpt_cnt d).mono ?_
    rintro q ⟨x, hxp, hxq⟩
    obtain ⟨d, hdq, hdD⟩ := hDdense.inter_open_nonempty _
      ((hW_open q).preimage continuous_subtype_val) ⟨⟨x, hxp⟩, hxq⟩
    exact mem_biUnion hdD hdq
  have hclass_cnt (p : I) : {q | Relation.EqvGen Rel q p}.Countable := by
    let step (S : Set I) := ⋃ a ∈ S, {b | Rel a b}
    have hclosed : ∀ {a b}, Rel a b → a ∈ ⋃ k, step^[k] {p} → b ∈ ⋃ k, step^[k] {p} :=
      fun h ha =>
        let ⟨k, hk⟩ := mem_iUnion.1 ha
        mem_iUnion.2 ⟨k + 1, by rw [Function.iterate_succ_apply']; exact mem_biUnion hk h⟩
    refine (countable_iUnion fun k => ?_).mono fun q hq =>
      (congrArg (Quot.lift (· ∈ ⋃ k, step^[k] {p}) fun a b (h : Rel a b) =>
        propext ⟨hclosed h, hclosed (let ⟨z, h1, h2⟩ := h; ⟨z, h2, h1⟩)⟩)
        (Quot.eqvGen_sound hq)).mpr (mem_iUnion.2 ⟨0, rfl⟩)
    induction k with
    | zero => exact countable_singleton p
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.biUnion fun a _ => hnbr_cnt a
  let setoidI := Relation.EqvGen.setoid Rel
  let C (c : Quotient setoidI) := ⋃ p : {p // Quotient.mk setoidI p = c}, W p.1
  have hC_uniq (x : X) : ∃! c, x ∈ C c := by
    obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.1 hcov x
    obtain ⟨y, hy⟩ := iUnion_eq_univ_iff.1 (hw_cov n) ⟨x, hn⟩
    obtain ⟨p, hp⟩ : ∃ p : I, x ∈ W p := ⟨⟨n, y⟩, _, hy, rfl⟩
    refine ⟨Quotient.mk setoidI p, mem_iUnion.2 ⟨⟨p, rfl⟩, hp⟩, fun c hc => ?_⟩
    obtain ⟨⟨q, rfl⟩, hq⟩ := mem_iUnion.1 hc
    exact Quotient.sound (Relation.EqvGen.rel q p ⟨x, hq, hp⟩)
  have hC_met (c) : MetrizableSpace (C c) := by
    let S : Set I := {p | Quotient.mk setoidI p = c}
    have : Countable S := Set.Countable.to_subtype ((hclass_cnt c.out).mono fun _ hp =>
      Quotient.exact (Eq.trans hp c.out_eq.symm))
    let cov (p : S) : Set (C c) := Subtype.val ⁻¹' W p.1
    have (p : S) : SecondCountableTopology (cov p) :=
      ((Topology.IsEmbedding.subtypeVal.comp .subtypeVal).codRestrict (W p.1)
        fun z : cov p => z.2).secondCountableTopology
    have := secondCountableTopology_of_countable_cover
      (fun p => (hW_open p.1).preimage continuous_subtype_val : ∀ p, IsOpen (cov p))
      (iUnion_eq_univ_iff.2 fun x => (mem_iUnion.1 x.2 :))
    exact metrizableSpace_of_t3_secondCountable _
  have e := (Set.sigmaEquiv C hC_uniq).toHomeomorphOfContinuousOpen
    (continuous_sigma fun _ => continuous_subtype_val)
    (isOpenMap_sigma.2 fun c => (isOpen_iUnion fun p => hW_open p.1 : IsOpen (C c)).isOpenMap_subtype_val)
  letI := fun c => metrizableSpaceMetric (C c)
  letI : MetricSpace (Σ c, C c) := Metric.Sigma.metricSpace
  exact e.symm.isEmbedding.metrizableSpace

end
