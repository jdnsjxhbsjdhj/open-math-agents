import OMAReductions.R_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere_R1

open OMA.S_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere
open scoped ContDiff

namespace OMA.DiffeoCompH2

/-- Pointwise composition `a ∘ b` of two relative diffeomorphisms. -/
noncomputable def compD (a b : RelativeDiffeomorphism) : RelativeDiffeomorphism where
  equiv := b.equiv.trans a.equiv
  smooth := by
    rw [Equiv.coe_trans]
    exact a.smooth.comp b.smooth
  smoothInverse := by
    have h : ⇑(b.equiv.trans a.equiv).symm = ⇑b.equiv.symm ∘ ⇑a.equiv.symm :=
      funext fun x => Equiv.symm_trans_apply _ _ x
    rw [h]
    exact b.smoothInverse.comp a.smoothInverse
  fixesCollar := by
    obtain ⟨r₁, h₁, h₁', ha⟩ := a.fixesCollar
    obtain ⟨r₂, h₂, h₂', hb⟩ := b.fixesCollar
    refine ⟨max r₁ r₂, lt_max_of_lt_left h₁, max_lt h₁' h₂', fun x hx => ?_⟩
    rw [Equiv.trans_apply, hb x (le_trans (le_max_right _ _) hx),
      ha x (le_trans (le_max_left _ _) hx)]

/-- A relative diffeomorphism maps the closed unit ball into itself. -/
lemma mapsBall (b : RelativeDiffeomorphism) (y : Space) (hy : ‖y‖ ≤ 1) :
    ‖b.equiv y‖ ≤ 1 := by
  obtain ⟨r, _, hr1, hb⟩ := b.fixesCollar
  by_contra h
  push Not at h
  have h2 : b.equiv (b.equiv y) = b.equiv y := hb _ (by linarith)
  have h3 := b.equiv.injective h2
  rw [h3] at h
  linarith

lemma cont0 {X : Type} [TopologicalSpace X] {F : X → RelativeDiffeomorphism}
    (h : IsContinuousFamily F) :
    Continuous (fun p : X × Disk => (F p.1).equiv (p.2 : Space)) := by
  have := (continuous_eval_const (fun _ : Fin 0 => (0 : Space))).comp (h 0)
  refine this.congr fun p => ?_
  simp [iteratedFDeriv_zero_apply]

theorem main : OMA.R_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere_R1.H2 := by
  intro p q hp hq
  refine ⟨fun st => compD (p st.1) (q st.2), ?_, fun s t x => rfl⟩
  intro k
  have hi : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have key : ∀ z : (Interval × Interval) × Disk,
      iteratedFDeriv ℝ k ((compD (p z.1.1) (q z.1.2)).equiv : Space → Space) (z.2 : Space) =
        ∑ c : OrderedFinpartition k, c.compAlongOrderedFinpartitionL ℝ Space Space Space
          (iteratedFDeriv ℝ c.length ((p z.1.1).equiv : Space → Space)
            ((q z.1.2).equiv (z.2 : Space)))
          (fun i => iteratedFDeriv ℝ (c.partSize i) ((q z.1.2).equiv : Space → Space)
            (z.2 : Space)) := by
    intro z
    change iteratedFDeriv ℝ k (((p z.1.1).equiv : Space → Space) ∘
      ((q z.1.2).equiv : Space → Space)) _ = _
    rw [iteratedFDeriv_comp (p z.1.1).smooth.contDiffAt (q z.1.2).smooth.contDiffAt hi]
    rfl
  refine Continuous.congr ?_ (fun z => (key z).symm)
  refine continuous_finsetSum _ (fun c _ => ?_)
  let B := c.compAlongOrderedFinpartitionL ℝ Space Space Space
  have hball : ∀ z : (Interval × Interval) × Disk,
      (q z.1.2).equiv (z.2 : Space) ∈ Metric.closedBall (0 : Space) 1 := by
    intro z
    rw [mem_closedBall_zero_iff]
    exact mapsBall _ _ (mem_closedBall_zero_iff.mp z.2.2)
  have hq0 : Continuous (fun z : (Interval × Interval) × Disk => (q z.1.2).equiv (z.2 : Space)) :=
    (cont0 hq).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hmaps : Continuous (fun z : (Interval × Interval) × Disk =>
      ((z.1.1 : Interval), (⟨(q z.1.2).equiv (z.2 : Space), hball z⟩ : Disk))) :=
    (continuous_fst.comp continuous_fst).prodMk (hq0.subtype_mk _)
  refine B.continuous_uncurry_of_multilinear.comp (Continuous.prodMk ?_ ?_)
  · exact (hp c.length).comp hmaps
  · refine continuous_pi fun i => ?_
    exact (hq (c.partSize i)).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)

end OMA.DiffeoCompH2

theorem OMA.solution : OMA.R_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere_R1.H2 :=
  OMA.DiffeoCompH2.main
