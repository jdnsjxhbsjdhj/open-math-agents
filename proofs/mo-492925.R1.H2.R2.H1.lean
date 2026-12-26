import OMAReductions.R_mo_492925_R1_H2_R2

-- Credit: @longvvy

/-!
# Countable Compact Shrinking Inside Atlas Charts (`mo-492925.R1.H2.R2.H1`)

Proves that every open atlas covering a second-countable nonempty space `M` admits a
countable family of compact subsets `K i ⊆ (e i).source` (`e i ∈ A`) whose interiors
cover `M`, via local closed Euclidean balls pulled back through chart inverses and
Lindelöf extraction (`TopologicalSpace.isOpen_iUnion_countable`).
-/

open Set TopologicalSpace

theorem OMA.solution : OMA.R_mo_492925_R1_H2_R2.H1 := by
  intro n M _ _ _ _ A hcov
  have hlocal : ∀ x : M, ∃ e ∈ A, ∃ K : Set M,
      IsCompact K ∧ K ⊆ e.source ∧ x ∈ interior K := by
    intro x
    obtain ⟨e, heA, hx⟩ := mem_iUnion₂.mp (hcov.symm ▸ mem_univ x)
    have htarget : e x ∈ e.target := e.map_source hx
    obtain ⟨R, hRpos, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x) htarget
    let r : ℝ := R / 2
    have hrpos : 0 < r := half_pos hRpos
    have hcb : Metric.closedBall (e x) r ⊆ e.target :=
      (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hball
    let K : Set M := e.symm '' Metric.closedBall (e x) r
    have hK_comp : IsCompact K :=
      (isCompact_closedBall (e x) r).image_of_continuousOn
        (e.continuousOn_invFun.mono hcb)
    have hK_sub : K ⊆ e.source := by
      rintro y ⟨z, hz, rfl⟩
      exact e.map_target (hcb hz)
    let U : Set M := e.source ∩ e ⁻¹' Metric.ball (e x) r
    have hU_open : IsOpen U :=
      e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hU_sub : U ⊆ K := by
      rintro y ⟨hy_src, hy_ball⟩
      exact ⟨e y, Metric.ball_subset_closedBall hy_ball, e.left_inv hy_src⟩
    have hxU : x ∈ U := ⟨hx, Metric.mem_ball_self hrpos⟩
    exact ⟨e, heA, K, hK_comp, hK_sub, mem_interior.mpr ⟨U, hU_sub, hU_open, hxU⟩⟩
  choose e heA K hK_comp hK_sub hx_int using hlocal
  obtain ⟨s, hs_count, hs_cov⟩ :=
    isOpen_iUnion_countable (fun x : M => interior (K x)) (fun _ => isOpen_interior)
  have hs_univ : (⋃ x ∈ s, interior (K x)) = univ := by
    rw [hs_cov]
    ext y
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨y, hx_int y⟩
  have hs_ne : s.Nonempty := by
    obtain ⟨y⟩ := ‹Nonempty M›
    have hy : y ∈ ⋃ x ∈ s, interior (K x) := hs_univ.symm ▸ mem_univ y
    obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp hy
    exact ⟨x, hx⟩
  obtain ⟨f, hf⟩ := hs_count.exists_eq_range hs_ne
  refine ⟨fun i => e (f i), fun i => K (f i),
    fun i => ⟨heA (f i), hK_comp (f i), hK_sub (f i)⟩, ?_⟩
  intro y
  have hy : y ∈ ⋃ x ∈ s, interior (K x) := hs_univ.symm ▸ mem_univ y
  obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.mp hy
  rw [hf] at hxs
  obtain ⟨i, rfl⟩ := hxs
  exact ⟨i, hyx⟩
