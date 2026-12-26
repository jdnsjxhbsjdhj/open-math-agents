import OMAStatements.S_mo_309388
import Mathlib

section
open scoped Manifold ContDiff Topology
open Bundle Filter Set

theorem OMA.solution : type_of% @OMA.S_mo_309388.main := by
  intro n V _ _ _ _ _
  classical
  have : IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ V := by
    apply isManifold_of_contDiffOn
    intro e e' he he'
    have h1 := ((contDiffGroupoid ⊤ 𝓘(ℂ, Fin n → ℂ)).compatible he he').1
    simp only [contDiffPregroupoid] at h1
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ] at h1 ⊢
    exact (h1.restrict_scalars ℝ).of_le le_top
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ, Fin n → ℂ) V
  have hfin := ρ.locallyFinite.finite_nonempty_of_compact
  let w := fun (x : V) (q : TangentBundle 𝓘(ℂ, Fin n → ℂ) V) =>
    (trivializationAt (Fin n → ℂ) (TangentSpace 𝓘(ℂ, Fin n → ℂ)) x q).2
  -- the chart coordinates of a tangent vector are real-smooth
  have wR : ∀ x (q : TangentBundle 𝓘(ℂ, Fin n → ℂ) V), q.proj ∈ (chartAt (Fin n → ℂ) x).source →
      ContMDiffAt (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞ (w x) q := fun x q hq => by
    have h := ((Trivialization.contMDiffOn (IB := 𝓘(ℂ, Fin n → ℂ)) (n := ∞)
      (trivializationAt (Fin n → ℂ) (TangentSpace 𝓘(ℂ, Fin n → ℂ)) x)).contMDiffAt
      ((trivializationAt (Fin n → ℂ) (TangentSpace 𝓘(ℂ, Fin n → ℂ)) x).open_source.mem_nhds
        ((Trivialization.mem_source _).2 hq))).snd
    rw [contMDiffAt_iff] at h ⊢
    simp only [ModelWithCorners.range_eq_univ] at h ⊢
    exact ⟨h.1, h.2.restrict_scalars ℝ⟩
  let st := fun x (q : TangentBundle 𝓘(ℂ, Fin n → ℂ) V) z =>
    if q.proj ∈ tsupport (ρ x) then
      (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm (extChartAt 𝓘(ℂ, Fin n → ℂ) x z + ρ x q.proj • w x q)
    else z
  let F := fun L q => List.foldr (st · q) q.proj L
  have key : ∀ (y : V) L,
      (∀ᶠ q in 𝓝 ⟨y, 0⟩,
        ContMDiffAt (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞ (F L) q) ∧
      (∀ᶠ v in 𝓝 0, ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
        (fun v : Fin n → ℂ => F L ⟨y, v⟩) v) ∧
      (∀ a, y ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) a).source →
        HasFDerivAt (fun v : Fin n → ℂ => extChartAt 𝓘(ℂ, Fin n → ℂ) a (F L ⟨y, v⟩))
          ((L.map fun x => ρ x y).sum • tangentCoordChange 𝓘(ℂ, Fin n → ℂ) y a y) 0) ∧
      F L ⟨y, 0⟩ = y := by
    intro y L
    induction L with
    | nil =>
      exact ⟨.of_forall fun _ => contMDiffAt_proj _, .of_forall fun _ => contMDiffAt_const,
        fun a _ => (hasFDerivAt_const (extChartAt 𝓘(ℂ, Fin n → ℂ) a y) 0).congr_fderiv (by simp),
        rfl⟩
    | cons x L ih =>
      obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
      have hpc : ContinuousAt TotalSpace.proj (⟨y, 0⟩ : TangentBundle 𝓘(ℂ, Fin n → ℂ) V) :=
        (FiberBundle.continuous_proj _ _).continuousAt
      by_cases hy : y ∈ tsupport (ρ x)
      · have hys : y ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).source := by
          rw [extChartAt_source]; exact hρ x hy
        let P := tangentCoordChange 𝓘(ℂ, Fin n → ℂ) y x y
        let A := fun q : TangentBundle 𝓘(ℂ, Fin n → ℂ) V =>
          extChartAt 𝓘(ℂ, Fin n → ℂ) x (F L q) + ρ x q.proj • w x q
        have hA0 : A ⟨y, 0⟩ = extChartAt 𝓘(ℂ, Fin n → ℂ) x y := by
          simp [A, ih3, show w x ⟨y, 0⟩ = 0 from map_zero P]
        have hs := extChartAt_source_mem_nhds' (ih3 ▸ hys)
        have ht := extChartAt_target_mem_nhds' (hA0 ▸ (extChartAt _ x).map_source hys)
        have e2 := ih0.self_of_nhds.continuousAt.eventually_mem hs
        have hA : ∀ᶠ q in 𝓝 ⟨y, 0⟩,
            ContMDiffAt (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞ A q := by
          filter_upwards [ih0, e2, hpc.eventually_mem (extChartAt_source_mem_nhds' hys)]
            with q q1 q2 q3
          rw [extChartAt_source] at q2 q3
          exact ((contMDiffAt_extChartAt' q2).comp q q1).add
            (((ρ x).contMDiff.contMDiffAt.comp q (contMDiffAt_proj _)).smul (wR x q q3))
        have hB : ∀ᶠ v in 𝓝 0, ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
            (fun v : Fin n → ℂ => A ⟨y, v⟩) v := by
          filter_upwards [ih1, ih1.self_of_nhds.continuousAt.eventually_mem hs] with v q1 q2
          rw [extChartAt_source] at q2
          exact ((contMDiffAt_extChartAt' q2).comp v q1).add
            (ρ x y • P).contDiff.contMDiff.contMDiffAt
        have eg : F (x :: L) =ᶠ[𝓝 ⟨y, 0⟩] fun q => (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm (A q) := by
          filter_upwards [e2] with q q2
          show st x q (F L q) = _
          by_cases h : q.proj ∈ tsupport (ρ x)
          · exact if_pos h
          · rw [extChartAt_source] at q2
            simp [st, A, h, image_eq_zero_of_notMem_tsupport h, (chartAt _ x).left_inv q2]
        have eB : ∀ v : Fin n → ℂ,
            F (x :: L) ⟨y, v⟩ = (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm (A ⟨y, v⟩) := fun v => if_pos hy
        refine ⟨?_, ?_, fun a ha => ?_, (if_pos hy).trans ((congrArg
          (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm hA0).trans ((extChartAt _ x).left_inv hys))⟩
        · filter_upwards [hA, hA.self_of_nhds.continuousAt.eventually_mem ht,
            eg.eventuallyEq_nhds] with q q1 q3 q5
          exact (((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin n → ℂ)) x).contMDiffAt
            (extChartAt_target_mem_nhds' q3)).comp q q1).congr_of_eventuallyEq q5
        · simp only [eB]
          filter_upwards [hB, hB.self_of_nhds.continuousAt.eventually_mem ht] with v q1 q3
          exact ((contMDiffOn_extChartAt_symm x).contMDiffAt (extChartAt_target_mem_nhds' q3)).comp v q1
        · simp only [eB]
          exact ((hasFDerivWithinAt_tangentCoordChange ⟨hys, ha⟩).comp_hasFDerivAt_of_eq
            (0 : Fin n → ℂ) ((ih2 x hys).add (ρ x y • P).hasFDerivAt) (by simp)
              hA0.symm).congr_fderiv (by
              ext1 u
              simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
                ContinuousLinearMap.smul_apply, map_add, ContinuousLinearMap.map_smul_of_tower,
                List.map_cons, List.sum_cons, add_smul, P,
                tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hys⟩, ha⟩]
              exact add_comm _ _)
      · have eB : ∀ v : Fin n → ℂ, F (x :: L) ⟨y, v⟩ = F L ⟨y, v⟩ := fun v => if_neg hy
        refine ⟨?_, by simpa only [eB] using ih1, by
          simpa only [eB, List.map_cons, List.sum_cons, image_eq_zero_of_notMem_tsupport hy,
            zero_add] using ih2, (if_neg hy).trans ih3⟩
        filter_upwards [ih0,
          (hpc.eventually_mem ((isClosed_tsupport _).compl_mem_nhds hy)).eventually_nhds]
          with q q1 q2
        exact q1.congr_of_eventuallyEq (q2.mono fun _ h => if_neg h)
  let l := hfin.toFinset.toList
  have hU := fun y => interior_mem_nhds.2 (key y l).1
  refine ⟨_, F l, isOpen_interior, fun y => mem_of_mem_nhds (hU y),
    fun q hq => (interior_subset hq).contMDiffWithinAt, fun y => (key y l).2.2.2, fun y => ?_⟩
  obtain ⟨W, hW, hWo, hW0⟩ := eventually_nhds_iff.1 ((key y l).2.1.and
    ((FiberBundle.continuous_totalSpaceMk (Fin n → ℂ) (TangentSpace 𝓘(ℂ, Fin n → ℂ))
      y).continuousAt.eventually_mem (hU y)))
  refine ⟨W, hWo, hW0, fun v hv => (hW v hv).2, fun v hv => (hW v hv).1.contMDiffWithinAt,
    ((key y l).2.2.1 y (mem_extChartAt_source y)).fderiv.trans ?_⟩
  rw [Finset.sum_map_toList, ← finsum_eq_sum_of_support_subset (fun x => ρ x y)
    fun i hi => hfin.mem_toFinset.2 ⟨y, hi⟩, ρ.sum_eq_one (mem_univ y), one_smul]
  ext1 u
  exact tangentCoordChange_self (mem_extChartAt_source y)

end
