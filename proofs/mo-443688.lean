import OMAStatements.S_mo_443688

open OMA.S_mo_443688 Metric

namespace Work443688

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem le_one (θ : Hem E) : θ.1.1 ∈ closedBall (0 : E) 1 := by
  obtain ⟨⟨v, t⟩, h, _⟩ := θ
  apply mem_closedBall_zero_iff.2
  change ‖v‖ ^ 2 + t ^ 2 = 1 at h
  change ‖v‖ ≤ 1
  nlinarith [norm_nonneg v, sq_nonneg t]

noncomputable def disk : Hem E ≃ₜ closedBall (0 : E) 1 where
  toFun θ := ⟨θ.1.1, le_one θ⟩
  invFun v := ⟨(v.1, Real.sqrt (1 - ‖v.1‖ ^ 2)), by
    have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.1 v.2
    have h0 : 0 ≤ 1 - ‖v.1‖ ^ 2 := by nlinarith [norm_nonneg v.1]
    refine ⟨?_, Real.sqrt_nonneg _⟩
    change ‖v.1‖ ^ 2 + Real.sqrt (1 - ‖v.1‖ ^ 2) ^ 2 = 1
    rw [Real.sq_sqrt h0]; ring⟩
  left_inv θ := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change Real.sqrt (1 - ‖θ.1.1‖ ^ 2) = θ.1.2
    rw [show 1 - ‖θ.1.1‖ ^ 2 = θ.1.2 ^ 2 by linarith [θ.2.1], Real.sqrt_sq θ.2.2]
  right_inv v := rfl
  continuous_toFun :=
    (continuous_fst.comp (continuous_subtype_val (p := fun p : E × ℝ =>
      ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 ∧ 0 ≤ p.2))).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

noncomputable def nrm (q : E × ℝ) : ℝ := Real.sqrt (‖q.1‖ ^ 2 + q.2 ^ 2)

theorem nrm_pos {q : E × ℝ} (hq : q ≠ 0) : 0 < nrm q := by
  apply Real.sqrt_pos.2
  by_cases h : q.1 = 0
  · have h2 : q.2 ≠ 0 := fun h2 => hq (Prod.ext h h2)
    have := sq_pos_of_ne_zero h2
    positivity
  · have := sq_pos_of_pos (norm_pos_iff.2 h)
    positivity

theorem nrm_smul (θ : Hem E) {r : ℝ} (hr : 0 ≤ r) : nrm (r • θ.1) = r := by
  have : ‖(r • θ.1).1‖ ^ 2 + (r • θ.1).2 ^ 2 = r ^ 2 := by
    rw [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hr, smul_eq_mul]
    linear_combination r ^ 2 * θ.2.1
  rw [nrm, this, Real.sqrt_sq hr]

theorem unit_mem (q : E × ℝ) (hq : q ≠ 0) (h2 : 0 ≤ q.2) :
    ‖((nrm q)⁻¹ • q).1‖ ^ 2 + ((nrm q)⁻¹ • q).2 ^ 2 = 1 ∧ 0 ≤ ((nrm q)⁻¹ • q).2 := by
  have hn := nrm_pos hq
  have hs : nrm q ^ 2 = ‖q.1‖ ^ 2 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_⟩
  · rw [Prod.smul_fst, Prod.smul_snd, norm_smul, norm_inv, Real.norm_of_nonneg hn.le,
      smul_eq_mul, mul_pow, mul_pow, ← mul_add, ← hs, ← mul_pow,
      inv_mul_cancel₀ hn.ne', one_pow]
  · rw [Prod.smul_snd, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hn.le) h2

theorem fibre (θ : Hem E) (r : ℝ) : r • θ.1 = 0 ↔ r = 0 := by
  constructor
  · intro h
    rcases smul_eq_zero.1 h with h | h
    · exact h
    · have h1 := θ.2.1
      rw [h] at h1
      simp at h1
  · rintro rfl
    exact zero_smul _ _

theorem onto (q : E × ℝ) (h2 : 0 ≤ q.2) : ∃ (θ : Hem E) (r : ℝ), 0 ≤ r ∧ r • θ.1 = q := by
  by_cases hq : q = 0
  · refine ⟨⟨(0, 1), by simp⟩, 0, le_rfl, ?_⟩
    rw [hq]; exact zero_smul _ _
  · refine ⟨⟨(nrm q)⁻¹ • q, unit_mem q hq h2⟩, nrm q, (nrm_pos hq).le, ?_⟩
    exact smul_inv_smul₀ (nrm_pos hq).ne' q

noncomputable def polar : (Hem E × Set.Ioi (0 : ℝ)) ≃ₜ {q : E × ℝ // 0 ≤ q.2 ∧ q ≠ 0} where
  toFun x := ⟨(x.2 : ℝ) • x.1.1, by
    have h2 : (0 : ℝ) < x.2 := x.2.2
    exact ⟨mul_nonneg h2.le x.1.2.2, fun h => h2.ne' ((fibre x.1 _).1 h)⟩⟩
  invFun q := (⟨(nrm q.1)⁻¹ • q.1, unit_mem q.1 q.2.2 q.2.1⟩, ⟨nrm q.1, nrm_pos q.2.2⟩)
  left_inv x := by
    have h2 : (0 : ℝ) < x.2 := x.2.2
    have hn : nrm ((x.2 : ℝ) • x.1.1) = x.2 := nrm_smul x.1 h2.le
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext hn)
    change (nrm ((x.2 : ℝ) • x.1.1))⁻¹ • ((x.2 : ℝ) • x.1.1) = x.1.1
    rw [hn, inv_smul_smul₀ h2.ne']
  right_inv q := Subtype.ext (smul_inv_smul₀ (nrm_pos q.2.2).ne' q.1)
  continuous_toFun := by
    have hv : Continuous (fun θ : Hem E => θ.1) := continuous_subtype_val
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_snd).smul (hv.comp continuous_fst)
  continuous_invFun := by
    have hn : Continuous (fun q : {q : E × ℝ // 0 ≤ q.2 ∧ q ≠ 0} => nrm q.1) := by
      unfold nrm; fun_prop
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (hn.subtype_mk _)
    exact (hn.inv₀ (fun q => (nrm_pos q.2.2).ne')).smul continuous_subtype_val

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]

theorem norm_collar (u : sphere (0 : V) 1) (s : Set.Ico (0 : ℝ) 1) :
    ‖(1 - (s : ℝ)) • (u : V)‖ = 1 - (s : ℝ) := by
  have hu : ‖(u : V)‖ = 1 := by simp
  rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith [s.2.2])]

noncomputable def collar : (sphere (0 : V) 1 × closedBall (0 : W) 1 × Set.Ico (0 : ℝ) 1) ≃ₜ
    ({x : V // ‖x‖ ≤ 1 ∧ x ≠ 0} × closedBall (0 : W) 1) where
  toFun y := (⟨(1 - (y.2.2 : ℝ)) • (y.1 : V), by
    have h := norm_collar y.1 y.2.2
    refine ⟨by rw [h]; linarith [y.2.2.2.1], fun h0 => ?_⟩
    rw [h0, norm_zero] at h
    linarith [y.2.2.2.2]⟩, y.2.1)
  invFun z := (⟨‖z.1.1‖⁻¹ • z.1.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 z.1.2.2)]⟩, z.2,
    ⟨1 - ‖z.1.1‖, by
      have := norm_pos_iff.2 z.1.2.2
      exact ⟨by linarith [z.1.2.1], by linarith⟩⟩)
  left_inv y := by
    obtain ⟨u, w, s⟩ := y
    have h := norm_collar u s
    have h1 : 1 - (s : ℝ) ≠ 0 := by linarith [s.2.2]
    refine Prod.ext (Subtype.ext ?_) (Prod.ext rfl (Subtype.ext ?_))
    · change ‖(1 - (s : ℝ)) • (u : V)‖⁻¹ • (1 - (s : ℝ)) • (u : V) = u
      rw [h, inv_smul_smul₀ h1]
    · change 1 - ‖(1 - (s : ℝ)) • (u : V)‖ = s
      rw [h]; ring
  right_inv z := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change (1 - (1 - ‖z.1.1‖)) • (‖z.1.1‖⁻¹ • z.1.1) = z.1.1
    rw [sub_sub_cancel, smul_inv_smul₀ (norm_ne_zero_iff.2 z.1.2.2)]
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
    fun_prop
  continuous_invFun := by
    have hn : Continuous (fun z : {x : V // ‖x‖ ≤ 1 ∧ x ≠ 0} × closedBall (0 : W) 1 =>
        ‖z.1.1‖) := by fun_prop
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.prodMk continuous_snd
      (Continuous.subtype_mk (continuous_const.sub hn) _))
    exact (hn.inv₀ (fun z => norm_ne_zero_iff.2 z.1.2.2)).smul (by fun_prop)

end Work443688

theorem OMA.solution : type_of% @OMA.S_mo_443688.main := by
  refine ⟨fun E _ _ => ⟨⟨Work443688.disk, fun _ => rfl⟩, Work443688.onto, Work443688.fibre,
    ⟨Work443688.polar, fun _ => rfl⟩⟩, fun V W _ _ _ => ⟨Work443688.collar, fun _ => ⟨rfl, rfl⟩⟩⟩
