import OMAStatements.S_mo_285222

open OMA.S_mo_285222
open Metric Set

namespace Work285222

lemma decay {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (Φ : ℝ × E → W) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (h0 : ∀ q, Φ (0, q) = 0) (R : ℝ) (n : ℕ) :
    ∃ C : ℝ, ∀ e ∈ Icc (0 : ℝ) 1, ∀ p ∈ closedBall (0 : E) R,
      ‖iteratedFDeriv ℝ n (fun q => Φ (e, q)) p‖ ≤ C * e := by
  set L := ContinuousLinearMap.inr ℝ ℝ E with hL
  set Ψ : ℝ × E → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) W := fun z =>
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin n => L)
      (iteratedFDeriv ℝ n Φ z) with hΨ
  have key : ∀ e p, iteratedFDeriv ℝ n (fun q => Φ (e, q)) p = Ψ (e, p) := by
    intro e p
    have e1 : (fun q => Φ (e, q)) = (fun z => Φ (z + (e, 0))) ∘ L := by
      funext q; simp [hL]
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun z => Φ (z + (e, 0))) :=
      hΦ.comp (contDiff_id.add contDiff_const)
    rw [e1, L.iteratedFDeriv_comp_right hs p (i := n) (by exact_mod_cast le_top),
      iteratedFDeriv_comp_add_right]
    have : L p + (e, 0) = (e, p) := by simp [hL]
    rw [this]
    rfl
  have sm : ContDiff ℝ 1 Ψ := by
    have : ContDiff ℝ 1 (iteratedFDeriv ℝ n Φ) :=
      hΦ.iteratedFDeriv_right (i := n) (m := 1) (by exact_mod_cast le_top)
    exact (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin n => L)).contDiff.comp this
  set s : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) R with hs
  have sc : IsCompact s := isCompact_Icc.prod (isCompact_closedBall _ _)
  have sv : Convex ℝ s := (convex_Icc _ _).prod (convex_closedBall _ _)
  obtain ⟨C, hC⟩ := sc.exists_bound_of_continuousOn
    (sm.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨C, fun e he p hp => ?_⟩
  have m1 : ((e, p) : ℝ × E) ∈ s := ⟨he, hp⟩
  have m0 : ((0, p) : ℝ × E) ∈ s := ⟨⟨le_rfl, zero_le_one⟩, hp⟩
  have := sv.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => sm.differentiable one_ne_zero z) hC m0 m1
  have z0 : Ψ (0, p) = 0 := by
    rw [← key]
    have : (fun q => Φ (0, q)) = fun _ => (0 : W) := funext h0
    rw [this]
    simp
  rw [z0, sub_zero] at this
  rw [key]
  refine le_trans this (le_of_eq ?_)
  have : ((e, p) : ℝ × E) - (0, p) = (e, 0) := by simp
  rw [this, Prod.norm_def]
  simp [abs_of_nonneg he.1, he.1]

lemma main_aux : type_of% @OMA.S_mo_285222.main := by
  intro X Y _ _ _ _ _ _ G H hG hH h0 hpos R hR
  set Φ : ℝ × (X × Y) → (X × Y) →L[ℝ] (X × Y) →L[ℝ] ℝ := fun z =>
    G (z.2.1, z.1 • z.2.2) - H (z.2.1, z.1 • z.2.2) with hΦdef
  have inner : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (X × Y) => (z.2.1, z.1 • z.2.2)) :=
    (contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.smul (contDiff_snd.comp contDiff_snd))
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ := (hG.comp inner).sub (hH.comp inner)
  have Φ0 : ∀ q : X × Y, Φ (0, q) = 0 := by
    intro q
    refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
    simp [hΦdef, h0]
  have part1 := fun (R : ℝ) (n : ℕ) => decay Φ hΦ Φ0 R n
  refine ⟨fun n => part1 R n, ?_⟩
  obtain ⟨C, hC⟩ := part1 (R + 1) 0
  /- uniform ellipticity of H on the zero section -/
  set K : Set (X × (X × Y)) := closedBall (0 : X) R ×ˢ sphere (0 : X × Y) 1 with hK
  have Kc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hHc : Continuous H := hH.continuous
  have ell : ∃ c e1 : ℝ, 0 < c ∧ 0 < e1 ∧ ∀ e : ℝ, |e| ≤ e1 → ∀ x ∈ closedBall (0 : X) R,
      ∀ th ∈ sphere (0 : Y) 1, ∀ w ∈ sphere (0 : X × Y) 1, c ≤ H (x, e • th) w w := by
    set K3 : Set (X × Y × (X × Y)) :=
      closedBall (0 : X) R ×ˢ (sphere (0 : Y) 1 ×ˢ sphere (0 : X × Y) 1) with hK3
    have K3c : IsCompact K3 :=
      (isCompact_closedBall _ _).prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
    set f : ℝ × (X × Y × (X × Y)) → ℝ := fun z =>
      H (z.2.1, z.1 • z.2.2.1) z.2.2.2 z.2.2.2 with hf
    have fc : Continuous f := by
      have a : Continuous (fun z : ℝ × (X × Y × (X × Y)) => H (z.2.1, z.1 • z.2.2.1)) :=
        hHc.comp ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.smul (continuous_fst.comp (continuous_snd.comp continuous_snd))))
      have w : Continuous (fun z : ℝ × (X × Y × (X × Y)) => z.2.2.2) :=
        continuous_snd.comp (continuous_snd.comp continuous_snd)
      exact (a.clm_apply w).clm_apply w
    by_cases ne : K3.Nonempty
    swap
    · refine ⟨1, 1, one_pos, one_pos, fun e _ x hx th hth w hw => ?_⟩
      exact absurd ⟨(x, th, w), hx, hth, hw⟩ ne
    obtain ⟨m, hm, hmin⟩ := K3c.exists_isMinOn ne
      (fc.comp (Continuous.prodMk_right (0 : ℝ))).continuousOn
    have cpos : 0 < f (0, m) := by
      have : m.2.2 ≠ 0 := by
        have h := hm.2.2
        rw [mem_sphere_zero_iff_norm] at h
        intro hh; rw [hh, norm_zero] at h; exact zero_ne_one h
      simpa [hf] using hpos m.1 m.2.2 this
    set c := f (0, m) / 2 with hc
    have op : IsOpen {z | c < f z} := isOpen_lt continuous_const fc
    have sub : ({0} : Set ℝ) ×ˢ K3 ⊆ {z | c < f z} := by
      rintro ⟨e, q⟩ ⟨he, hq⟩
      rw [mem_singleton_iff] at he
      subst he
      have : f (0, m) ≤ f (0, q) := hmin hq
      change c < f (0, q)
      rw [hc]; linarith
    obtain ⟨U, V, hU, _, h0U, hKV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton K3c op sub
    obtain ⟨d, dpos, hd⟩ := Metric.isOpen_iff.1 hU 0 (h0U rfl)
    refine ⟨c, d / 2, by rw [hc]; linarith, by linarith, fun e he x hx th hth w hw => ?_⟩
    have eU : e ∈ U := hd (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith)
    have : ((e, (x, th, w)) : ℝ × (X × Y × (X × Y))) ∈ {z | c < f z} :=
      hUV ⟨eU, hKV ⟨hx, hth, hw⟩⟩
    exact le_of_lt this
  obtain ⟨c, e1, cpos, e1pos, hell⟩ := ell
  refine ⟨max C 0 / c, min e1 1, lt_min e1pos one_pos, ?_⟩
  intro e he x hx th hth a b
  have e0 : 0 ≤ e := he.1.le
  have e11 : e ≤ 1 := le_trans he.2 (min_le_right _ _)
  set w : X × Y := (a, e • b) with hw
  have Hb : c * ‖w‖ ^ 2 ≤ H (x, e • th) w w := by
    by_cases w0 : w = 0
    · rw [w0]; simp
    have n0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 w0
    have mem : (‖w‖⁻¹ • w) ∈ sphere (0 : X × Y) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
    have := hell e (by rw [abs_of_nonneg e0]; exact le_trans he.2 (min_le_left _ _)) x hx th hth
      _ mem
    simp only [map_smul, smul_apply, smul_eq_mul] at this
    have m := mul_le_mul_of_nonneg_right this (sq_nonneg ‖w‖)
    refine le_trans m (le_of_eq ?_)
    field_simp
  have Hnn : 0 ≤ H (x, e • th) w w := le_trans (mul_nonneg cpos.le (sq_nonneg _)) Hb
  refine ⟨Hnn, ?_⟩
  have thn : ‖th‖ = 1 := mem_sphere_zero_iff_norm.1 hth
  have pm : ((x, th) : X × Y) ∈ closedBall (0 : X × Y) (R + 1) := by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    rw [mem_closedBall_zero_iff] at hx
    exact max_le (by change ‖x‖ ≤ R + 1; linarith) (by change ‖th‖ ≤ R + 1; linarith)
  have hd := hC e ⟨e0, e11⟩ (x, th) pm
  rw [norm_iteratedFDeriv_zero] at hd
  change ‖G (x, e • th) - H (x, e • th)‖ ≤ C * e at hd
  have hd' : ‖G (x, e • th) - H (x, e • th)‖ ≤ max C 0 * e :=
    le_trans hd (mul_le_mul_of_nonneg_right (le_max_left _ _) e0)
  have op := (G (x, e • th) - H (x, e • th)).le_opNorm₂ w w
  rw [Real.norm_eq_abs, sub_apply, sub_apply] at op
  refine le_trans op ?_
  have : ‖G (x, e • th) - H (x, e • th)‖ * ‖w‖ * ‖w‖ ≤ max C 0 * e * ‖w‖ ^ 2 := by
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right hd' (sq_nonneg _)
  refine le_trans this ?_
  have m := mul_le_mul_of_nonneg_left Hb
    (show 0 ≤ max C 0 / c * e from mul_nonneg (div_nonneg (le_max_right _ _) cpos.le) e0)
  refine le_trans (le_of_eq ?_) m
  field_simp

end Work285222

theorem OMA.solution : type_of% @OMA.S_mo_285222.main := Work285222.main_aux
