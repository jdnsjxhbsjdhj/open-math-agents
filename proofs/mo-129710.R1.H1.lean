import OMAReductions.R_mo_129710_R1

-- Credit: @josephabickel

open Real Set MeasureTheory Filter
open scoped Topology BigOperators Matrix

namespace OMA.P_mo_129710_R1_H1

/-! ## Section 1: Measure-preserving coordinate equivalence `(Fin 4 → ℝ) ≃ᵐ ℝ × (ℝ × (ℝ × ℝ))` -/

private noncomputable def e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ))

private noncomputable def e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr e2)

private noncomputable def e4 : (Fin 4 → ℝ) ≃ᵐ ℝ × (ℝ × (ℝ × ℝ)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr e3)

private lemma mp_e2 : MeasurePreserving e2 volume volume :=
  ((MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)).comp
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0)

private lemma mp_e3 : MeasurePreserving e3 volume volume :=
  ((MeasurePreserving.id volume).prod mp_e2).comp
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

private lemma mp_e4 : MeasurePreserving e4 volume volume :=
  ((MeasurePreserving.id volume).prod mp_e3).comp
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)

private lemma e4_apply (x : Fin 4 → ℝ) : e4 x = (x 0, (x 1, (x 2, x 3))) := by
  rfl

private lemma e4_symm_apply (a b c d : ℝ) :
    e4.symm (a, (b, (c, d))) = ![a, b, c, d] := by
  ext i
  fin_cases i <;> rfl

/-! ## Section 2: Unit ball in `Fin 4 → ℝ` and its exact volume `π² / 2` -/

private lemma abs_le_one_of_sq_le_one {x : ℝ} (h : x ^ 2 ≤ 1) : |x| ≤ 1 := by
  rw [← sq_abs] at h; nlinarith [abs_nonneg x]

private def B4 : Set (Fin 4 → ℝ) :=
  {x : Fin 4 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 1}

private lemma measurableSet_B4 : MeasurableSet B4 := by
  have hcont : Continuous (fun x : Fin 4 → ℝ => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
    fun_prop
  exact isClosed_le hcont continuous_const |>.measurableSet

private lemma volume_B4_lt_top : volume B4 < ⊤ := by
  have hsub : B4 ⊆ Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-1 : ℝ) 1) := by
    intro x hx i _
    have h0 : 0 ≤ x 0 ^ 2 := sq_nonneg _
    have h1 : 0 ≤ x 1 ^ 2 := sq_nonneg _
    have h2 : 0 ≤ x 2 ^ 2 := sq_nonneg _
    have h3 : 0 ≤ x 3 ^ 2 := sq_nonneg _
    have hsq : x i ^ 2 ≤ 1 := by
      change x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 1 at hx
      fin_cases i <;> dsimp <;> linarith [hx]
    exact abs_le.mp (by rw [← sq_abs] at hsq; nlinarith [abs_nonneg (x i)])
  calc
    volume B4 ≤ volume (Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-1 : ℝ) 1)) :=
      measure_mono hsub
    _ = ∏ _i : Fin 4, volume (Set.Icc (-1 : ℝ) 1) := by
      change (Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ))) _ = _
      exact MeasureTheory.Measure.pi_pi (fun _ : Fin 4 => (volume : Measure ℝ)) _
    _ < ⊤ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc]
      norm_num

private lemma integral_sqrt_one_sub_sq :
    ∫ t in (-1 : ℝ)..1, √(1 - t ^ 2) = π / 2 := by
  let F : ℝ → ℝ := fun t => (t * √(1 - t ^ 2) + arcsin t) / 2
  have hcont : ContinuousOn F (Icc (-1) 1) := by
    apply Continuous.continuousOn
    fun_prop
  have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (√(1 - t ^ 2)) t := by
    intro t ht
    have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsq : √(1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have h1 : HasDerivAt (fun x => 1 - x ^ 2) (-2 * t) t := by
      refine ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun x => √(1 - x ^ 2)) ((-2 * t) / (2 * √(1 - t ^ 2))) t :=
      h1.sqrt hpos.ne'
    have h3 : HasDerivAt (fun x => x * √(1 - x ^ 2))
        (1 * √(1 - t ^ 2) + t * ((-2 * t) / (2 * √(1 - t ^ 2)))) t :=
      (hasDerivAt_id t).mul h2
    have h4 : HasDerivAt arcsin (1 / √(1 - t ^ 2)) t := Real.hasDerivAt_arcsin ht.1.ne' ht.2.ne
    have h5 := (h3.add h4).div_const 2
    refine h5.congr_deriv ?_
    have hsq2 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hpos.le
    field_simp [hsq]
    ring_nf
    rw [hsq2]
    ring
  have hint : IntervalIntegrable (fun t => √(1 - t ^ 2)) volume (-1) 1 :=
    (by fun_prop : Continuous fun t : ℝ => √(1 - t ^ 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1) hcont
      (fun t ht => hderiv t ht) hint]
  dsimp only [F]
  norm_num [Real.arcsin_one, Real.arcsin_neg]
  ring

private lemma integral_pow_three_halves :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) * √(1 - t ^ 2) = 3 * π / 8 := by
  let F : ℝ → ℝ := fun t => (t * (1 - t ^ 2) * √(1 - t ^ 2)) / 4 + 3 * (t * √(1 - t ^ 2) + arcsin t) / 8
  have hcont : ContinuousOn F (Icc (-1) 1) := by
    apply Continuous.continuousOn
    fun_prop
  have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt F ((1 - t ^ 2) * √(1 - t ^ 2)) t := by
    intro t ht
    have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsq : √(1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have h1 : HasDerivAt (fun x => 1 - x ^ 2) (-2 * t) t := by
      refine ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun x => √(1 - x ^ 2)) ((-2 * t) / (2 * √(1 - t ^ 2))) t :=
      h1.sqrt hpos.ne'
    have hp1 : HasDerivAt (fun x => x * (1 - x ^ 2)) (1 * (1 - t ^ 2) + t * (-2 * t)) t :=
      (hasDerivAt_id t).mul h1
    have hp2 := (hp1.mul h2).div_const 4
    have hp3 : HasDerivAt (fun x => x * √(1 - x ^ 2))
        (1 * √(1 - t ^ 2) + t * ((-2 * t) / (2 * √(1 - t ^ 2)))) t :=
      (hasDerivAt_id t).mul h2
    have h4 : HasDerivAt arcsin (1 / √(1 - t ^ 2)) t := Real.hasDerivAt_arcsin ht.1.ne' ht.2.ne
    have hp4 := ((hp3.add h4).const_mul 3).div_const 8
    refine (hp2.add hp4).congr_deriv ?_
    have hsq2 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hpos.le
    field_simp [hsq]
    ring_nf
    rw [hsq2]
    ring
  have hint : IntervalIntegrable (fun t => (1 - t ^ 2) * √(1 - t ^ 2)) volume (-1) 1 :=
    (by fun_prop : Continuous fun t : ℝ => (1 - t ^ 2) * √(1 - t ^ 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1) hcont
      (fun t ht => hderiv t ht) hint]
  dsimp only [F]
  norm_num [Real.arcsin_one, Real.arcsin_neg]
  ring

private lemma integral_sqrt_sub_sq {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (-R)..R, √(R ^ 2 - t ^ 2) = π * R ^ 2 / 2 := by
  rcases hR.eq_or_lt with rfl | hRpos
  · simp
  · have hcomp := intervalIntegral.integral_comp_mul_left
      (fun x => √(R ^ 2 - x ^ 2)) hRpos.ne' (a := -1) (b := 1)
    have h1 : ∫ x in (-1 : ℝ)..1, √(R ^ 2 - (R * x) ^ 2) = R * (π / 2) := by
      have hcongr : EqOn (fun x => √(R ^ 2 - (R * x) ^ 2)) (fun x => R * √(1 - x ^ 2)) (uIcc (-1 : ℝ) 1) := by
        intro x _
        dsimp only
        rw [show R ^ 2 - (R * x) ^ 2 = R ^ 2 * (1 - x ^ 2) by ring,
            Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
          integral_sqrt_one_sub_sq]
    rw [mul_neg, mul_one, h1, smul_eq_mul] at hcomp
    have hmul : R * (R * (π / 2)) = ∫ x in (-R)..R, √(R ^ 2 - x ^ 2) := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hRpos.ne', one_mul]
    linarith

private lemma volume_real_B4 : volume.real B4 = π ^ 2 / 2 := by
  have hvol_eq : volume.real B4 =
      ∫ p : ℝ × (ℝ × (ℝ × ℝ)),
        (if p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 ≤ 1 then (1 : ℝ) else 0) := by
    have h1 : volume.real B4 = ∫ x : Fin 4 → ℝ, B4.indicator (fun _ => (1 : ℝ)) x := by
      rw [MeasureTheory.integral_indicator_const _ measurableSet_B4, smul_eq_mul, mul_one]
    rw [h1]
    have h2 := mp_e4.integral_comp' (g := fun p : ℝ × (ℝ × (ℝ × ℝ)) =>
      if p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 ≤ 1 then (1 : ℝ) else 0)
    rw [← h2]
    apply MeasureTheory.integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [Set.indicator, B4, e4_apply, Set.mem_setOf_eq]
  rw [hvol_eq]
  -- Integrability of indicator of B4 under `e4`
  have hint4 : Integrable (fun p : ℝ × (ℝ × (ℝ × ℝ)) =>
      if p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 ≤ 1 then (1 : ℝ) else 0) (volume.prod volume) := by
    have h := (integrable_indicator_iff measurableSet_B4).mpr
      (integrableOn_const (C := (1 : ℝ)) (hs := volume_B4_lt_top.ne))
    have h' := (mp_e4.symm.integrable_comp_emb e4.symm.measurableEmbedding).mpr h
    rw [← Measure.volume_eq_prod]
    refine h'.congr (Eventually.of_forall fun p => ?_)
    rcases p with ⟨a, b, c, d⟩
    simp [Function.comp, e4_symm_apply, Set.indicator, B4]
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint4]
  -- Evaluate inner 3D integral for each `a : ℝ`
  have hinner : ∀ a : ℝ,
      (∫ q : ℝ × (ℝ × ℝ),
        if a ^ 2 + q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 1 then (1 : ℝ) else 0) =
      if |a| ≤ 1 then (4 * π / 3) * (1 - a ^ 2) * √(1 - a ^ 2) else 0 := by
    intro a
    by_cases ha : |a| ≤ 1
    · rw [if_pos ha]
      have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith [abs_le.mp ha]
      have hR : 0 ≤ √(1 - a ^ 2) := Real.sqrt_nonneg _
      have hint3 : Integrable (fun q : ℝ × (ℝ × ℝ) =>
          if a ^ 2 + q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 1 then (1 : ℝ) else 0) volume := by
        let S3 : Set (ℝ × (ℝ × ℝ)) := {q | a ^ 2 + q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 1}
        have hS3m : MeasurableSet S3 :=
          (isClosed_le (by fun_prop) continuous_const).measurableSet
        have hS3fin : volume S3 < ⊤ := by
          have hsub : S3 ⊆ Icc (-1) 1 ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
            intro ⟨b, c, d⟩ h
            change a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ 1 at h
            have hb : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]
            have hc : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
            have hd : d ^ 2 ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
            exact ⟨abs_le.mp (by rw [← sq_abs] at hb; nlinarith [abs_nonneg b]),
                   abs_le.mp (by rw [← sq_abs] at hc; nlinarith [abs_nonneg c]),
                   abs_le.mp (by rw [← sq_abs] at hd; nlinarith [abs_nonneg d])⟩
          calc
            volume S3 ≤ volume (Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
              measure_mono hsub
            _ < ⊤ := by
              rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
                  Real.volume_Icc]
              norm_num
        have hi := (integrable_indicator_iff hS3m).mpr (integrableOn_const (C := (1 : ℝ)) (hs := hS3fin.ne))
        exact hi.congr (Eventually.of_forall fun q => by simp [Set.indicator, S3])
      rw [Measure.volume_eq_prod] at hint3
      rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint3]
      -- Inner 2D integral for each `b : ℝ`
      have hinner2 : ∀ b : ℝ,
          (∫ r : ℝ × ℝ, if a ^ 2 + b ^ 2 + r.1 ^ 2 + r.2 ^ 2 ≤ 1 then (1 : ℝ) else 0) =
          if b ^ 2 ≤ 1 - a ^ 2 then π * (1 - a ^ 2 - b ^ 2) else 0 := by
        intro b
        by_cases hb : b ^ 2 ≤ 1 - a ^ 2
        · rw [if_pos hb]
          let R2 := √(1 - a ^ 2 - b ^ 2)
          have hR2nn : 0 ≤ R2 := Real.sqrt_nonneg _
          have hR2sq : R2 ^ 2 = 1 - a ^ 2 - b ^ 2 := Real.sq_sqrt (by linarith)
          have hint2 : Integrable (fun r : ℝ × ℝ =>
              if a ^ 2 + b ^ 2 + r.1 ^ 2 + r.2 ^ 2 ≤ 1 then (1 : ℝ) else 0) volume := by
            let S2 : Set (ℝ × ℝ) := {r | a ^ 2 + b ^ 2 + r.1 ^ 2 + r.2 ^ 2 ≤ 1}
            have hS2m : MeasurableSet S2 :=
              (isClosed_le (by fun_prop) continuous_const).measurableSet
            have hS2fin : volume S2 < ⊤ := by
              have hsub : S2 ⊆ Icc (-1) 1 ×ˢ Icc (-1) 1 := by
                intro ⟨c, d⟩ h
                change a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ 1 at h
                have hc : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
                have hd : d ^ 2 ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
                exact ⟨abs_le.mp (by rw [← sq_abs] at hc; nlinarith [abs_nonneg c]),
                       abs_le.mp (by rw [← sq_abs] at hd; nlinarith [abs_nonneg d])⟩
              calc
                volume S2 ≤ volume (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := measure_mono hsub
                _ < ⊤ := by
                  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
                  norm_num
            have hi := (integrable_indicator_iff hS2m).mpr (integrableOn_const (C := (1 : ℝ)) (hs := hS2fin.ne))
            exact hi.congr (Eventually.of_forall fun r => by simp [Set.indicator, S2])
          rw [Measure.volume_eq_prod] at hint2
          rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint2]
          have hinner1 : ∀ c : ℝ,
              (∫ d : ℝ, if a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ 1 then (1 : ℝ) else 0) =
              if c ∈ Icc (-R2) R2 then 2 * √(R2 ^ 2 - c ^ 2) else 0 := by
            intro c
            by_cases hc : c ∈ Icc (-R2) R2
            · rw [if_pos hc]
              have hc2 : c ^ 2 ≤ R2 ^ 2 := by nlinarith [hc.1, hc.2]
              let M := √(R2 ^ 2 - c ^ 2)
              have hMnn : 0 ≤ M := Real.sqrt_nonneg _
              have hset : (fun d : ℝ => if a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ 1 then (1 : ℝ) else 0) =
                  (Icc (-M) M).indicator (fun _ => (1 : ℝ)) := by
                ext d
                simp only [Set.indicator, Set.mem_Icc]
                have hiff : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ 1 ↔ -M ≤ d ∧ d ≤ M := by
                  have hMsq : M ^ 2 = R2 ^ 2 - c ^ 2 := Real.sq_sqrt (by linarith)
                  rw [← abs_le, ← sq_le_sq₀ (abs_nonneg d) hMnn, sq_abs, hMsq, hR2sq]
                  constructor <;> intro h <;> linarith
                by_cases h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ 1
                · simp [h, hiff.mp h]
                · simp [h, mt hiff.mpr h]
              rw [hset, MeasureTheory.integral_indicator_const _ measurableSet_Icc,
                  smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
              ring
            · rw [if_neg hc]
              have hc2 : R2 ^ 2 < c ^ 2 := by
                by_contra hle
                push_neg at hle
                have habs : |c| ≤ R2 := by
                  rw [← sq_le_sq₀ (abs_nonneg c) hR2nn, sq_abs]; exact hle
                exact hc (abs_le.mp habs)
              have hzero : ∀ d : ℝ, ¬ (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ 1) := by
                intro d; nlinarith [sq_nonneg d, hR2sq]
              simp [hzero]
          simp_rw [hinner1]
          have heq_ind : (fun c : ℝ => if c ∈ Icc (-R2) R2 then 2 * √(R2 ^ 2 - c ^ 2) else 0) =
              (Icc (-R2) R2).indicator (fun c => 2 * √(R2 ^ 2 - c ^ 2)) := by
            ext c; simp [Set.indicator]
          rw [heq_ind, MeasureTheory.integral_indicator measurableSet_Icc,
              MeasureTheory.integral_Icc_eq_integral_Ioc,
              ← intervalIntegral.integral_of_le (by linarith : -R2 ≤ R2),
              intervalIntegral.integral_const_mul, integral_sqrt_sub_sq hR2nn, hR2sq]
          ring
        · rw [if_neg hb]
          have hzero : ∀ r : ℝ × ℝ, ¬ (a ^ 2 + b ^ 2 + r.1 ^ 2 + r.2 ^ 2 ≤ 1) := by
            intro ⟨c, d⟩; nlinarith [sq_nonneg c, sq_nonneg d]
          simp [hzero]
      simp_rw [hinner2]
      let R1 := √(1 - a ^ 2)
      have hR1nn : 0 ≤ R1 := Real.sqrt_nonneg _
      have hR1sq : R1 ^ 2 = 1 - a ^ 2 := Real.sq_sqrt ha2
      have heq_b : (fun b : ℝ => if b ^ 2 ≤ 1 - a ^ 2 then π * (1 - a ^ 2 - b ^ 2) else 0) =
          (Icc (-R1) R1).indicator (fun b => π * (R1 ^ 2 - b ^ 2)) := by
        ext b
        simp only [Set.indicator, Set.mem_Icc, hR1sq]
        have hiff : b ^ 2 ≤ 1 - a ^ 2 ↔ -R1 ≤ b ∧ b ≤ R1 := by
          rw [← abs_le, ← sq_le_sq₀ (abs_nonneg b) hR1nn, sq_abs, hR1sq]
        by_cases h : b ^ 2 ≤ 1 - a ^ 2
        · simp [h, hiff.mp h]
        · simp [h, mt hiff.mpr h]
      rw [heq_b, MeasureTheory.integral_indicator measurableSet_Icc,
          MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : -R1 ≤ R1),
          intervalIntegral.integral_const_mul]
      have hpoly : ∫ b in (-R1)..R1, (R1 ^ 2 - b ^ 2) = 4 * R1 ^ 3 / 3 := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const (intervalIntegral.intervalIntegrable_pow 2),
            intervalIntegral.integral_const, smul_eq_mul, integral_pow]
        ring
      rw [hpoly]
      have hR1cube : R1 ^ 3 = (1 - a ^ 2) * √(1 - a ^ 2) := by
        calc
          R1 ^ 3 = R1 ^ 2 * R1 := by ring
          _ = (1 - a ^ 2) * √(1 - a ^ 2) := by rw [hR1sq]
      rw [hR1cube]
      ring
    · rw [if_neg ha]
      have ha2 : 1 < a ^ 2 := by
        have : 1 < |a| := lt_of_not_ge ha
        nlinarith [sq_abs a]
      have hzero : ∀ q : ℝ × (ℝ × ℝ), ¬ (a ^ 2 + q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 1) := by
        intro ⟨b, c, d⟩; nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
      simp [hzero]
  simp_rw [hinner]
  have heq_a : (fun a : ℝ => if |a| ≤ 1 then (4 * π / 3) * (1 - a ^ 2) * √(1 - a ^ 2) else 0) =
      (Icc (-1 : ℝ) 1).indicator (fun a => (4 * π / 3) * ((1 - a ^ 2) * √(1 - a ^ 2))) := by
    ext a
    simp only [Set.indicator, Set.mem_Icc, abs_le]
    by_cases h : -1 ≤ a ∧ a ≤ 1 <;> simp [h, mul_assoc]
  rw [heq_a, MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_const_mul, integral_pow_three_halves]
  ring

/-! ## Section 3: Linear change of variables for volume ratios -/

private lemma volume_real_preimage_linearMap {f : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)}
    (hf : LinearMap.det f ≠ 0) (S : Set (Fin 4 → ℝ)) :
    volume.real (f ⁻¹' S) = |LinearMap.det f|⁻¹ * volume.real S := by
  rw [Measure.real_def, Measure.real_def, Measure.addHaar_preimage_linearMap volume hf S,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), abs_inv]

private lemma volume_real_ratio_preimage {f : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)}
    (hf : LinearMap.det f ≠ 0) (S₁ S₂ : Set (Fin 4 → ℝ)) :
    volume.real (f ⁻¹' S₁) / volume.real (f ⁻¹' S₂) =
      volume.real S₁ / volume.real S₂ := by
  rw [volume_real_preimage_linearMap hf S₁, volume_real_preimage_linearMap hf S₂]
  have hpos : |LinearMap.det f|⁻¹ ≠ 0 := inv_ne_zero (abs_ne_zero.mpr hf)
  exact mul_div_mul_left _ _ hpos

/-! ## Section 4: `V (π / 4) = 1 / 384` via the 384-element `B₄` Weyl group -/

private noncomputable def Gmat (u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -cos u, 0, 0; -cos u, 1, -(1/2), 0; 0, -(1/2), 1, -(1/2); 0, 0, -(1/2), 1]

private noncomputable def Vfn (u : ℝ) : ℝ :=
  volume.real {z : Fin 4 → ℝ | dotProduct z ((Gmat u).mulVec z) ≤ 1 ∧ 0 ≤ (Gmat u).mulVec z} /
  volume.real {z : Fin 4 → ℝ | dotProduct z ((Gmat u).mulVec z) ≤ 1}

private noncomputable def Mpi4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     -(1 / √2), 1 / √2, 0, 0;
     0, -(1 / √2), 1 / √2, 0;
     0, 0, -(1 / √2), 1 / √2]

private lemma det_Mpi4_transpose : (Mpi4ᵀ).det ≠ 0 := by
  rw [Matrix.det_transpose]
  have hdet : Mpi4.det = 1 / (2 * √2) := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Mpi4, Matrix.det_fin_three, Fin.succAbove, Fin.succ, Fin.ext_iff]
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    nlinarith [hsq]
  rw [hdet]
  positivity

private lemma Mpi4_factor (z : Fin 4 → ℝ) :
    let y := Mpi4ᵀ.mulVec z
    dotProduct z ((Gmat (π / 4)).mulVec z) = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 ∧
    (Gmat (π / 4)).mulVec z =
      ![y 0, (y 1 - y 0) / √2, (y 2 - y 1) / √2, (y 3 - y 2) / √2] := by
  have hcos : cos (π / 4) = 1 / √2 := by
    rw [Real.cos_pi_div_four, div_eq_div_iff (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne']
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  constructor
  · simp [Gmat, Mpi4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hcos]
    field_simp [hne]
    ring_nf
    rw [hsq]
    ring
  · ext i
    fin_cases i <;>
    · simp [Gmat, Mpi4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hcos]
      try (field_simp [hne]; ring_nf; rw [hsq]; ring)

private def W4 : Set (Fin 4 → ℝ) :=
  {y ∈ B4 | 0 ≤ y 0 ∧ y 0 ≤ y 1 ∧ y 1 ≤ y 2 ∧ y 2 ≤ y 3}

private def W4open : Set (Fin 4 → ℝ) :=
  {y ∈ B4 | 0 < y 0 ∧ y 0 < y 1 ∧ y 1 < y 2 ∧ y 2 < y 3}

private lemma measurableSet_W4open : MeasurableSet W4open := by
  have h1 : MeasurableSet {y : Fin 4 → ℝ | 0 < y 0} :=
    isOpen_lt continuous_const (continuous_apply 0) |>.measurableSet
  have h2 : MeasurableSet {y : Fin 4 → ℝ | y 0 < y 1} :=
    isOpen_lt (continuous_apply 0) (continuous_apply 1) |>.measurableSet
  have h3 : MeasurableSet {y : Fin 4 → ℝ | y 1 < y 2} :=
    isOpen_lt (continuous_apply 1) (continuous_apply 2) |>.measurableSet
  have h4 : MeasurableSet {y : Fin 4 → ℝ | y 2 < y 3} :=
    isOpen_lt (continuous_apply 2) (continuous_apply 3) |>.measurableSet
  exact measurableSet_B4.inter (h1.inter (h2.inter (h3.inter h4)))

private lemma volume_hyperplane_zero (v : Fin 4 → ℝ) (hv : v ≠ 0) :
    volume {y : Fin 4 → ℝ | dotProduct v y = 0} = 0 := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y => dotProduct v y
      map_add' := fun x y => dotProduct_add v x y
      map_smul' := fun c x => by simp [dotProduct_smul] }
  have hker : {y : Fin 4 → ℝ | dotProduct v y = 0} = (LinearMap.ker L : Set (Fin 4 → ℝ)) := rfl
  rw [hker]
  apply MeasureTheory.Measure.addHaar_submodule
  intro htop
  have hvmem : v ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
  have hdot : dotProduct v v = 0 := hvmem
  apply hv
  ext i
  have hsum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_four, sq] using hdot
  fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]

private def Z4 : Set (Fin 4 → ℝ) :=
  (⋃ i : Fin 4, {y : Fin 4 → ℝ | y i = 0}) ∪
  (⋃ p : Fin 4 × Fin 4, if p.1 ≠ p.2 then {y : Fin 4 → ℝ | y p.1 = y p.2} ∪ {y : Fin 4 → ℝ | y p.1 = -y p.2} else ∅)

private lemma volume_Z4_zero : volume Z4 = 0 := by
  apply measure_union_null
  · apply measure_iUnion_null
    intro i
    have hset : {y : Fin 4 → ℝ | y i = 0} = {y : Fin 4 → ℝ | dotProduct (Pi.single i 1) y = 0} := by
      ext y; simp [dotProduct, Pi.single_apply]
    rw [hset]
    apply volume_hyperplane_zero
    intro h
    have := congrFun h i
    simp at this
  · apply measure_iUnion_null
    intro ⟨i, j⟩
    split_ifs with hij
    · apply measure_union_null
      · have hset : {y : Fin 4 → ℝ | y i = y j} =
            {y : Fin 4 → ℝ | dotProduct (Pi.single i (1 : ℝ) - Pi.single j 1) y = 0} := by
          ext y
          simp [sub_dotProduct, sub_eq_zero]
        rw [hset]
        apply volume_hyperplane_zero
        intro h
        have := congrFun h i
        simp [hij.symm] at this
      · have hset : {y : Fin 4 → ℝ | y i = -y j} =
            {y : Fin 4 → ℝ | dotProduct (Pi.single i (1 : ℝ) + Pi.single j 1) y = 0} := by
          ext y
          simp [add_dotProduct, eq_neg_iff_add_eq_zero]
        rw [hset]
        apply volume_hyperplane_zero
        intro h
        have := congrFun h i
        simp [hij.symm] at this
    · simp

private abbrev Weyl4 := Equiv.Perm (Fin 4) × (Fin 4 → Bool)

private noncomputable def weylLin (g : Weyl4) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  { toFun := fun y i => (if g.2 i then (1 : ℝ) else -1) * y (g.1 i)
    map_add' := fun x y => by ext i; simp [mul_add]
    map_smul' := fun c x => by ext i; simp }

private lemma abs_det_weylLin (g : Weyl4) : |LinearMap.det (weylLin g)| = 1 := by
  let D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal (fun i => if g.2 i then (1 : ℝ) else -1)
  let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun i j => if g.1 i = j then (1 : ℝ) else 0)
  have hlin : weylLin g = (D * P).toLin' := by
    apply LinearMap.ext
    intro y
    ext i
    simp [weylLin, D, P, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
      Finset.sum_ite_eq']
  rw [hlin, LinearMap.det_toLin', Matrix.det_mul, abs_mul]
  have hD : |D.det| = 1 := by
    rw [Matrix.det_diagonal, Finset.abs_prod]
    apply Finset.prod_eq_one
    intro i _
    cases g.2 i <;> simp
  have hP : |P.det| = 1 := by
    have hPeq : P = g.1.permMatrix ℝ := by
      ext i j
      simp [P, Equiv.Perm.permMatrix, eq_comm]
    rw [hPeq, Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g.1) with h | h <;> rw [h] <;> simp
  rw [hD, hP, mul_one]

private lemma Vfn_pi_div_four : Vfn (π / 4) = 1 / 384 := by
  let f : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := (Mpi4ᵀ).toLin'
  have hf : LinearMap.det f ≠ 0 := by
    rw [LinearMap.det_toLin']; exact det_Mpi4_transpose
  have hnum_set : {z : Fin 4 → ℝ | dotProduct z ((Gmat (π / 4)).mulVec z) ≤ 1 ∧
      0 ≤ (Gmat (π / 4)).mulVec z} = f ⁻¹' W4 := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_preimage, W4, B4, f, Matrix.toLin'_apply]
    obtain ⟨h1, h2⟩ := Mpi4_factor z
    rw [h1, h2]
    have hsqpos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    constructor
    · intro ⟨hball, hnn⟩
      refine ⟨hball, ?_, ?_, ?_, ?_⟩
      · simpa using hnn 0
      · have := hnn 1; simp at this; rcases div_nonneg_iff.mp this with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
      · have := hnn 2; simp at this; rcases div_nonneg_iff.mp this with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
      · have := hnn 3; simp at this; rcases div_nonneg_iff.mp this with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
    · intro ⟨hball, h0, h1', h2', h3'⟩
      refine ⟨hball, fun i => ?_⟩
      fin_cases i
      · simpa using h0
      · simp; exact div_nonneg (by linarith) hsqpos.le
      · simp; exact div_nonneg (by linarith) hsqpos.le
      · simp; exact div_nonneg (by linarith) hsqpos.le
  have hden_set : {z : Fin 4 → ℝ | dotProduct z ((Gmat (π / 4)).mulVec z) ≤ 1} = f ⁻¹' B4 := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_preimage, B4, f, Matrix.toLin'_apply]
    rw [(Mpi4_factor z).1]
  rw [Vfn, hnum_set, hden_set, volume_real_ratio_preimage hf]
  -- Compare `volume W4` and `volume B4` via Weyl group action
  have hW_eq : volume W4 = volume W4open := by
    apply le_antisymm
    · have hsub : W4 ⊆ W4open ∪ Z4 := by
        intro y ⟨hb, h0, h1, h2, h3⟩
        by_cases hstrict : 0 < y 0 ∧ y 0 < y 1 ∧ y 1 < y 2 ∧ y 2 < y 3
        · exact Or.inl ⟨hb, hstrict⟩
        · right
          by_cases h0e : y 0 = 0
          · exact Or.inl (Set.mem_iUnion.mpr ⟨0, h0e⟩)
          · by_cases h1e : y 0 = y 1
            · exact Or.inr (Set.mem_iUnion.mpr ⟨(0, 1), by simp [h1e]⟩)
            · by_cases h2e : y 1 = y 2
              · exact Or.inr (Set.mem_iUnion.mpr ⟨(1, 2), by simp [h2e]⟩)
              · by_cases h3e : y 2 = y 3
                · exact Or.inr (Set.mem_iUnion.mpr ⟨(2, 3), by simp [h3e]⟩)
                · exfalso
                  exact hstrict ⟨lt_of_le_of_ne h0 (Ne.symm h0e),
                    lt_of_le_of_ne h1 h1e, lt_of_le_of_ne h2 h2e, lt_of_le_of_ne h3 h3e⟩
      calc
        volume W4 ≤ volume (W4open ∪ Z4) := measure_mono hsub
        _ ≤ volume W4open + volume Z4 := measure_union_le _ _
        _ = volume W4open := by rw [volume_Z4_zero, add_zero]
    · exact measure_mono fun y ⟨hb, h0, h1, h2, h3⟩ =>
        ⟨hb, h0.le, h1.le, h2.le, h3.le⟩
  have hpres : ∀ g : Weyl4, volume (weylLin g ⁻¹' W4open) = volume W4open := by
    intro g
    have hdet : LinearMap.det (weylLin g) ≠ 0 := by
      intro h0
      have := abs_det_weylLin g
      rw [h0, abs_zero] at this
      norm_num at this
    rw [Measure.addHaar_preimage_linearMap volume hdet W4open, abs_inv, abs_det_weylLin]
    simp
  have hdisj : Pairwise (fun g₁ g₂ : Weyl4 => Disjoint (weylLin g₁ ⁻¹' W4open) (weylLin g₂ ⁻¹' W4open)) := by
    intro g₁ g₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    obtain ⟨_, h10, h11, h12, h13⟩ := hy₁
    obtain ⟨_, h20, h21, h22, h23⟩ := hy₂
    have habs1 : ∀ i : Fin 4, weylLin g₁ y i = |y (g₁.1 i)| := by
      intro i
      have hpos : 0 < weylLin g₁ y i := by fin_cases i <;> dsimp <;> linarith
      have hab : |weylLin g₁ y i| = |y (g₁.1 i)| := by
        dsimp [weylLin]; rw [abs_mul]; cases g₁.2 i <;> simp
      rw [← abs_of_pos hpos, hab]
    have habs2 : ∀ i : Fin 4, weylLin g₂ y i = |y (g₂.1 i)| := by
      intro i
      have hpos : 0 < weylLin g₂ y i := by fin_cases i <;> dsimp <;> linarith
      have hab : |weylLin g₂ y i| = |y (g₂.1 i)| := by
        dsimp [weylLin]; rw [abs_mul]; cases g₂.2 i <;> simp
      rw [← abs_of_pos hpos, hab]
    have hstrict1 : StrictMono (fun i : Fin 4 => |y (g₁.1 i)|) := by
      intro i j hij
      dsimp only
      rw [← habs1 i, ← habs1 j]
      fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> (try omega) <;> linarith
    have hstrict2 : StrictMono (fun i : Fin 4 => |y (g₂.1 i)|) := by
      intro i j hij
      dsimp only
      rw [← habs2 i, ← habs2 j]
      fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> (try omega) <;> linarith
    have hperm : g₁.1 = g₂.1 := by
      let τ : Equiv.Perm (Fin 4) := g₂.1.trans g₁.1.symm
      have hcomp_mono : StrictMono τ := by
        intro i j hij
        have hlt := hstrict2 hij
        dsimp only at hlt
        have h1eq : g₂.1 i = g₁.1 (τ i) := by simp [τ]
        have h2eq : g₂.1 j = g₁.1 (τ j) := by simp [τ]
        rw [h1eq, h2eq] at hlt
        exact hstrict1.lt_iff_lt.mp hlt
      have hle : ∀ k : Fin 4, k.val ≤ (τ k).val := fun k => hcomp_mono.id_le k
      have hsum_eq : ∑ k : Fin 4, k.val = ∑ k : Fin 4, (τ k).val :=
        (Equiv.sum_comp τ (fun k : Fin 4 => k.val)).symm
      have hτ_eq : ∀ k : Fin 4, τ k = k := by
        intro k
        have heq := (Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin 4)))
          (fun i _ => hle i)).mp hsum_eq k (Finset.mem_univ k)
        exact Fin.ext heq.symm
      apply Equiv.ext
      intro i
      have := congrArg g₁.1 (hτ_eq i)
      simpa [τ] using this.symm
    have hsign : g₁.2 = g₂.2 := by
      funext i
      have hp1 : 0 < (if g₁.2 i then (1 : ℝ) else -1) * y (g₁.1 i) := by
        change 0 < weylLin g₁ y i; fin_cases i <;> dsimp <;> linarith
      have hp2 : 0 < (if g₂.2 i then (1 : ℝ) else -1) * y (g₁.1 i) := by
        rw [hperm]; change 0 < weylLin g₂ y i; fin_cases i <;> dsimp <;> linarith
      cases hb1 : g₁.2 i <;> cases hb2 : g₂.2 i <;> simp_all <;> linarith
    exact Prod.ext hperm hsign
  have hcover : B4 \ Z4 ⊆ ⋃ g : Weyl4, weylLin g ⁻¹' W4open := by
    intro y ⟨hyB, hyZ⟩
    have hne0 : ∀ i : Fin 4, y i ≠ 0 := fun i h0 =>
      hyZ (Or.inl (Set.mem_iUnion.mpr ⟨i, h0⟩))
    have hne_abs : ∀ i j : Fin 4, i ≠ j → |y i| ≠ |y j| := by
      intro i j hij habs
      rcases abs_eq_abs.mp habs with heq | hneg
      · exact hyZ (Or.inr (Set.mem_iUnion.mpr ⟨(i, j), by simp [hij, heq]⟩))
      · exact hyZ (Or.inr (Set.mem_iUnion.mpr ⟨(i, j), by simp [hij, hneg]⟩))
    let σ : Equiv.Perm (Fin 4) := Tuple.sort (fun i : Fin 4 => |y i|)
    let s : Fin 4 → Bool := fun i => decide (0 < y (σ i))
    refine Set.mem_iUnion.mpr ⟨(σ, s), ?_⟩
    have hval : ∀ i : Fin 4, weylLin (σ, s) y i = |y (σ i)| := by
      intro i
      dsimp [weylLin, s]
      by_cases hp : 0 < y (σ i)
      · simp [hp, abs_of_pos hp]
      · have hn : y (σ i) < 0 := lt_of_le_of_ne (not_lt.mp hp) (hne0 (σ i))
        simp [hp, abs_of_neg hn]
    have hball : weylLin (σ, s) y ∈ B4 := by
      change (weylLin (σ, s) y 0) ^ 2 + (weylLin (σ, s) y 1) ^ 2 +
        (weylLin (σ, s) y 2) ^ 2 + (weylLin (σ, s) y 3) ^ 2 ≤ 1
      change y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 ≤ 1 at hyB
      have hsum : ∑ i : Fin 4, (weylLin (σ, s) y i) ^ 2 = ∑ i : Fin 4, (y i) ^ 2 := by
        simp_rw [hval, sq_abs]
        exact Equiv.sum_comp σ (fun i => (y i) ^ 2)
      have hyB' : ∑ i : Fin 4, (y i) ^ 2 ≤ 1 := by simpa [Fin.sum_univ_four] using hyB
      simpa [Fin.sum_univ_four] using hsum.le.trans hyB'
    have hmono : Monotone (fun i : Fin 4 => |y (σ i)|) :=
      Tuple.monotone_sort (fun i : Fin 4 => |y i|)
    have hlt_step : ∀ i j : Fin 4, i < j → |y (σ i)| < |y (σ j)| := fun i j hij =>
      lt_of_le_of_ne (hmono hij.le) (hne_abs (σ i) (σ j) (fun h => ne_of_lt hij (σ.injective h)))
    refine ⟨hball, ?_, ?_, ?_, ?_⟩
    · rw [hval 0]; exact abs_pos.mpr (hne0 (σ 0))
    · rw [hval 0, hval 1]; exact hlt_step 0 1 (by decide)
    · rw [hval 1, hval 2]; exact hlt_step 1 2 (by decide)
    · rw [hval 2, hval 3]; exact hlt_step 2 3 (by decide)
  have hsub_B : (⋃ g : Weyl4, weylLin g ⁻¹' W4open) ⊆ B4 := by
    intro y hy
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hy
    have hsum : ∑ i : Fin 4, (weylLin g y i) ^ 2 = ∑ i : Fin 4, (y i) ^ 2 := by
      have h1 : ∀ i : Fin 4, (weylLin g y i) ^ 2 = (y (g.1 i)) ^ 2 := by
        intro i; dsimp [weylLin]; cases g.2 i <;> simp
      simp_rw [h1]
      exact Equiv.sum_comp g.1 (fun i => (y i) ^ 2)
    have hgb : weylLin g y 0 ^ 2 + weylLin g y 1 ^ 2 + weylLin g y 2 ^ 2 + weylLin g y 3 ^ 2 ≤ 1 := hg.1
    change y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 ≤ 1
    have : ∑ i : Fin 4, (weylLin g y i) ^ 2 ≤ 1 := by simpa [Fin.sum_univ_four] using hgb
    simpa [Fin.sum_univ_four] using hsum.symm.le.trans this
  have hvol_union : volume (⋃ g : Weyl4, weylLin g ⁻¹' W4open) = 384 * volume W4open := by
    rw [measure_iUnion hdisj (fun g => measurableSet_W4open.preimage (weylLin g).continuous_of_finiteDimensional.measurable)]
    simp_rw [hpres]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card Weyl4 = 384 := by
      rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact (by decide : Nat.factorial 4 * 2 ^ 4 = 384)
    rw [hcard, nsmul_eq_mul, Nat.cast_ofNat]
  have hvol_B_eq : volume B4 = 384 * volume W4 := by
    have h1 : volume (B4 \ Z4) = volume B4 := measure_diff_null volume_Z4_zero
    have hle1 : volume B4 ≤ 384 * volume W4open := by
      rw [← h1, ← hvol_union]; exact measure_mono hcover
    have hle2 : 384 * volume W4open ≤ volume B4 := by
      rw [← hvol_union]; exact measure_mono hsub_B
    rw [hW_eq]
    exact le_antisymm hle1 hle2
  have hreal_eq : volume.real B4 = 384 * volume.real W4 := by
    rw [Measure.real_def, hvol_B_eq, ENNReal.toReal_mul]
    norm_num [Measure.real_def]
  have hBpos : 0 < volume.real B4 := by rw [volume_real_B4]; positivity
  rw [hreal_eq]
  have hWpos : volume.real W4 ≠ 0 := by intro h0; rw [h0, mul_zero] at hreal_eq; linarith
  field_simp [hWpos]

/-! ## Section 5: One-parameter coordinate reduction for `u ∈ [π/4, 5π/18]` -/

private noncomputable def Dfn (u : ℝ) : ℝ := 1 - 3 * cos (2 * u)

private noncomputable def cfn (u : ℝ) : ℝ := √6 * cos u / √(Dfn u)

/-! Use the clean open interval `u ∈ Ioo (π / 4 - 1 / 10) (π / 3)` where `cos (2u) < 1 / 3`. -/

private lemma Dfn_pos_near {u : ℝ} (hu1 : π / 4 - 1 / 10 < u) (hu2 : u < π / 3) : 0 < Dfn u := by
  dsimp only [Dfn]
  have h1 : cos (2 * u) < 1 / 3 := by
    have hshift : cos (2 * u) = sin (π / 2 - 2 * u) := (Real.sin_pi_div_two_sub (2 * u)).symm
    rw [hshift]
    by_cases hle : π / 2 - 2 * u ≤ 0
    · have hge : -(π / 2) ≤ π / 2 - 2 * u := by linarith [pi_pos]
      have hsin_le : sin (π / 2 - 2 * u) ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (by linarith [pi_pos])
      linarith
    · push_neg at hle
      have hlt : π / 2 - 2 * u < 1 / 5 := by linarith
      have hsin_le : sin (π / 2 - 2 * u) ≤ π / 2 - 2 * u := Real.sin_le hle.le
      linarith
  linarith

private lemma cos_pos_near {u : ℝ} (hu1 : π / 4 - 1 / 10 < u) (hu2 : u < π / 3) : 0 < cos u :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩

private lemma sin_pos_near {u : ℝ} (hu1 : π / 4 - 1 / 10 < u) (hu2 : u < π / 3) : 0 < sin u :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [pi_gt_three]) (by linarith [pi_gt_three])

private noncomputable def Nmat (u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![√(Dfn u) / 2, -(√6 / 2) * cos u, 0, 0;
     0, √2 / √3, -(1 / √3), 0;
     0, 0, √3 / 2, -(1 / 2);
     0, 0, 0, 1]

private lemma det_Nmat_transpose {u : ℝ} (hD : 0 < Dfn u) : ((Nmat u)ᵀ).det ≠ 0 := by
  rw [Matrix.det_transpose]
  have hdet : (Nmat u).det = (√(Dfn u) / 2) * (√2 / √3) * (√3 / 2) := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Nmat, Matrix.det_fin_three, Fin.succAbove, Fin.succ, Fin.ext_iff]
    ring
  rw [hdet]
  positivity

private lemma Nmat_factor {u : ℝ} (hD : 0 < Dfn u) (z : Fin 4 → ℝ) :
    let x := (Nmat u)ᵀ.mulVec z
    dotProduct z ((Gmat u).mulVec z) = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ∧
    (Gmat u).mulVec z =
      ![(√(Dfn u) / 2) * (x 0 - cfn u * x 1),
        (1 / √3) * (√2 * x 1 - x 2),
        (1 / 2) * (√3 * x 2 - x 3),
        x 3] := by
  have hDsq : √(Dfn u) ^ 2 = Dfn u := Real.sq_sqrt hD.le
  have hDne : √(Dfn u) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_3 : √3 ^ 3 = 3 * √3 := by rw [show √3 ^ 3 = √3 ^ 2 * √3 by ring, h3sq]
  have h3_4 : √3 ^ 4 = 9 := by rw [show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, h3sq]; norm_num
  have h6sq : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h6_eq : √6 = √2 * √3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h3ne : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hcos2 : cos (2 * u) = 2 * cos u ^ 2 - 1 := Real.cos_two_mul u
  constructor
  · simp [Gmat, Nmat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    field_simp [h3ne]
    rw [h6_eq]
    ring_nf
    simp only [hDsq, h2sq, h3sq, h3_3, h3_4]
    dsimp only [Dfn]
    rw [hcos2]
    ring
  · ext i
    fin_cases i <;>
    · simp [Gmat, Nmat, cfn, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      try field_simp [hDne, h3ne]
      try rw [h6_eq]
      try ring_nf
      try simp only [hDsq, h2sq, h3sq, h3_3, h3_4]
      try dsimp only [Dfn]
      try rw [hcos2]
      try ring

private def Kset (c : ℝ) : Set (Fin 4 → ℝ) :=
  {x ∈ B4 | c * x 1 ≤ x 0 ∧ x 2 ≤ √2 * x 1 ∧ x 3 ≤ √3 * x 2 ∧ 0 ≤ x 3}

private lemma Vfn_eq_Kset {u : ℝ} (hD : 0 < Dfn u) :
    Vfn u = volume.real (Kset (cfn u)) / (π ^ 2 / 2) := by
  let f : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := ((Nmat u)ᵀ).toLin'
  have hf : LinearMap.det f ≠ 0 := by
    rw [LinearMap.det_toLin']; exact det_Nmat_transpose hD
  have hnum_set : {z : Fin 4 → ℝ | dotProduct z ((Gmat u).mulVec z) ≤ 1 ∧
      0 ≤ (Gmat u).mulVec z} = f ⁻¹' Kset (cfn u) := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Kset, B4, f, Matrix.toLin'_apply]
    obtain ⟨h1, h2⟩ := Nmat_factor hD z
    rw [h1, h2]
    have hDpos : 0 < √(Dfn u) / 2 := by positivity
    have h3pos : 0 < 1 / √3 := by positivity
    constructor
    · intro ⟨hball, hnn⟩
      refine ⟨hball, ?_, ?_, ?_, ?_⟩
      · have := hnn 0; simp at this; rcases mul_nonneg_iff.mp this with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
      · have := hnn 1; simp at this; exact this
      · have := hnn 2; simp at this; linarith
      · simpa using hnn 3
    · intro ⟨hball, hc0, hc1, hc2, hc3⟩
      refine ⟨hball, fun i => ?_⟩
      fin_cases i
      · simp; exact mul_nonneg hDpos.le (by linarith)
      · simp; linarith
      · simp; linarith
      · simpa using hc3
  have hden_set : {z : Fin 4 → ℝ | dotProduct z ((Gmat u).mulVec z) ≤ 1} = f ⁻¹' B4 := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_preimage, B4, f, Matrix.toLin'_apply]
    rw [(Nmat_factor hD z).1]
  rw [Vfn, hnum_set, hden_set, volume_real_ratio_preimage hf, volume_real_B4]

/-! ## Section 6: Differentiating `c ↦ volume.real (Kset c)` -/

private def Omega3 : Set (ℝ × (ℝ × ℝ)) :=
  {p | 0 ≤ p.2.2 ∧ p.2.2 ≤ √3 * p.2.1 ∧ p.2.1 ≤ √2 * p.1 ∧
       p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1}

private lemma measurableSet_Omega3 : MeasurableSet Omega3 := by
  have h1 : MeasurableSet {p : ℝ × (ℝ × ℝ) | 0 ≤ p.2.2} :=
    isClosed_le continuous_const (by fun_prop) |>.measurableSet
  have h2 : MeasurableSet {p : ℝ × (ℝ × ℝ) | p.2.2 ≤ √3 * p.2.1} :=
    isClosed_le (by fun_prop) (by fun_prop) |>.measurableSet
  have h3 : MeasurableSet {p : ℝ × (ℝ × ℝ) | p.2.1 ≤ √2 * p.1} :=
    isClosed_le (by fun_prop) (by fun_prop) |>.measurableSet
  have h4 : MeasurableSet {p : ℝ × (ℝ × ℝ) | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const |>.measurableSet
  exact h1.inter (h2.inter (h3.inter h4))

private lemma volume_Omega3_lt_top : volume Omega3 < ⊤ := by
  have hsub : Omega3 ⊆ Icc (-1) 1 ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
    intro ⟨x1, x2, x3⟩ ⟨_, _, _, hb⟩
    have h1 : x1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg x2, sq_nonneg x3]
    have h2 : x2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg x1, sq_nonneg x3]
    have h3 : x3 ^ 2 ≤ 1 := by nlinarith [sq_nonneg x1, sq_nonneg x2]
    exact ⟨abs_le.mp (abs_le_one_of_sq_le_one h1),
           abs_le.mp (abs_le_one_of_sq_le_one h2),
           abs_le.mp (abs_le_one_of_sq_le_one h3)⟩
  calc
    volume Omega3 ≤ volume (Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
      measure_mono hsub
    _ < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_Icc]
      norm_num

private noncomputable def Rrad (p : ℝ × (ℝ × ℝ)) : ℝ :=
  √(1 - p.1 ^ 2 - p.2.1 ^ 2 - p.2.2 ^ 2)

private lemma continuous_Rrad : Continuous Rrad := by
  unfold Rrad; fun_prop

private lemma volume_real_Kset_eq_integral {c : ℝ} (hc : 0 < c) :
    volume.real (Kset c) =
      ∫ p in Omega3, max 0 (Rrad p - c * p.1) := by
  have hKm : MeasurableSet (Kset c) := by
    have h1 : MeasurableSet {x : Fin 4 → ℝ | c * x 1 ≤ x 0} :=
      isClosed_le (by fun_prop) (by fun_prop) |>.measurableSet
    have h2 : MeasurableSet {x : Fin 4 → ℝ | x 2 ≤ √2 * x 1} :=
      isClosed_le (by fun_prop) (by fun_prop) |>.measurableSet
    have h3 : MeasurableSet {x : Fin 4 → ℝ | x 3 ≤ √3 * x 2} :=
      isClosed_le (by fun_prop) (by fun_prop) |>.measurableSet
    have h4 : MeasurableSet {x : Fin 4 → ℝ | 0 ≤ x 3} :=
      isClosed_le continuous_const (by fun_prop) |>.measurableSet
    exact measurableSet_B4.inter (h1.inter (h2.inter (h3.inter h4)))
  have hKfin : volume (Kset c) < ⊤ :=
    lt_of_le_of_lt (measure_mono fun x hx => hx.1) volume_B4_lt_top
  have hvol_eq : volume.real (Kset c) =
      ∫ q : ℝ × (ℝ × (ℝ × ℝ)),
        (if q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 ≤ 1 ∧
            c * q.2.1 ≤ q.1 ∧ q.2.2.1 ≤ √2 * q.2.1 ∧ q.2.2.2 ≤ √3 * q.2.2.1 ∧ 0 ≤ q.2.2.2
         then (1 : ℝ) else 0) := by
    have h1 : volume.real (Kset c) = ∫ x : Fin 4 → ℝ, (Kset c).indicator (fun _ => (1 : ℝ)) x := by
      rw [MeasureTheory.integral_indicator_const _ hKm, smul_eq_mul, mul_one]
    rw [h1]
    have h2 := mp_e4.integral_comp' (g := fun q : ℝ × (ℝ × (ℝ × ℝ)) =>
      if q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 ≤ 1 ∧
         c * q.2.1 ≤ q.1 ∧ q.2.2.1 ≤ √2 * q.2.1 ∧ q.2.2.2 ≤ √3 * q.2.2.1 ∧ 0 ≤ q.2.2.2
      then (1 : ℝ) else 0)
    rw [← h2]
    apply MeasureTheory.integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [Set.indicator, Kset, B4, e4_apply, Set.mem_setOf_eq]
  rw [hvol_eq]
  have hint : Integrable (fun q : ℝ × (ℝ × (ℝ × ℝ)) =>
      if q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 ≤ 1 ∧
         c * q.2.1 ≤ q.1 ∧ q.2.2.1 ≤ √2 * q.2.1 ∧ q.2.2.2 ≤ √3 * q.2.2.1 ∧ 0 ≤ q.2.2.2
      then (1 : ℝ) else 0) (volume.prod volume) := by
    have h := (integrable_indicator_iff hKm).mpr (integrableOn_const (C := (1 : ℝ)) (hs := hKfin.ne))
    have h' := (mp_e4.symm.integrable_comp_emb e4.symm.measurableEmbedding).mpr h
    rw [← Measure.volume_eq_prod]
    refine h'.congr (Eventually.of_forall fun q => ?_)
    rcases q with ⟨a, b, d, e⟩
    simp [Function.comp, e4_symm_apply, Set.indicator, Kset, B4]
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint]
  rw [← MeasureTheory.integral_indicator measurableSet_Omega3]
  congr 1; ext p
  by_cases hp : p ∈ Omega3
  · rw [Set.indicator_of_mem hp]
    obtain ⟨hp3, hp23, hp12, hpball⟩ := hp
    have hp1nn : 0 ≤ p.1 := by
      have h3pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
      have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
      have hp2nn : 0 ≤ p.2.1 := by nlinarith
      nlinarith
    have hRnn : 0 ≤ Rrad p := Real.sqrt_nonneg _
    have hRsq : (Rrad p) ^ 2 = 1 - p.1 ^ 2 - p.2.1 ^ 2 - p.2.2 ^ 2 :=
      Real.sq_sqrt (by linarith)
    have hslice : (fun x0 : ℝ =>
        if x0 ^ 2 + p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1 ∧
           c * p.1 ≤ x0 ∧ p.2.1 ≤ √2 * p.1 ∧ p.2.2 ≤ √3 * p.2.1 ∧ 0 ≤ p.2.2
        then (1 : ℝ) else 0) =
        (Icc (c * p.1) (Rrad p)).indicator (fun _ => (1 : ℝ)) := by
      ext x0
      simp only [Set.indicator, Set.mem_Icc]
      have hiff : (x0 ^ 2 + p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1 ∧
          c * p.1 ≤ x0 ∧ p.2.1 ≤ √2 * p.1 ∧ p.2.2 ≤ √3 * p.2.1 ∧ 0 ≤ p.2.2) ↔
          (c * p.1 ≤ x0 ∧ x0 ≤ Rrad p) := by
        constructor
        · intro ⟨hb, hcx, _, _, _⟩
          refine ⟨hcx, ?_⟩
          have hx0nn : 0 ≤ x0 := le_trans (mul_nonneg hc.le hp1nn) hcx
          rw [← sq_le_sq₀ hx0nn hRnn, hRsq]
          linarith
        · intro ⟨hcx, hxR⟩
          have hx0nn : 0 ≤ x0 := le_trans (mul_nonneg hc.le hp1nn) hcx
          have hsq : x0 ^ 2 ≤ (Rrad p) ^ 2 := (sq_le_sq₀ hx0nn hRnn).mpr hxR
          rw [hRsq] at hsq
          exact ⟨by linarith, hcx, hp12, hp23, hp3⟩
      by_cases h : x0 ^ 2 + p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1 ∧
          c * p.1 ≤ x0 ∧ p.2.1 ≤ √2 * p.1 ∧ p.2.2 ≤ √3 * p.2.1 ∧ 0 ≤ p.2.2
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]
    rw [hslice, MeasureTheory.integral_indicator_const _ measurableSet_Icc,
        smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc]
    by_cases hle : 0 ≤ Rrad p - c * p.1
    · rw [ENNReal.toReal_ofReal hle, max_eq_right hle]
    · push_neg at hle
      rw [ENNReal.ofReal_of_nonpos hle.le, ENNReal.toReal_zero, max_eq_left hle.le]
  · rw [Set.indicator_of_notMem hp]
    have hzero : ∀ x0 : ℝ, ¬ (x0 ^ 2 + p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1 ∧
        c * p.1 ≤ x0 ∧ p.2.1 ≤ √2 * p.1 ∧ p.2.2 ≤ √3 * p.2.1 ∧ 0 ≤ p.2.2) := by
      intro x0 ⟨hb, _, h12, h23, h3⟩
      exact hp ⟨h3, h23, h12, by nlinarith [sq_nonneg x0]⟩
    simp [hzero]

private lemma volume_surface_zero {c : ℝ} (hc : 0 < c) :
    volume {p ∈ Omega3 | Rrad p = c * p.1} = 0 := by
  let S : Set (ℝ × (ℝ × ℝ)) := {p ∈ Omega3 | Rrad p = c * p.1}
  have hSm : MeasurableSet S :=
    measurableSet_Omega3.inter
      (isClosed_eq continuous_Rrad (by fun_prop)).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hSm]
  have hzero : ∀ q : ℝ × ℝ, volume ((fun x1 => (x1, q)) ⁻¹' S) = 0 := by
    intro ⟨x2, x3⟩
    have hsub : (fun x1 => (x1, (x2, x3))) ⁻¹' S ⊆ {√((1 - x2 ^ 2 - x3 ^ 2) / (1 + c ^ 2))} := by
      intro x1 hx1
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx1 ⊢
      obtain ⟨⟨h3, h23, h12, hb⟩, heq⟩ := hx1
      have hx1nn : 0 ≤ x1 := by
        have h3pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
        have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
        have : 0 ≤ x2 := by nlinarith
        nlinarith
      have hsq : (Rrad (x1, (x2, x3))) ^ 2 = (c * x1) ^ 2 := by rw [heq]
      rw [Rrad, Real.sq_sqrt (by linarith)] at hsq
      have hx1sq : x1 ^ 2 = (1 - x2 ^ 2 - x3 ^ 2) / (1 + c ^ 2) := by
        rw [eq_div_iff (by positivity : (1 + c ^ 2 : ℝ) ≠ 0)]
        linarith
      rw [← hx1sq, Real.sqrt_sq hx1nn]
    exact measure_mono_null hsub (measure_singleton _)
  simp [hzero]

private lemma hasDerivAt_volume_Kset {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun t => volume.real (Kset t))
      (- ∫ p in Omega3, if c * p.1 ≤ Rrad p then p.1 else 0) c := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hnhds : ∀ᶠ t in 𝓝[≠] c, 0 < t :=
    nhdsWithin_le_nhds (Ioi_mem_nhds hc)
  -- Show `|slope (volume.real ∘ Kset) c t - (-J)| ≤ ∫ p in Omega3, if |Rrad p - c * p.1| ≤ |t - c| * p.1 then p.1 else 0`
  have hbound : ∀ᶠ t in 𝓝[≠] c,
      ‖slope (fun s => volume.real (Kset s)) c t -
        (- ∫ p in Omega3, if c * p.1 ≤ Rrad p then p.1 else 0)‖ ≤
      ∫ p in Omega3, if |Rrad p - c * p.1| ≤ |t - c| * p.1 then p.1 else 0 := by
    filter_upwards [hnhds, self_mem_nhdsWithin] with t ht hne
    have hne' : t - c ≠ 0 := sub_ne_zero.mpr hne
    rw [slope_def_field, volume_real_Kset_eq_integral ht, volume_real_Kset_eq_integral hc]
    have hint_t : IntegrableOn (fun p => max 0 (Rrad p - t * p.1)) Omega3 volume := by
      refine Integrable.mono' (g := fun _ => (1 : ℝ))
        (integrableOn_const (hs := volume_Omega3_lt_top.ne))
        (Continuous.aestronglyMeasurable (continuous_const.max (continuous_Rrad.sub (continuous_const.mul continuous_fst)))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Omega3] with p hp
      have hp1nn : 0 ≤ p.1 := by
        have h3pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
        have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
        have hp2nn : 0 ≤ p.2.1 := by nlinarith [hp.1, hp.2.1]
        nlinarith [hp2nn, hp.2.2.1]
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      apply max_le (by norm_num)
      have hRle : Rrad p ≤ 1 := by
        rw [Rrad, Real.sqrt_le_one]; nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
      nlinarith [mul_nonneg ht.le hp1nn]
    have hint_c : IntegrableOn (fun p => max 0 (Rrad p - c * p.1)) Omega3 volume := by
      refine Integrable.mono' (g := fun _ => (1 : ℝ))
        (integrableOn_const (hs := volume_Omega3_lt_top.ne))
        (Continuous.aestronglyMeasurable (continuous_const.max (continuous_Rrad.sub (continuous_const.mul continuous_fst)))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Omega3] with p hp
      have hp1nn : 0 ≤ p.1 := by
        have h3pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
        have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
        have hp2nn : 0 ≤ p.2.1 := by nlinarith [hp.1, hp.2.1]
        nlinarith [hp2nn, hp.2.2.1]
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      apply max_le (by norm_num)
      have hRle : Rrad p ≤ 1 := by
        rw [Rrad, Real.sqrt_le_one]; nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
      nlinarith [mul_nonneg hc.le hp1nn]
    have hint_J : IntegrableOn (fun p => if c * p.1 ≤ Rrad p then p.1 else 0) Omega3 volume := by
      have hm : MeasurableSet {p : ℝ × (ℝ × ℝ) | c * p.1 ≤ Rrad p} :=
        isClosed_le (continuous_const.mul continuous_fst) continuous_Rrad |>.measurableSet
      refine Integrable.mono' (g := fun _ => (1 : ℝ))
        (integrableOn_const (hs := volume_Omega3_lt_top.ne))
        ((Measurable.ite hm (by fun_prop) measurable_const).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Omega3] with p hp
      split_ifs
      · rw [Real.norm_eq_abs]; exact abs_le_one_of_sq_le_one
          (by nlinarith [hp.2.2.2, sq_nonneg p.2.1, sq_nonneg p.2.2])
      · simp
    have hint_err : IntegrableOn (fun p => if |Rrad p - c * p.1| ≤ |t - c| * p.1 then p.1 else 0) Omega3 volume := by
      have hm : MeasurableSet {p : ℝ × (ℝ × ℝ) | |Rrad p - c * p.1| ≤ |t - c| * p.1} :=
        isClosed_le (continuous_Rrad.sub (continuous_const.mul continuous_fst)).abs (continuous_const.mul continuous_fst) |>.measurableSet
      refine Integrable.mono' (g := fun _ => (1 : ℝ))
        (integrableOn_const (hs := volume_Omega3_lt_top.ne))
        ((Measurable.ite hm (by fun_prop) measurable_const).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Omega3] with p hp
      split_ifs
      · rw [Real.norm_eq_abs]; exact abs_le_one_of_sq_le_one
          (by nlinarith [hp.2.2.2, sq_nonneg p.2.1, sq_nonneg p.2.2])
      · simp
    have hcombine :
        (∫ p in Omega3, max 0 (Rrad p - t * p.1)) - (∫ p in Omega3, max 0 (Rrad p - c * p.1)) =
        ∫ p in Omega3, (max 0 (Rrad p - t * p.1) - max 0 (Rrad p - c * p.1)) :=
      (MeasureTheory.integral_sub hint_t hint_c).symm
    have hint_diff : IntegrableOn
        (fun p => (max 0 (Rrad p - t * p.1) - max 0 (Rrad p - c * p.1)) / (t - c)) Omega3 volume :=
      (hint_t.sub hint_c).div_const (t - c)
    rw [hcombine, ← MeasureTheory.integral_div, sub_neg_eq_add,
        ← MeasureTheory.integral_add hint_diff hint_J]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine MeasureTheory.integral_mono_ae (hint_diff.add hint_J).norm hint_err ?_
    filter_upwards [ae_restrict_mem measurableSet_Omega3] with p hp
    have hp1nn : 0 ≤ p.1 := by
      have h3pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
      have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
      have hp2nn : 0 ≤ p.2.1 := by nlinarith [hp.1, hp.2.1]
      nlinarith [hp2nn, hp.2.2.1]
    rw [Real.norm_eq_abs]
    by_cases hstrip : |Rrad p - c * p.1| ≤ |t - c| * p.1
    · rw [if_pos hstrip]
      -- In the transition strip, `(max 0 (R - t x) - max 0 (R - c x)) / (t - c) ∈ [-x, 0]`!
      have hlip : |(max 0 (Rrad p - t * p.1) - max 0 (Rrad p - c * p.1)) / (t - c) +
          (if c * p.1 ≤ Rrad p then p.1 else 0)| ≤ p.1 := by
        have hdiff_le : |max 0 (Rrad p - t * p.1) - max 0 (Rrad p - c * p.1)| ≤ |t - c| * p.1 := by
          have h1 : |max 0 (Rrad p - t * p.1) - max 0 (Rrad p - c * p.1)| ≤
              |(Rrad p - t * p.1) - (Rrad p - c * p.1)| := by
            rcases le_total 0 (Rrad p - t * p.1) with h1' | h1' <;>
            rcases le_total 0 (Rrad p - c * p.1) with h2' | h2'
            · rw [max_eq_right h1', max_eq_right h2']
            · rw [max_eq_right h1', max_eq_left h2', sub_zero, abs_of_nonneg h1']
              exact le_trans (by linarith) (le_abs_self _)
            · rw [max_eq_left h1', max_eq_right h2', zero_sub, abs_neg, abs_of_nonneg h2']
              exact le_trans (by linarith) (neg_le_abs _)
            · rw [max_eq_left h1', max_eq_left h2', sub_self, abs_zero]; exact abs_nonneg _
          have h2 : (Rrad p - t * p.1) - (Rrad p - c * p.1) = -(t - c) * p.1 := by ring
          rw [h2, abs_mul, abs_neg, abs_of_nonneg hp1nn] at h1
          exact h1
        have hsign : (max 0 (Rrad p - t * p.1) - max 0 (Rrad p - c * p.1)) / (t - c) ≤ 0 := by
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · apply div_nonpos_of_nonneg_of_nonpos _ hlt.le
            have : Rrad p - c * p.1 ≤ Rrad p - t * p.1 := by nlinarith
            linarith [max_le_max_left 0 this]
          · apply div_nonpos_of_nonpos_of_nonneg _ hgt.le
            have : Rrad p - t * p.1 ≤ Rrad p - c * p.1 := by nlinarith
            linarith [max_le_max_left 0 this]
        have hge : -p.1 ≤ (max 0 (Rrad p - t * p.1) - max 0 (Rrad p - c * p.1)) / (t - c) := by
          have hdiv : |(max 0 (Rrad p - t * p.1) - max 0 (Rrad p - c * p.1)) / (t - c)| ≤ p.1 := by
            rw [abs_div, div_le_iff₀ (abs_pos.mpr hne')]
            linarith
          exact (abs_le.mp hdiv).1
        split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact hlip
    · rw [if_neg hstrip]
      push_neg at hstrip
      by_cases hcR : c * p.1 ≤ Rrad p
      · have htR : t * p.1 ≤ Rrad p := by
          have h1 : |t - c| * p.1 < Rrad p - c * p.1 := by
            rw [abs_of_nonneg (show 0 ≤ Rrad p - c * p.1 by linarith)] at hstrip
            exact hstrip
          have h2 : (t - c) * p.1 ≤ |t - c| * p.1 := by
            nlinarith [le_abs_self (t - c)]
          linarith
        rw [if_pos hcR, max_eq_right (by linarith), max_eq_right (by linarith)]
        have hcalc : (Rrad p - t * p.1 - (Rrad p - c * p.1)) / (t - c) + p.1 = 0 := by
          field_simp [hne']; ring
        rw [hcalc, abs_zero]
      · push_neg at hcR
        have htR : Rrad p < t * p.1 := by
          have h1 : |t - c| * p.1 < c * p.1 - Rrad p := by
            have := abs_of_neg (show Rrad p - c * p.1 < 0 by linarith)
            linarith
          have h2 : (c - t) * p.1 ≤ |t - c| * p.1 := by
            have : c - t ≤ |t - c| := by rw [abs_sub_comm]; exact le_abs_self _
            nlinarith
          linarith
        rw [if_neg (not_le.mpr hcR), max_eq_left (by linarith), max_eq_left (by linarith)]
        simp
  -- Show the upper-bound integral tends to `0` by dominated convergence!
  have htend : Tendsto (fun t => ∫ p in Omega3, if |Rrad p - c * p.1| ≤ |t - c| * p.1 then p.1 else 0)
      (𝓝[≠] c) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _p in Omega3, (0 : ℝ) := by simp
    rw [h0]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      ?_ ?_ (integrableOn_const (hs := volume_Omega3_lt_top.ne)) ?_
    · refine Eventually.of_forall fun t => ?_
      have hm : MeasurableSet {p : ℝ × (ℝ × ℝ) | |Rrad p - c * p.1| ≤ |t - c| * p.1} :=
        isClosed_le (continuous_Rrad.sub (continuous_const.mul continuous_fst)).abs (continuous_const.mul continuous_fst) |>.measurableSet
      exact (Measurable.ite hm (by fun_prop) measurable_const).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ?_
      filter_upwards [ae_restrict_mem measurableSet_Omega3] with p hp
      split_ifs
      · rw [Real.norm_eq_abs]; exact abs_le_one_of_sq_le_one
          (by nlinarith [hp.2.2.2, sq_nonneg p.2.1, sq_nonneg p.2.2])
      · simp
    · -- Pointwise convergence a.e. on `Omega3` (everywhere except `{Rrad p = c * p.1}`)
      have hae : ∀ᵐ p ∂(volume.restrict Omega3), Rrad p ≠ c * p.1 := by
        rw [ae_restrict_iff' measurableSet_Omega3]
        have hnull : volume {p : ℝ × (ℝ × ℝ) | p ∈ Omega3 ∧ Rrad p = c * p.1} = 0 :=
          volume_surface_zero hc
        filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp hpO heq
        exact hp ⟨hpO, heq⟩
      filter_upwards [hae] with p hne_p
      have hpos : 0 < |Rrad p - c * p.1| := abs_pos.mpr (sub_ne_zero.mpr hne_p)
      refine tendsto_const_nhds.congr' ?_
      have hsmall : ∀ᶠ t in 𝓝[≠] c, |t - c| * |p.1| < |Rrad p - c * p.1| := by
        have hcont : Continuous (fun t : ℝ => |t - c| * |p.1|) := by fun_prop
        have h0' : |c - c| * |p.1| < |Rrad p - c * p.1| := by simpa using hpos
        exact nhdsWithin_le_nhds (hcont.continuousAt.eventually (gt_mem_nhds h0'))
      filter_upwards [hsmall] with t ht
      have hnot : ¬ (|Rrad p - c * p.1| ≤ |t - c| * p.1) := by
        have : |t - c| * p.1 ≤ |t - c| * |p.1| :=
          mul_le_mul_of_nonneg_left (le_abs_self p.1) (abs_nonneg _)
        linarith
      simp [hnot]
  exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' hbound htend)

/-! ## Section 7: Exact closed-form evaluation of `J(c)` via rectangular Fubini -/

private lemma integral_t2_formula {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∫ t in (0 : ℝ)..√2, t / (A + B * t ^ 2) ^ 2 = 1 / (A * (A + 2 * B)) := by
  let F : ℝ → ℝ := fun t => -1 / (2 * B * (A + B * t ^ 2))
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) √2, HasDerivAt F (t / (A + B * t ^ 2) ^ 2) t := by
    intro t _
    have hden : 0 < A + B * t ^ 2 := by positivity
    have h1 : HasDerivAt (fun x => A + B * x ^ 2) (2 * B * t) t := by
      refine ((hasDerivAt_const t A).add ((hasDerivAt_pow 2 t).const_mul B)).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun x => 2 * B * (A + B * x ^ 2)) (2 * B * (2 * B * t)) t :=
      h1.const_mul (2 * B)
    have h3 : HasDerivAt F (-1 * (-(2 * B * (2 * B * t)) / (2 * B * (A + B * t ^ 2)) ^ 2)) t := by
      have hinv := (h2.inv (by positivity)).const_mul (-1 : ℝ)
      have hfeq : (fun y : ℝ => -1 * (fun x => 2 * B * (A + B * x ^ 2))⁻¹ y) = F := by
        ext y; simp [F, div_eq_mul_inv]
      rw [hfeq] at hinv
      exact hinv.congr_deriv (by ring)
    refine h3.congr_deriv ?_
    field_simp [hB.ne', hden.ne']
  have hint : IntervalIntegrable (fun t => t / (A + B * t ^ 2) ^ 2) volume 0 √2 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_id
    · exact ((continuous_const.add (continuous_const.mul (continuous_pow 2))).pow 2).continuousOn
    · intro t _; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [h2]
  field_simp [hA.ne', hB.ne', (show A + 2 * B ≠ 0 by positivity)]
  ring

private lemma integral_w_formula {K : ℝ} (hK : 0 < K) :
    ∫ w in (0 : ℝ)..√3, 1 / (K + 2 * w ^ 2) =
      arctan (√6 / √K) / √(2 * K) := by
  let F : ℝ → ℝ := fun w => arctan (√2 * w / √K) / √(2 * K)
  have h2K : 0 < 2 * K := by positivity
  have hKsq : √K ^ 2 = K := Real.sq_sqrt hK.le
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2K_eq : √(2 * K) = √2 * √K := Real.sqrt_mul (by norm_num) K
  have hderiv : ∀ w ∈ uIcc (0 : ℝ) √3, HasDerivAt F (1 / (K + 2 * w ^ 2)) w := by
    intro w _
    have h1 : HasDerivAt (fun x => √2 * x / √K) (√2 / √K) w := by
      refine (((hasDerivAt_id w).const_mul √2).div_const √K).congr_deriv ?_
      ring
    have h2 := (Real.hasDerivAt_arctan (√2 * w / √K)).comp w h1
    have h3 := h2.div_const √(2 * K)
    refine h3.congr_deriv ?_
    rw [h2K_eq]
    have h2ne : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hKne : √K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
    have hden : K + 2 * w ^ 2 ≠ 0 := by positivity
    field_simp [h2ne, hKne, hden]
    ring_nf
    rw [hKsq, h2sq]
    ring
  have hint : IntervalIntegrable (fun w => 1 / (K + 2 * w ^ 2)) volume 0 √3 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · exact (continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousOn
    · intro w _; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have h6 : √2 * √3 = √6 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  simp [h6]

private lemma eval_J_integral {c : ℝ} (hc : 0 < c) :
    (∫ p in Omega3, if c * p.1 ≤ Rrad p then p.1 else 0) =
      (1 / (4 * (1 + c ^ 2) * √(2 * (3 + c ^ 2)))) * arctan (√6 / √(3 + c ^ 2)) := by
  classical
  let g : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    if p ∈ Omega3 ∧ c * p.1 ≤ Rrad p then p.1 else 0
  have hstart : (∫ p in Omega3, if c * p.1 ≤ Rrad p then p.1 else 0) = ∫ p, g p := by
    rw [← MeasureTheory.integral_indicator measurableSet_Omega3]
    congr 1; ext p
    by_cases hp : p ∈ Omega3 <;> simp [Set.indicator, hp, g]
  rw [hstart]
  have hint_g : Integrable g volume := by
    have hm : MeasurableSet {p : ℝ × (ℝ × ℝ) | p ∈ Omega3 ∧ c * p.1 ≤ Rrad p} :=
      measurableSet_Omega3.inter (isClosed_le (by fun_prop) continuous_Rrad).measurableSet
    refine Integrable.mono' (g := Omega3.indicator (fun _ => (1 : ℝ)))
      ((integrable_indicator_iff measurableSet_Omega3).mpr
        (integrableOn_const (C := (1 : ℝ)) (hs := volume_Omega3_lt_top.ne)))
      ((Measurable.ite hm (by fun_prop) measurable_const).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun p => ?_
    by_cases hp : p ∈ Omega3
    · rw [Set.indicator_of_mem hp]
      by_cases hcond : c * p.1 ≤ Rrad p
      · simp only [g, hp, hcond, and_self, ↓reduceIte, Real.norm_eq_abs]
        exact abs_le_one_of_sq_le_one
          (by nlinarith [hp.2.2.2, sq_nonneg p.2.1, sq_nonneg p.2.2])
      · simp [g, hp, hcond]
    · simp [Set.indicator_of_notMem hp, g, hp]
  rw [Measure.volume_eq_prod] at hint_g
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_g]
  -- Evaluate the inner 2D integral for each `x1 : ℝ`
  have hinner2 : ∀ x1 : ℝ,
      (∫ q : ℝ × ℝ, g (x1, q)) =
      if x1 ∈ Ioc (0 : ℝ) 1 then
        ∫ t2 in (0 : ℝ)..√2, ∫ w in (0 : ℝ)..√3,
          (if x1 ^ 2 * (1 + c ^ 2 + (1 + w ^ 2) * t2 ^ 2) ≤ 1 then x1 ^ 3 * t2 else 0)
      else 0 := by
    intro x1
    by_cases hx1 : x1 ∈ Ioc (0 : ℝ) 1
    · rw [if_pos hx1]
      have hx1pos : 0 < x1 := hx1.1
      have hint_q : Integrable (fun q : ℝ × ℝ => g (x1, q)) volume := by
        let S : Set (ℝ × ℝ) := {q | (x1, q) ∈ Omega3 ∧ c * x1 ≤ Rrad (x1, q)}
        have hSm : MeasurableSet S :=
          (measurableSet_Omega3.inter
            (isClosed_le (by fun_prop : Continuous fun p : ℝ × (ℝ × ℝ) => c * p.1) continuous_Rrad).measurableSet).preimage
            (measurable_const.prodMk measurable_id)
        have hSfin : volume S < ⊤ := by
          have hsub : S ⊆ Icc (-1) 1 ×ˢ Icc (-1) 1 := by
            intro ⟨x2, x3⟩ ⟨hp, _⟩
            have h2 : x2 ^ 2 ≤ 1 := by nlinarith [hp.2.2.2, sq_nonneg x1, sq_nonneg x3]
            have h3 : x3 ^ 2 ≤ 1 := by nlinarith [hp.2.2.2, sq_nonneg x1, sq_nonneg x2]
            exact ⟨abs_le.mp (abs_le_one_of_sq_le_one h2),
                   abs_le.mp (abs_le_one_of_sq_le_one h3)⟩
          calc
            volume S ≤ volume (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := measure_mono hsub
            _ < ⊤ := by
              rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
              norm_num
        have hi := (integrable_indicator_iff hSm).mpr (integrableOn_const (C := x1) (hs := hSfin.ne))
        exact hi.congr (Eventually.of_forall fun q => by simp [Set.indicator, S, g])
      rw [Measure.volume_eq_prod] at hint_q
      rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_q]
      -- Innermost `x3` integral for each `x2`
      have hinner1 : ∀ x2 : ℝ,
          (∫ x3 : ℝ, g (x1, (x2, x3))) =
          if x2 ∈ Ioc (0 : ℝ) (√2 * x1) then
            x2 * ∫ w in (0 : ℝ)..√3,
              (if x1 ^ 2 * (1 + c ^ 2) + x2 ^ 2 * (1 + w ^ 2) ≤ 1 then x1 else 0)
          else 0 := by
        intro x2
        by_cases hx2 : x2 ∈ Ioc (0 : ℝ) (√2 * x1)
        · rw [if_pos hx2]
          have hx2pos : 0 < x2 := hx2.1
          have hcongr_x3 : ∀ x3 : ℝ, g (x1, (x2, x3)) =
              (Icc (0 : ℝ) (√3 * x2)).indicator
                (fun x3 => if x1 ^ 2 * (1 + c ^ 2) + x2 ^ 2 + x3 ^ 2 ≤ 1 then x1 else 0) x3 := by
            intro x3
            by_cases h3 : x3 ∈ Icc (0 : ℝ) (√3 * x2)
            · rw [Set.indicator_of_mem h3]
              have hiff : ((x1, (x2, x3)) ∈ Omega3 ∧ c * x1 ≤ Rrad (x1, (x2, x3))) ↔
                  x1 ^ 2 * (1 + c ^ 2) + x2 ^ 2 + x3 ^ 2 ≤ 1 := by
                constructor
                · intro ⟨⟨_, _, _, hb⟩, hcx⟩
                  have hsq : (c * x1) ^ 2 ≤ (Rrad (x1, (x2, x3))) ^ 2 :=
                    (sq_le_sq₀ (mul_nonneg hc.le hx1pos.le) (Real.sqrt_nonneg _)).mpr hcx
                  rw [Rrad, Real.sq_sqrt (by linarith)] at hsq
                  linarith
                · intro hle
                  have hb : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 ≤ 1 := by nlinarith [sq_nonneg c, sq_nonneg x1]
                  refine ⟨⟨h3.1, h3.2, hx2.2, hb⟩, ?_⟩
                  rw [Rrad, Real.le_sqrt (mul_nonneg hc.le hx1pos.le) (by linarith)]
                  linarith
              by_cases h : x1 ^ 2 * (1 + c ^ 2) + x2 ^ 2 + x3 ^ 2 ≤ 1
              · simp [g, h, hiff.mpr h]
              · simp [g, h, mt hiff.mp h]
            · rw [Set.indicator_of_notMem h3]
              have hnot : ¬ ((x1, (x2, x3)) ∈ Omega3 ∧ c * x1 ≤ Rrad (x1, (x2, x3))) := fun ⟨hp, _⟩ =>
                h3 ⟨hp.1, hp.2.1⟩
              simp [g, hnot]
          simp_rw [hcongr_x3]
          rw [MeasureTheory.integral_indicator measurableSet_Icc,
              MeasureTheory.integral_Icc_eq_integral_Ioc,
              ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ √3 * x2)]
          have hsub := intervalIntegral.integral_comp_mul_left
            (fun x3 => if x1 ^ 2 * (1 + c ^ 2) + x2 ^ 2 + x3 ^ 2 ≤ 1 then x1 else 0)
            hx2pos.ne' (a := 0) (b := √3)
          rw [mul_zero, mul_comm x2 √3] at hsub
          have hmul := congrArg (fun z => x2 * z) hsub
          dsimp only [smul_eq_mul] at hmul
          rw [← mul_assoc, mul_inv_cancel₀ hx2pos.ne', one_mul] at hmul
          rw [← hmul]
          congr 1
          apply intervalIntegral.integral_congr
          intro w _
          dsimp only
          have heq : x1 ^ 2 * (1 + c ^ 2) + x2 ^ 2 + (x2 * w) ^ 2 =
              x1 ^ 2 * (1 + c ^ 2) + x2 ^ 2 * (1 + w ^ 2) := by ring
          rw [heq]
        · rw [if_neg hx2]
          by_cases hx2_0 : x2 = 0
          · -- When `x2 = 0`, `0 ≤ x3 ≤ √3 * 0 = 0`, so `g = 0` a.e.!
            subst hx2_0
            apply MeasureTheory.integral_eq_zero_of_ae
            filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x3 hx3
            have hnot : ¬ ((x1, ((0 : ℝ), x3)) ∈ Omega3 ∧ c * x1 ≤ Rrad (x1, ((0 : ℝ), x3))) := by
              intro ⟨hp, _⟩
              have : x3 = 0 := le_antisymm (by simpa using hp.2.1) hp.1
              exact hx3 this
            simp [g, hnot]
          · have hzero : ∀ x3 : ℝ, g (x1, (x2, x3)) = 0 := by
              intro x3
              have hnot : ¬ ((x1, (x2, x3)) ∈ Omega3 ∧ c * x1 ≤ Rrad (x1, (x2, x3))) := by
                intro ⟨hp, _⟩
                have h3pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
                have hx2nn : 0 ≤ x2 := by nlinarith [hp.1, hp.2.1]
                exact hx2 ⟨lt_of_le_of_ne hx2nn (Ne.symm hx2_0), hp.2.2.1⟩
              simp [g, hnot]
            simp [hzero]
      simp_rw [hinner1]
      have heq_ind : (fun x2 : ℝ => if x2 ∈ Ioc (0 : ℝ) (√2 * x1) then
          x2 * ∫ w in (0 : ℝ)..√3,
            (if x1 ^ 2 * (1 + c ^ 2) + x2 ^ 2 * (1 + w ^ 2) ≤ 1 then x1 else 0)
        else 0) =
        (Ioc (0 : ℝ) (√2 * x1)).indicator (fun x2 =>
          x2 * ∫ w in (0 : ℝ)..√3,
            (if x1 ^ 2 * (1 + c ^ 2) + x2 ^ 2 * (1 + w ^ 2) ≤ 1 then x1 else 0)) := by
        ext x2; simp [Set.indicator]
      rw [heq_ind, MeasureTheory.integral_indicator measurableSet_Ioc,
          ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ √2 * x1)]
      have hsub := intervalIntegral.integral_comp_mul_left
        (fun x2 => x2 * ∫ w in (0 : ℝ)..√3,
          (if x1 ^ 2 * (1 + c ^ 2) + x2 ^ 2 * (1 + w ^ 2) ≤ 1 then x1 else 0))
        hx1pos.ne' (a := 0) (b := √2)
      rw [mul_zero, mul_comm x1 √2] at hsub
      have hmul := congrArg (fun z => x1 * z) hsub
      dsimp only [smul_eq_mul] at hmul
      rw [← mul_assoc, mul_inv_cancel₀ hx1pos.ne', one_mul] at hmul
      rw [← hmul, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t2 _
      dsimp only
      rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro w _
      dsimp only
      have heq : x1 ^ 2 * (1 + c ^ 2) + (x1 * t2) ^ 2 * (1 + w ^ 2) =
          x1 ^ 2 * (1 + c ^ 2 + (1 + w ^ 2) * t2 ^ 2) := by ring
      rw [heq]
      split_ifs <;> ring
    · rw [if_neg hx1]
      by_cases hx1_0 : x1 = 0
      · subst hx1_0
        have hzero : ∀ q : ℝ × ℝ, g (0, q) = 0 := by intro q; simp [g]
        simp [hzero]
      · have hzero : ∀ q : ℝ × ℝ, g (x1, q) = 0 := by
          intro ⟨x2, x3⟩
          have hnot : ¬ ((x1, (x2, x3)) ∈ Omega3 ∧ c * x1 ≤ Rrad (x1, (x2, x3))) := by
            intro ⟨hp, _⟩
            have h3pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
            have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
            have hx2nn : 0 ≤ x2 := by nlinarith [hp.1, hp.2.1]
            have hx1nn : 0 ≤ x1 := by nlinarith [hx2nn, hp.2.2.1]
            have hx1le : x1 ≤ 1 := by nlinarith [hp.2.2.2, sq_nonneg x2, sq_nonneg x3]
            exact hx1 ⟨lt_of_le_of_ne hx1nn (Ne.symm hx1_0), hx1le⟩
          simp [g, hnot]
        simp [hzero]
  simp_rw [hinner2]
  have heq_x1 : (fun x1 : ℝ => if x1 ∈ Ioc (0 : ℝ) 1 then
      ∫ t2 in (0 : ℝ)..√2, ∫ w in (0 : ℝ)..√3,
        (if x1 ^ 2 * (1 + c ^ 2 + (1 + w ^ 2) * t2 ^ 2) ≤ 1 then x1 ^ 3 * t2 else 0)
    else 0) =
    (Ioc (0 : ℝ) 1).indicator (fun x1 =>
      ∫ t2 in (0 : ℝ)..√2, ∫ w in (0 : ℝ)..√3,
        (if x1 ^ 2 * (1 + c ^ 2 + (1 + w ^ 2) * t2 ^ 2) ≤ 1 then x1 ^ 3 * t2 else 0)) := by
    ext x1; simp [Set.indicator]
  rw [heq_x1, MeasureTheory.integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  -- Swap `x1` inside `(t2, w)` on the fixed compact box `[0, 1] × [0, √2] × [0, √3]`!
  let Fbox : ℝ → ℝ → ℝ → ℝ := fun x1 t2 w =>
    if x1 ^ 2 * (1 + c ^ 2 + (1 + w ^ 2) * t2 ^ 2) ≤ 1 then x1 ^ 3 * t2 else 0
  have hFmeas : Measurable (Function.uncurry (fun x1 (p : ℝ × ℝ) => Fbox x1 p.1 p.2)) := by
    have hm : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.1 ^ 2 * (1 + c ^ 2 + (1 + q.2.2 ^ 2) * q.2.1 ^ 2) ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const |>.measurableSet
    exact Measurable.ite hm (by fun_prop) measurable_const
  have hbox_int : Integrable (fun q : ℝ × (ℝ × ℝ) => Fbox q.1 q.2.1 q.2.2)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod
        ((volume.restrict (Ioc (0 : ℝ) √2)).prod (volume.restrict (Ioc (0 : ℝ) √3)))) := by
    haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩
    haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) √2)) := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩
    haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) √3)) := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩
    refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrable_const _) hFmeas.aestronglyMeasurable ?_
    refine Eventually.of_forall fun ⟨x1, t2, w⟩ => ?_
    dsimp only [Fbox]
    split_ifs with hcond
    · rw [Real.norm_eq_abs]
      have hx1_sq : x1 ^ 2 ≤ 1 := by
        have h1 : x1 ^ 2 * 1 ≤ x1 ^ 2 * (1 + c ^ 2 + (1 + w ^ 2) * t2 ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg c, sq_nonneg w, sq_nonneg t2]) (sq_nonneg x1)
        linarith
      have hprod_sq : (x1 * t2) ^ 2 ≤ 1 := by
        have : (x1 * t2) ^ 2 ≤ x1 ^ 2 * (1 + c ^ 2 + (1 + w ^ 2) * t2 ^ 2) := by
          nlinarith [sq_nonneg x1, sq_nonneg c, sq_nonneg w, sq_nonneg t2]
        linarith
      have h1 : |x1| ≤ 1 := abs_le_one_of_sq_le_one hx1_sq
      have h2 : |x1 * t2| ≤ 1 := abs_le_one_of_sq_le_one hprod_sq
      calc
        |x1 ^ 3 * t2| = |x1| ^ 2 * |x1 * t2| := by
          rw [show x1 ^ 3 * t2 = x1 ^ 2 * (x1 * t2) by ring, abs_mul, abs_pow]
        _ ≤ 1 ^ 2 * 1 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 2) h2 (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    · simp
  -- Rewrite nested `intervalIntegral`s as restricted integrals, swap via `integral_prod` / `integral_prod_symm`
  have hrew : (∫ x1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..√2, ∫ w in (0 : ℝ)..√3, Fbox x1 t2 w) =
      ∫ w in (0 : ℝ)..√3, ∫ t2 in (0 : ℝ)..√2, ∫ x1 in (0 : ℝ)..1, Fbox x1 t2 w := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
             intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ √2),
             intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ √3)]
    have h1 : (∫ x1 in Ioc (0 : ℝ) 1, ∫ t2 in Ioc (0 : ℝ) √2, ∫ w in Ioc (0 : ℝ) √3, Fbox x1 t2 w) =
        ∫ q, Fbox q.1 q.2.1 q.2.2
          ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod
            ((volume.restrict (Ioc (0 : ℝ) √2)).prod (volume.restrict (Ioc (0 : ℝ) √3)))) := by
      rw [MeasureTheory.integral_prod _ hbox_int]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [MeasureTheory.Integrable.prod_right_ae hbox_int] with x1 hx1
      rw [MeasureTheory.integral_prod _ hx1]
    rw [h1, MeasureTheory.integral_prod_symm _ hbox_int]
    have hbox2 : Integrable (fun p : ℝ × ℝ => ∫ x1 in Ioc (0 : ℝ) 1, Fbox x1 p.1 p.2)
        ((volume.restrict (Ioc (0 : ℝ) √2)).prod (volume.restrict (Ioc (0 : ℝ) √3))) :=
      hbox_int.swap.integral_prod_left
    rw [MeasureTheory.integral_prod_symm _ hbox2]
  rw [hrew]
  -- Evaluate innermost `x1` integral for `t2 ≥ 0, w ≥ 0`
  have h_x1 : ∀ w ∈ uIcc (0 : ℝ) √3, ∀ t2 ∈ uIcc (0 : ℝ) √2,
      (∫ x1 in (0 : ℝ)..1, Fbox x1 t2 w) =
        (1 / 4) * (t2 / (1 + c ^ 2 + (1 + w ^ 2) * t2 ^ 2) ^ 2) := by
    intro w _ t2 _
    let Q := 1 + c ^ 2 + (1 + w ^ 2) * t2 ^ 2
    have hQgt : 1 < Q := by nlinarith [sq_pos_of_pos hc, sq_nonneg w, sq_nonneg t2]
    let M := 1 / √Q
    have hMpos : 0 < M := by positivity
    have hMle1 : M ≤ 1 := by
      dsimp only [M]
      rw [div_le_one (Real.sqrt_pos.mpr (by linarith))]
      exact Real.one_le_sqrt.mpr hQgt.le
    have hMsq : M ^ 2 = 1 / Q := by
      dsimp only [M]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
    have hM4 : M ^ 4 = 1 / Q ^ 2 := by
      calc M ^ 4 = (M ^ 2) ^ 2 := by ring
        _ = (1 / Q) ^ 2 := by rw [hMsq]
        _ = 1 / Q ^ 2 := by ring
    have hcongr : ∀ x1 ∈ Ioc (0 : ℝ) 1,
        Fbox x1 t2 w = (Ioc (0 : ℝ) M).indicator (fun x => x ^ 3 * t2) x1 := by
      intro x1 hx1
      have hiff : x1 ^ 2 * Q ≤ 1 ↔ x1 ≤ M := by
        constructor
        · intro hle
          have h1 : x1 ^ 2 ≤ M ^ 2 := by
            rw [hMsq, le_div_iff₀ (by linarith)]; exact hle
          exact (sq_le_sq₀ hx1.1.le hMpos.le).mp h1
        · intro hle
          have h1 : x1 ^ 2 ≤ M ^ 2 := (sq_le_sq₀ hx1.1.le hMpos.le).mpr hle
          rw [hMsq, le_div_iff₀ (by linarith)] at h1
          exact h1
      by_cases h : x1 ≤ M
      · simp [Fbox, Q, Set.indicator, hx1.1, h, hiff.mpr h]
      · simp [Fbox, Q, Set.indicator, h, mt hiff.mp h]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr,
        MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hMle1),
        ← intervalIntegral.integral_of_le hMpos.le,
        intervalIntegral.integral_mul_const, integral_pow, hM4]
    norm_num
    ring
  have hstep1 : ∀ w ∈ uIcc (0 : ℝ) √3,
      (∫ t2 in (0 : ℝ)..√2, ∫ x1 in (0 : ℝ)..1, Fbox x1 t2 w) =
        (1 / (4 * (1 + c ^ 2))) * (1 / (3 + c ^ 2 + 2 * w ^ 2)) := by
    intro w hw
    rw [intervalIntegral.integral_congr (h_x1 w hw),
        intervalIntegral.integral_const_mul,
        integral_t2_formula (by positivity : 0 < 1 + c ^ 2) (by positivity : 0 < 1 + w ^ 2)]
    have heq : 1 + c ^ 2 + 2 * (1 + w ^ 2) = 3 + c ^ 2 + 2 * w ^ 2 := by ring
    rw [heq]
    field_simp
  rw [intervalIntegral.integral_congr hstep1,
      intervalIntegral.integral_const_mul,
      integral_w_formula (by positivity : 0 < 3 + c ^ 2)]
  field_simp

/-! ## Section 8: Chain rule + trig identity to finish `H1` -/

private lemma hasDerivAt_cfn {u : ℝ} (hD : 0 < Dfn u) :
    HasDerivAt cfn (-4 * √6 * sin u / (Dfn u * √(Dfn u))) u := by
  have hD' : HasDerivAt Dfn (6 * sin (2 * u)) u := by
    have h1 : HasDerivAt (fun t => 2 * t) 2 u := by
      refine ((hasDerivAt_id u).const_mul 2).congr_deriv ?_; ring
    have h2 : HasDerivAt (fun t => cos (2 * t)) (-sin (2 * u) * 2) u :=
      (Real.hasDerivAt_cos (2 * u)).comp u h1
    have h3 : HasDerivAt Dfn (0 - 3 * (-sin (2 * u) * 2)) u :=
      (hasDerivAt_const u (1 : ℝ)).sub (h2.const_mul 3)
    refine h3.congr_deriv ?_; ring
  have hsqD' : HasDerivAt (fun t => √(Dfn t)) (6 * sin (2 * u) / (2 * √(Dfn u))) u :=
    hD'.sqrt hD.ne'
  have hnum' : HasDerivAt (fun t => √6 * cos t) (√6 * (-sin u)) u :=
    (Real.hasDerivAt_cos u).const_mul √6
  have hq := hnum'.div hsqD' (Real.sqrt_pos.mpr hD).ne'
  refine hq.congr_deriv ?_
  have hDsq : √(Dfn u) ^ 2 = Dfn u := Real.sq_sqrt hD.le
  have hDne : √(Dfn u) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hsin2 : sin (2 * u) = 2 * sin u * cos u := Real.sin_two_mul u
  have hcos2 : cos (2 * u) = 2 * cos u ^ 2 - 1 := Real.cos_two_mul u
  field_simp [hDne, hD.ne']
  rw [hsin2]
  ring_nf
  rw [hDsq]
  dsimp only [Dfn]
  rw [hcos2]
  ring

private lemma arctan_eq_arccos_target {u : ℝ} (hD : 0 < Dfn u) (hsin : 0 < sin u) :
    arctan (√6 / √(3 + cfn u ^ 2)) = arccos (sin u / √(4 * sin u ^ 2 - 1)) := by
  have hDsq : √(Dfn u) ^ 2 = Dfn u := Real.sq_sqrt hD.le
  have h6sq : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hcos2 : cos (2 * u) = 1 - 2 * sin u ^ 2 := by
    linarith [Real.cos_two_mul' u, Real.sin_sq_add_cos_sq u]
  have hcos_sq : cos u ^ 2 = 1 - sin u ^ 2 := Real.cos_sq' u
  have hD_sin : Dfn u = 6 * sin u ^ 2 - 2 := by dsimp only [Dfn]; linarith [hcos2]
  have h4pos : 0 < 4 * sin u ^ 2 - 1 := by nlinarith [hD_sin, hD]
  have h3c : 3 + cfn u ^ 2 = 12 * sin u ^ 2 / Dfn u := by
    dsimp only [cfn]
    rw [div_pow, mul_pow, h6sq, hDsq]
    field_simp [hD.ne']
    nlinarith [hD_sin, hcos_sq]
  have harg : √6 / √(3 + cfn u ^ 2) = √(3 * sin u ^ 2 - 1) / sin u := by
    rw [h3c, Real.sqrt_div (by positivity), div_div_eq_mul_div]
    have h12 : √(12 * sin u ^ 2) = 2 * √3 * sin u := by
      rw [show (12 : ℝ) * sin u ^ 2 = (2 * √3 * sin u) ^ 2 by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring]
      exact Real.sqrt_sq (by positivity)
    have hD2 : √(Dfn u) = √2 * √(3 * sin u ^ 2 - 1) := by
      rw [show Dfn u = 2 * (3 * sin u ^ 2 - 1) by linarith [hD_sin],
          Real.sqrt_mul (by norm_num)]
    have h6_eq : √6 = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
    rw [h12, hD2, h6_eq]
    have h3ne : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [h3ne, hsin.ne']
    ring_nf
    rw [h2sq]
    ring
  rw [harg]
  -- Now show `arctan (√(3 s² - 1) / s) = arccos (s / √(4 s² - 1))`
  let x := √(3 * sin u ^ 2 - 1) / sin u
  have hxnn : 0 ≤ x := by positivity
  have hcos_atan : cos (arctan x) = sin u / √(4 * sin u ^ 2 - 1) := by
    rw [Real.cos_arctan]
    have h1x2 : 1 + x ^ 2 = (4 * sin u ^ 2 - 1) / sin u ^ 2 := by
      dsimp only [x]
      rw [div_pow, Real.sq_sqrt (by nlinarith [hD_sin, hD])]
      field_simp [hsin.ne']
      ring
    rw [h1x2, Real.sqrt_div h4pos.le, Real.sqrt_sq hsin.le, one_div_div]
  rw [← hcos_atan, Real.arccos_cos (Real.arctan_nonneg.mpr hxnn)
      ((Real.arctan_lt_pi_div_two x).le.trans (by linarith [pi_pos]))]

private lemma hasDerivAt_Vfn {u : ℝ} (hu : u ∈ Icc (π / 4) (5 * π / 18)) :
    HasDerivAt Vfn (arccos (sin u / √(4 * sin u ^ 2 - 1)) / (4 * π ^ 2)) u := by
  have hu1 : π / 4 - 1 / 10 < u := by linarith [hu.1]
  have hu2 : u < π / 3 := by linarith [hu.2, pi_pos]
  have hD : 0 < Dfn u := Dfn_pos_near hu1 hu2
  have hsin : 0 < sin u := sin_pos_near hu1 hu2
  have hcos : 0 < cos u := cos_pos_near hu1 hu2
  have hcpos : 0 < cfn u := by dsimp only [cfn]; positivity
  -- Local agreement `Vfn t = volume.real (Kset (cfn t)) / (π ^ 2 / 2)` near `u`
  have heq : Vfn =ᶠ[𝓝 u] fun t => volume.real (Kset (cfn t)) / (π ^ 2 / 2) := by
    have hmem : Ioo (π / 4 - 1 / 10) (π / 3) ∈ 𝓝 u := Ioo_mem_nhds hu1 hu2
    filter_upwards [hmem] with t ht
    exact Vfn_eq_Kset (Dfn_pos_near ht.1 ht.2)
  have hdK := hasDerivAt_volume_Kset hcpos
  rw [eval_J_integral hcpos] at hdK
  have hd_comp := (hdK.comp u (hasDerivAt_cfn hD)).div_const (π ^ 2 / 2)
  refine (hd_comp.congr_deriv ?_).congr_of_eventuallyEq heq
  rw [← arctan_eq_arccos_target hD hsin]
  -- Verify algebraic cancellation of prefactors!
  have hDsq : √(Dfn u) ^ 2 = Dfn u := Real.sq_sqrt hD.le
  have h6sq : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hcos2 : cos (2 * u) = 1 - 2 * sin u ^ 2 := by
    linarith [Real.cos_two_mul' u, Real.sin_sq_add_cos_sq u]
  have hcos_sq : cos u ^ 2 = 1 - sin u ^ 2 := Real.cos_sq' u
  have hD_sin : Dfn u = 6 * sin u ^ 2 - 2 := by dsimp only [Dfn]; linarith [hcos2]
  have h1c : 1 + cfn u ^ 2 = 4 / Dfn u := by
    dsimp only [cfn]
    rw [div_pow, mul_pow, h6sq, hDsq]
    field_simp [hD.ne']
    nlinarith [hD_sin, hcos_sq]
  have h3c : 3 + cfn u ^ 2 = 12 * sin u ^ 2 / Dfn u := by
    dsimp only [cfn]
    rw [div_pow, mul_pow, h6sq, hDsq]
    field_simp [hD.ne']
    nlinarith [hD_sin, hcos_sq]
  have h2_3c : √(2 * (3 + cfn u ^ 2)) = 2 * √6 * sin u / √(Dfn u) := by
    rw [h3c, show 2 * (12 * sin u ^ 2 / Dfn u) = (2 * √6 * sin u) ^ 2 / Dfn u by
      rw [mul_pow, mul_pow, h6sq]; ring]
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [h1c, h2_3c]
  have hDne : Dfn u ≠ 0 := hD.ne'
  have hsqDne : √(Dfn u) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have h6ne : √6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp [hDne, hsqDne, h6ne, hsin.ne', hpi]

end OMA.P_mo_129710_R1_H1

theorem OMA.solution : OMA.R_mo_129710_R1.H1 := by
  exact ⟨OMA.P_mo_129710_R1_H1.Vfn_pi_div_four, fun _ hu => OMA.P_mo_129710_R1_H1.hasDerivAt_Vfn hu⟩
