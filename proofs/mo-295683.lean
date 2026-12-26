import OMAStatements.S_mo_295683

open OMA.S_mo_295683

theorem OMA.solution : type_of% @OMA.S_mo_295683.main := by
  intro a b f f' hab hderiv hcont
  dsimp only
  have hba : 0 < b - a := sub_pos.mpr hab
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hsq_int : IntervalIntegrable (fun x => (f' x) ^ 2) MeasureTheory.volume a b :=
    (hcont.pow 2).intervalIntegrable_of_Icc hab.le
  have hdiff_int : ∀ x ∈ Set.Icc a b,
      (f x - (b - a)⁻¹ * ∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, (f' t) ^ 2 := by
    intro x hx
    have hmean_eq : f x - (b - a)⁻¹ * ∫ t in a..b, f t =
        (b - a)⁻¹ * ∫ t in a..b, (f x - f t) := by
      have h1 : IntervalIntegrable (fun _ : ℝ => f x) MeasureTheory.volume a b :=
        intervalIntegrable_const
      have h2 : IntervalIntegrable f MeasureTheory.volume a b :=
        hf_cont.intervalIntegrable_of_Icc hab.le
      rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, smul_eq_mul]
      field_simp [hba.ne']
    rw [hmean_eq]
    have hbound_pt : ∀ t ∈ Set.Icc a b, |f x - f t| ≤ Real.sqrt ((b - a) * ∫ s in a..b, (f' s) ^ 2) := by
      intro t ht
      have hftc : ∫ s in t..x, f' s = f x - f t := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro s hs
          apply hderiv s
          rcases le_total t x with htx | hxt
          · rw [Set.uIcc_of_le htx] at hs
            exact ⟨le_trans ht.1 hs.1, le_trans hs.2 hx.2⟩
          · rw [Set.uIcc_of_ge hxt] at hs
            exact ⟨le_trans hx.1 hs.1, le_trans hs.2 ht.2⟩
        · exact (hcont.mono (by
            intro s hs
            rw [Set.uIcc] at hs
            constructor
            · exact le_trans (le_min ht.1 hx.1) hs.1
            · exact le_trans hs.2 (max_le ht.2 hx.2))).intervalIntegrable
      have hcs_le : ∀ p q : ℝ, p ∈ Set.Icc a b → q ∈ Set.Icc a b → p ≤ q →
          (∫ s in p..q, f' s) ^ 2 ≤ (q - p) * ∫ s in a..b, (f' s) ^ 2 := by
        intro p q hp hq hpq
        have hsub_int : ∫ s in p..q, (f' s) ^ 2 ≤ ∫ s in a..b, (f' s) ^ 2 := by
          apply intervalIntegral.integral_mono_interval hp.1 hpq hq.2
          · filter_upwards with s; positivity
          · exact hsq_int
        have hcs_pq : (∫ s in p..q, f' s) ^ 2 ≤ (q - p) * ∫ s in p..q, (f' s) ^ 2 := by
          have h0 : 0 ≤ ∫ s in p..q, (f' s - (q - p)⁻¹ * ∫ u in p..q, f' u) ^ 2 := by
            apply intervalIntegral.integral_nonneg hpq
            intro s _; positivity
          by_cases hpe : p = q
          · subst hpe; simp
          · have hqp : 0 < q - p := sub_pos.mpr (lt_of_le_of_ne hpq hpe)
            have hfi : IntervalIntegrable f' MeasureTheory.volume p q :=
              (hcont.mono (Set.Icc_subset_Icc hp.1 hq.2)).intervalIntegrable_of_Icc hpq
            have hsqi : IntervalIntegrable (fun s => (f' s) ^ 2) MeasureTheory.volume p q :=
              ((hcont.mono (Set.Icc_subset_Icc hp.1 hq.2)).pow 2).intervalIntegrable_of_Icc hpq
            set m := (q - p)⁻¹ * ∫ u in p..q, f' u
            have hexp : ∫ s in p..q, (f' s - m) ^ 2 =
                (∫ s in p..q, (f' s) ^ 2) - 2 * m * (∫ s in p..q, f' s) + (q - p) * m ^ 2 := by
              have hrew : (fun s => (f' s - m) ^ 2) =
                  (fun s => ((f' s) ^ 2 - (2 * m) * f' s) + m ^ 2) := by
                funext s; ring
              rw [hrew, intervalIntegral.integral_add (hsqi.sub (hfi.const_mul (2 * m))) intervalIntegrable_const,
                intervalIntegral.integral_sub hsqi (hfi.const_mul (2 * m)),
                intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
            rw [hexp] at h0
            have hm_eq : m * (q - p) = ∫ u in p..q, f' u := by
              dsimp [m]; field_simp [hqp.ne']
            nlinarith [sq_nonneg ((∫ u in p..q, f' u) - m * (q - p))]
        calc (∫ s in p..q, f' s) ^ 2
            ≤ (q - p) * ∫ s in p..q, (f' s) ^ 2 := hcs_pq
          _ ≤ (q - p) * ∫ s in a..b, (f' s) ^ 2 :=
              mul_le_mul_of_nonneg_left hsub_int (sub_nonneg.mpr hpq)
      have hcs : (∫ s in t..x, f' s) ^ 2 ≤ |x - t| * ∫ s in a..b, (f' s) ^ 2 := by
        rcases le_total t x with htx | hxt
        · rw [abs_of_nonneg (sub_nonneg.mpr htx)]
          exact hcs_le t x ht hx htx
        · have hsym : (∫ s in t..x, f' s) ^ 2 = (∫ s in x..t, f' s) ^ 2 := by
            rw [intervalIntegral.integral_symm]; ring
          rw [hsym, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxt)]
          exact hcs_le x t hx ht hxt
      have hlen : |x - t| ≤ b - a := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2, ht.1, ht.2]
      have hnn : 0 ≤ ∫ s in a..b, (f' s) ^ 2 :=
        intervalIntegral.integral_nonneg hab.le (fun s _ => sq_nonneg _)
      have hsq_le : (f x - f t) ^ 2 ≤ (b - a) * ∫ s in a..b, (f' s) ^ 2 := by
        rw [← hftc]
        calc (∫ s in t..x, f' s) ^ 2
            ≤ |x - t| * ∫ s in a..b, (f' s) ^ 2 := hcs
          _ ≤ (b - a) * ∫ s in a..b, (f' s) ^ 2 := mul_le_mul_of_nonneg_right hlen hnn
      exact Real.abs_le_sqrt hsq_le
    set M := Real.sqrt ((b - a) * ∫ s in a..b, (f' s) ^ 2)
    have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
    have hnn_int : 0 ≤ ∫ s in a..b, (f' s) ^ 2 :=
      intervalIntegral.integral_nonneg hab.le (fun s _ => sq_nonneg _)
    have hM_sq : M ^ 2 = (b - a) * ∫ s in a..b, (f' s) ^ 2 :=
      Real.sq_sqrt (mul_nonneg hba.le hnn_int)
    have hint_abs : |∫ t in a..b, (f x - f t)| ≤ (b - a) * M := by
      calc |∫ t in a..b, (f x - f t)|
          ≤ ∫ t in a..b, |f x - f t| := intervalIntegral.abs_integral_le_integral_abs hab.le
        _ ≤ ∫ _t in a..b, M := by
            apply intervalIntegral.integral_mono_on hab.le
            · exact (continuousOn_const.sub hf_cont).abs.intervalIntegrable_of_Icc hab.le
            · exact intervalIntegrable_const
            · exact hbound_pt
        _ = (b - a) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]
    have hdiv_abs : |(b - a)⁻¹ * ∫ t in a..b, (f x - f t)| ≤ M := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hba)]
      calc (b - a)⁻¹ * |∫ t in a..b, (f x - f t)|
          ≤ (b - a)⁻¹ * ((b - a) * M) := mul_le_mul_of_nonneg_left hint_abs (inv_nonneg.mpr hba.le)
        _ = M := by field_simp [hba.ne']
    have hsq_final : ((b - a)⁻¹ * ∫ t in a..b, (f x - f t)) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs ((b - a)⁻¹ * ∫ t in a..b, (f x - f t))]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiv_abs 2
    linarith [hsq_final, hM_sq]
  calc (∫ x in a..b, (f x - (b - a)⁻¹ * ∫ t in a..b, f t) ^ 2)
      ≤ ∫ _x in a..b, ((b - a) * ∫ t in a..b, (f' t) ^ 2) := by
        apply intervalIntegral.integral_mono_on hab.le
        · exact ((hf_cont.sub continuousOn_const).pow 2).intervalIntegrable_of_Icc hab.le
        · exact intervalIntegrable_const
        · exact hdiff_int
    _ = (b - a) * ((b - a) * ∫ t in a..b, (f' t) ^ 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = (b - a) ^ 2 * ∫ t in a..b, (f' t) ^ 2 := by ring
