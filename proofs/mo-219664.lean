import OMAStatements.S_mo_219664

open OMA.S_mo_219664 Filter MeasureTheory Real in
theorem OMA.solution : type_of% @OMA.S_mo_219664.main := by
  have second (y x : ℝ) (h : x ^ 2 + y ^ 2 ≠ 0) :
      deriv (deriv (fun u => logParam u y)) x = (1 / (2 * π)) * ((y^2 - x^2) / (x^2+y^2)^2) := by
    have h1 : deriv (fun u => logParam u y) =ᶠ[nhds x] fun u => (1 / (2 * π)) * (u / (u^2+y^2)) := by
      filter_upwards [(by fun_prop : Continuous fun u : ℝ => u ^ 2 + y ^ 2).continuousAt.eventually_ne h] with u hu
      have e : (fun u => logParam u y) = fun u => (1 / (2 * π)) * (log (u^2+y^2) / 2) := by
        funext v
        unfold logParam
        rw [log_sqrt (by positivity)]
      rw [e]
      have d : HasDerivAt (fun u : ℝ => u^2+y^2) (2*u) u := by
        simpa using (hasDerivAt_pow 2 u).add_const (y^2)
      refine (((d.log hu).div_const 2).const_mul _).deriv.trans ?_
      ring
    rw [h1.deriv_eq]
    have d : HasDerivAt (fun u : ℝ => u^2+y^2) (2*x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (y^2)
    refine (((hasDerivAt_id x).div d h).const_mul _).deriv.trans ?_
    simp only [id]
    ring
  refine ⟨fun x y => ⟨by unfold green1; rw [min_comm, mul_comm], ?_, by norm_num [green1]⟩, ?_, fun x y h => ?_, fun V _ _ L P K u f m h => ⟨fun hu => by rw [← h, LinearMap.comp_apply, hu], geom_sum_mul_neg K m⟩, ?_⟩
  · rintro ⟨hx0, hx1⟩ ⟨hy0, hy1⟩
    unfold green1
    refine ⟨by simp [hy0], by simp [hy1], ?_, ?_⟩ <;> rcases le_total x y with h | h <;> simp only [h, min_eq_left, min_eq_right] <;> nlinarith [sq_nonneg (x - 1/2), sq_nonneg (y - 1/2)]
  · intro f x hf
    have c1 : Continuous (fun y => y * f y) := by fun_prop
    have c2 : Continuous (fun y => (1-y) * f y) := by fun_prop
    refine ⟨by simp [greenOp], by simp [greenOp], ?_, ?_⟩
    · rintro ⟨hx0, hx1⟩
      have cg : Continuous (fun y => green1 x y * f y) := by unfold green1; fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := x) (cg.intervalIntegrable _ _) (cg.intervalIntegrable _ _)]
      unfold greenOp
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      congr 1 <;> apply intervalIntegral.integral_congr <;> intro y hy
      · rw [Set.uIcc_of_le hx0] at hy
        simp only [green1, min_eq_right hy.2]; ring
      · rw [Set.uIcc_of_le hx1] at hy
        simp only [green1, min_eq_left hy.1]; ring
    · have hA (t) : HasDerivAt (fun t => ∫ y in (0:ℝ)..t, y * f y) (t * f t) t :=
        (c1.integral_hasStrictDerivAt 0 t).hasDerivAt
      have hB (t) : HasDerivAt (fun t => ∫ y in t..(1:ℝ), (1-y) * f y) (-((1-t) * f t)) t :=
        intervalIntegral.integral_hasDerivAt_left (c2.intervalIntegrable _ _)
          (c2.stronglyMeasurableAtFilter _ _) c2.continuousAt
      have h1 : deriv (greenOp f) = fun t => (∫ y in t..(1:ℝ), (1-y) * f y) - ∫ y in (0:ℝ)..t, y * f y := by
        funext t
        refine ((((hasDerivAt_id t).const_sub 1).mul (hA t)).add ((hasDerivAt_id t).mul (hB t))).deriv.trans ?_
        simp only [id]; ring
      rw [h1, ((hB x).fun_sub (hA x)).deriv]
      ring
  · have e : (fun v => logParam x v) = fun v => logParam v x := by
      funext v; unfold logParam; rw [add_comm]
    rw [e, second y x h, second x y (by rwa [add_comm]), add_comm (y^2) (x^2)]
    ring
  · intro E _ _ K q u₁ u₂ g hq hq1 hK
    have b (m : ℕ) : ‖(K ^ m) u₁‖ ≤ q ^ m * ‖u₁‖ := by
      induction m with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc]
        exact (hK _).trans (mul_le_mul_of_nonneg_left ih hq)
    refine ⟨b, squeeze_zero (fun _ => norm_nonneg _) b (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const ‖u₁‖), fun h1 h2 => ?_⟩
    have := hK (u₁ - u₂)
    rw [map_sub, ← sub_eq_sub_iff_sub_eq_sub.1 (h1.trans h2.symm)] at this
    exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (u₁ - u₂)]))
