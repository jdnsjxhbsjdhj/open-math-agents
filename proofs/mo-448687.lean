import OMAStatements.S_mo_448687

open OMA.S_mo_448687 MeasureTheory

namespace W448687

variable {p : ℕ} [Fact p.Prime]

lemma exists_ne (ψ : AddChar ℚ_[p] ℂ) (h : ψ ≠ 1) : ∃ b, ψ b ≠ 1 := by
  by_contra hc
  push Not at hc
  exact h (AddChar.ext _ _ (fun b => by rw [hc b, AddChar.one_apply]))

lemma const_smooth (c : ℂ) : IsSmooth p (fun _ => c) :=
  ⟨IsLocallyConstant.const c, 0, fun _ _ => rfl⟩

lemma shift_const (b : ℚ_[p]) (c : ℂ) : shiftU p b (fun _ => c) = fun _ => c := by
  funext o
  cases o <;> rfl

/-- The integrand of the Whittaker functional. -/
noncomputable def integrand (ψ : AddChar ℚ_[p] ℂ) (f : Option ℚ_[p] → ℂ) (x : ℚ_[p]) : ℂ :=
  (f (some x) - f none) * ψ (-x)

lemma integrable_of_smooth (ψ : AddChar ℚ_[p] ℂ) (hψ : Continuous ψ) (f : Option ℚ_[p] → ℂ)
    (hf : IsSmooth p f) : Integrable (integrand ψ f) (Measure.addHaar) := by
  obtain ⟨hlc, R, hR⟩ := hf
  apply Continuous.integrable_of_hasCompactSupport
  · exact ((hlc.continuous).sub continuous_const).mul (hψ.comp continuous_neg)
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : ℚ_[p]) R) (fun x hx => ?_)
    have : R < ‖x‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hx
    simp [integrand, hR x this]

end W448687

theorem OMA.solution : type_of% @OMA.S_mo_448687.main := by
  intro p _ ψ hψ hne
  obtain ⟨b0, hb0⟩ := W448687.exists_ne ψ hne
  have part2 : ∀ l : (Option ℚ_[p] → ℂ) → ℂ,
      (∀ b f, IsSmooth p f → l (shiftU p b f) = ψ b * l f) → ∀ c : ℂ, l (fun _ => c) = 0 := by
    intro l hl c
    have h := hl b0 _ (W448687.const_smooth c)
    rw [W448687.shift_const] at h
    have : (1 - ψ b0) * l (fun _ => c) = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd (sub_eq_zero.mp h1).symm hb0
    · exact h1
  refine ⟨?_, part2, ?_⟩
  · let l : (Option ℚ_[p] → ℂ) → ℂ := fun f =>
      ∫ x, W448687.integrand ψ f x ∂(Measure.addHaar)
    have hshift : ∀ b f, IsSmooth p f → l (shiftU p b f) = ψ b * l f := by
      intro b f _
      have e : (fun x => W448687.integrand ψ (shiftU p b f) x) =
          fun x => ψ b * W448687.integrand ψ f (b + x) := by
        funext x
        simp only [W448687.integrand, shiftU]
        have h1 : ψ (-x) = ψ b * ψ (-(b + x)) := by
          rw [← AddChar.map_add_eq_mul]
          congr 1
          abel
        rw [h1, add_comm x b]
        ring
      show ∫ x, W448687.integrand ψ (shiftU p b f) x ∂(Measure.addHaar) =
        ψ b * ∫ x, W448687.integrand ψ f x ∂(Measure.addHaar)
      rw [e, integral_const_mul, integral_add_left_eq_self (fun x => W448687.integrand ψ f x) b]
    refine ⟨l, ?_, ?_, ?_, hshift, ?_⟩
    · intro f g hf hg
      have e : W448687.integrand ψ (f + g) =
          fun x => W448687.integrand ψ f x + W448687.integrand ψ g x := by
        funext x
        simp only [W448687.integrand, Pi.add_apply]
        ring
      show ∫ x, W448687.integrand ψ (f + g) x ∂(Measure.addHaar) = _
      rw [e, integral_add (W448687.integrable_of_smooth ψ hψ f hf)
        (W448687.integrable_of_smooth ψ hψ g hg)]
    · intro c f _
      have e : W448687.integrand ψ (c • f) = fun x => c * W448687.integrand ψ f x := by
        funext x
        simp only [W448687.integrand, Pi.smul_apply, smul_eq_mul]
        ring
      show ∫ x, W448687.integrand ψ (c • f) x ∂(Measure.addHaar) = _
      rw [e, integral_const_mul]
    · intro c
      show ∫ x, W448687.integrand ψ (fun _ => c) x ∂(Measure.addHaar) = 0
      simp [W448687.integrand]
    · -- a nonzero value: the indicator of a small ball where psi is close to 1
      have hc : ContinuousAt (fun x : ℚ_[p] => ψ (-x)) 0 := (hψ.comp continuous_neg).continuousAt
      have h0 : (fun x : ℚ_[p] => ψ (-x)) 0 = 1 := by simp
      rw [Metric.continuousAt_iff] at hc
      obtain ⟨ε, hε, hball⟩ := hc (1 / 2) (by norm_num)
      obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = ε / 2 := ⟨_, rfl⟩
      have hr : 0 < r := by rw [hrd]; linarith
      let B : Set ℚ_[p] := Metric.closedBall 0 r
      have hB : IsClopen B := IsUltrametricDist.isClopen_closedBall 0 hr.ne'
      let f : Option ℚ_[p] → ℂ := fun o => match o with
        | none => 0
        | some x => B.indicator (fun _ => (1 : ℂ)) x
      have hfs : IsSmooth p f := by
        refine ⟨?_, r, fun x hx => ?_⟩
        · exact (LocallyConstant.indicator (LocallyConstant.const ℚ_[p] (1 : ℂ)) hB).isLocallyConstant
        · have : x ∉ B := by
            simp only [B, Metric.mem_closedBall, dist_zero_right, not_le]
            exact hx
          simp [f, Set.indicator_of_notMem this]
      refine ⟨f, hfs, ?_⟩
      have e : W448687.integrand ψ f = B.indicator (fun x => ψ (-x)) := by
        funext x
        simp only [W448687.integrand, f, sub_zero]
        by_cases hx : x ∈ B
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx]
      have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
      have hBfin : Measure.addHaar B < ⊤ := (isCompact_closedBall (0 : ℚ_[p]) r).measure_lt_top
      have hBpos : 0 < (Measure.addHaar : Measure ℚ_[p]).real B := by
        rw [Measure.real]
        apply ENNReal.toReal_pos _ hBfin.ne
        apply ne_of_gt
        calc (0 : ENNReal) < Measure.addHaar (Metric.ball (0 : ℚ_[p]) r) :=
              Metric.isOpen_ball.measure_pos _ ⟨0, Metric.mem_ball_self hr⟩
          _ ≤ Measure.addHaar B := measure_mono Metric.ball_subset_closedBall
      have hint : IntegrableOn (fun x : ℚ_[p] => ψ (-x)) B Measure.addHaar :=
        (hψ.comp continuous_neg).continuousOn.integrableOn_compact (isCompact_closedBall 0 r)
      have hint1 : IntegrableOn (fun _ : ℚ_[p] => (1 : ℂ)) B Measure.addHaar :=
        integrableOn_const hBfin.ne
      have hsplit : ∫ x in B, ψ (-x) ∂Measure.addHaar =
          (∫ x in B, (ψ (-x) - 1) ∂Measure.addHaar) + ((Measure.addHaar : Measure ℚ_[p]).real B : ℂ) := by
        rw [integral_sub hint hint1, setIntegral_const]
        simp
      have hnorm : ‖∫ x in B, (ψ (-x) - 1) ∂Measure.addHaar‖ ≤
          1 / 2 * (Measure.addHaar : Measure ℚ_[p]).real B := by
        apply norm_setIntegral_le_of_norm_le_const hBfin
        intro x hx
        have hx' : dist x 0 < ε := by
          have : dist x 0 ≤ r := hx
          linarith
        have := hball hx'
        simp only [neg_zero, AddChar.map_zero_eq_one, dist_eq_norm] at this
        exact this.le
      show ∫ x, W448687.integrand ψ f x ∂(Measure.addHaar) ≠ 0
      rw [e, integral_indicator hBm, hsplit]
      intro hz
      have : ∫ x in B, (ψ (-x) - 1) ∂Measure.addHaar =
          -(((Measure.addHaar : Measure ℚ_[p]).real B : ℂ)) := by
        linear_combination hz
      rw [this, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBpos] at hnorm
      linarith
  · intro l hl
    ext
    have h := hl b0 1
    have : (1 - ψ b0) * l 1 = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd (sub_eq_zero.mp h1).symm hb0
    · simpa using h1
