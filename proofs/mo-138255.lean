import OMAStatements.S_mo_138255

namespace OMA.S_mo_138255

lemma euler (r v P x t : ℝ) (ht : 0 < t) : (expanding r v P).EulerAt x t := by
  have ht' : t ≠ 0 := ht.ne'
  have dt : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
  have dx : HasDerivAt (fun y : ℝ => y + v) 1 x := (hasDerivAt_id' x).add_const v
  have du := dx.div_const t
  have h1 := (hasDerivAt_const t r).div dt ht'
  have h2 := (hasDerivAt_const t (x + v)).div dt ht'
  have h3 := (hasDerivAt_const t P).div (dt.pow 3) (pow_ne_zero 3 ht')
  refine ⟨⟨_, _, h1, du.const_mul (r / t), ?_⟩,
    ⟨_, _, h1.mul h2, ((du.pow 2).const_mul (r / t)).add_const (P / t ^ 3), ?_⟩,
    ⟨_, _, (h3.div_const (3 - 1)).add ((h1.mul (h2.pow 2)).div_const 2),
      du.mul ((((du.pow 2).const_mul (r / t)).div_const 2).const_add (P / t ^ 3 / (3 - 1))
        |>.add_const (P / t ^ 3)), ?_⟩⟩
  · field_simp
    ring
  · simp only [Pi.pow_apply, Pi.div_apply, Flow.energy, expanding, Nat.reduceSub, pow_one]
    field_simp
    ring
  · simp only [Pi.pow_apply, Pi.div_apply, Flow.energy, expanding, Nat.reduceSub, pow_one]
    field_simp
    ring

lemma sound_eq (r v P x t : ℝ) (hr : 0 < r) (ht : 0 < t) :
    (expanding r v P).sound x t = Real.sqrt (3 * P / r) / t := by
  have : 3 * (P / t ^ 3) / (r / t) = 3 * P / r / t ^ 2 := by field_simp
  simp only [Flow.sound, expanding]
  rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_sq ht.le]

end OMA.S_mo_138255

open OMA.S_mo_138255 in
theorem OMA.solution : type_of% @OMA.S_mo_138255.main := by
  intro r₀ v₀ P₀ c σ hr hP hσ
  have hs1 : 0 < 2 * σ + 1 := by linarith
  have hs2 : 0 < σ + 2 := by linarith
  obtain ⟨V, hV, hV2⟩ : ∃ V : ℝ, 0 < V ∧ V ^ 2 = P₀ * (2 * σ + 1) / r₀ :=
    ⟨Real.sqrt (P₀ * (2 * σ + 1) / r₀), by positivity, Real.sq_sqrt (by positivity)⟩
  have hPV : P₀ = r₀ * V ^ 2 / (2 * σ + 1) := by rw [hV2]; field_simp
  set r₁ := r₀ * (2 * σ + 1) / (σ + 2) with hr1
  set V₁ := V * (σ + 2) / (2 * σ + 1) with hV1
  have hr1' : 0 < r₁ := by positivity
  have hV1' : 0 < V₁ := by positivity
  set a := Real.sqrt (3 * P₀ / r₀) with ha
  have ha0 : 0 < a := by positivity
  refine ⟨r₁, v₀ + V - V₁, v₀ + V, -(v₀ + a), -(v₀ - a), by linarith, ?_, ?_⟩
  · intro x t ht
    refine ⟨?_, ?_, euler _ _ _ _ _ ht, euler _ _ _ _ _ ht, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sound_eq _ _ _ _ _ hr ht, ← ha]
      simp only [expanding]
      ring
    · rw [sound_eq _ _ _ _ _ hr ht, ← ha]
      simp only [expanding]
      ring
    · simp only [expanding]; positivity
    · simp only [expanding]; positivity
    · simp only [expanding]; positivity
    · simp only [expanding]; ring
    · simp only [expanding]
      have e1 : P₀ / t ^ 3 / (r₀ / t) ^ 3 = P₀ / r₀ ^ 3 := by field_simp
      have e2 : σ * P₀ / t ^ 3 / (r₁ / t) ^ 3
          = P₀ / r₀ ^ 3 * (σ * (σ + 2) ^ 3 / (2 * σ + 1) ^ 3) := by
        rw [hr1]; field_simp
      rw [e1, e2]
      refine lt_mul_of_one_lt_right (by positivity) ?_
      rw [one_lt_div (by positivity)]
      have h : 0 < (σ - 1) ^ 3 * (σ + 1) := by
        have : 0 < σ - 1 := by linarith
        positivity
      nlinarith [h]
  · intro t ht
    have hrV : r₁ * V₁ = r₀ * V := by rw [hr1, hV1]; field_simp
    have hsnd1 : V₁ < Real.sqrt (3 * (σ * P₀) / r₁) := by
      apply Real.lt_sqrt_of_sq_lt
      have e : 3 * (σ * P₀) / r₁ = V₁ ^ 2 * (3 * σ / (σ + 2)) := by
        rw [hr1, hV1, hPV]; field_simp
      rw [e]
      refine lt_mul_of_one_lt_right (by positivity) ?_
      rw [one_lt_div hs2]
      linarith
    have hsnd0 : a < V := by
      rw [ha, Real.sqrt_lt' hV, hV2]
      apply div_lt_div_of_pos_right _ hr
      nlinarith
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [Flow.mom, expanding]
      rw [hr1, hV1]
      field_simp
      ring
    · simp only [Flow.mom, Flow.momFlux, expanding]
      rw [hr1, hV1, hPV]
      field_simp
      ring
    · simp only [Flow.energy, Flow.energyFlux, expanding]
      rw [hr1, hV1, hPV]
      field_simp
      ring
    · rw [sound_eq _ _ _ _ _ hr ht, ← ha]
      simp only [expanding]
      rw [← add_div, div_lt_iff₀ ht]
      linarith
    · simp only [expanding]
      rw [div_lt_iff₀ ht]
      linarith
    · rw [sound_eq _ _ _ _ _ hr1' ht]
      simp only [expanding]
      rw [← add_div, lt_div_iff₀ ht]
      linarith
