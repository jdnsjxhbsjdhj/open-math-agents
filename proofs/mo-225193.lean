import OMAStatements.S_mo_225193

open OMA.S_mo_225193
open scoped Interval

private theorem affine_deriv (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => a * s + b) a t := by
  simpa using (((hasDerivAt_id t).const_mul a).add_const b)

private theorem cos_second (a b t : ℝ) :
    deriv (deriv (fun s : ℝ => Real.cos (a * s + b))) t =
      -(a ^ 2) * Real.cos (a * t + b) := by
  have h : deriv (fun s : ℝ => Real.cos (a * s + b)) =
      fun s => -Real.sin (a * s + b) * a := by
    funext s
    exact (affine_deriv a b s).cos.deriv
  have hd := (((affine_deriv a b t).sin.neg).mul_const a).deriv
  simp only [Pi.neg_apply] at hd
  rw [h, hd]
  ring

private theorem sin_second (a b t : ℝ) :
    deriv (deriv (fun s : ℝ => Real.sin (a * s + b))) t =
      -(a ^ 2) * Real.sin (a * t + b) := by
  have h : deriv (fun s : ℝ => Real.sin (a * s + b)) =
      fun s => Real.cos (a * s + b) * a := by
    funext s
    exact (affine_deriv a b s).sin.deriv
  rw [h, (((affine_deriv a b t).cos).mul_const a).deriv]
  ring

private theorem integral_mode (z : ℤ) (hz : z ≠ 0) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((z : ℝ) * t)) = 0 := by
  have hz' : (z : ℝ) ≠ 0 := by exact_mod_cast hz
  have h (t : ℝ) : HasDerivAt
      (fun s => Real.sin ((z : ℝ) * s) / (z : ℝ))
      (Real.cos ((z : ℝ) * t)) t := by
    simpa [hz'] using (((hasDerivAt_id t).const_mul (z : ℝ)).sin.div_const (z : ℝ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)]
  · have hs := Real.sin_add_int_mul_two_pi 0 z
    rw [zero_add, Real.sin_zero] at hs
    simp [hs]
  · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

theorem OMA.solution : type_of% @OMA.S_mo_225193.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n θ
    have h : (n : ℝ) * (θ + 2 * Real.pi) =
        (n : ℝ) * θ + (n : ℤ) * (2 * Real.pi) := by push_cast; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h, Real.cos_add_int_mul_two_pi]
    · rw [h, Real.sin_add_int_mul_two_pi]
    · have hs := cos_second (n : ℝ) 0 θ
      simp only [add_zero] at hs
      rw [hs]
      ring
    · have hs := sin_second (n : ℝ) 0 θ
      simp only [add_zero] at hs
      rw [hs]
      ring
  · intro n m hnm
    have hd : (n : ℤ) - m ≠ 0 := by omega
    have hs : (n : ℤ) + m ≠ 0 := by omega
    have hf (t : ℝ) : Real.cos ((n : ℝ) * t) * Real.cos ((m : ℝ) * t) =
        (Real.cos (((n : ℤ) - m : ℤ) * t) +
          Real.cos (((n : ℤ) + m : ℤ) * t)) / 2 := by
      push_cast
      rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]
      ring
    simp_rw [hf, div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add,
      integral_mode _ hd, integral_mode _ hs]
    · ring
    all_goals
      exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  · intro n hn
    have hz : (n : ℤ) + n ≠ 0 := by omega
    have hf (t : ℝ) : Real.cos ((n : ℝ) * t) ^ 2 =
        ((1 : ℝ) + Real.cos (((n : ℤ) + n : ℤ) * t)) / 2 := by
      push_cast
      rw [add_mul, ← two_mul, Real.cos_two_mul]
      ring
    simp_rw [hf, div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add,
      integral_mode _ hz, intervalIntegral.integral_const]
    · simp
      ring
    · exact continuous_const.intervalIntegrable _ _
    · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  · intro X L φ lam f μ x θ hlin hL hf
    simp_rw [mul_comm (φ _) (f θ)]
    rw [hlin]
    linear_combination f θ * hL + φ x * hf
  · intro p q uH uV
    have hnon : 0 ≤ ∑ j : Fin q, uV j ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg (uV j)
    refine ⟨by linarith, ?_⟩
    constructor
    · intro h
      have hz : ∑ j : Fin q, uV j ^ 2 = 0 := by linarith
      funext j
      have hj := Finset.single_le_sum
        (f := fun j : Fin q => uV j ^ 2) (fun i _ => sq_nonneg (uV i))
        (Finset.mem_univ j)
      rw [hz] at hj
      change uV j = 0
      nlinarith [sq_nonneg (uV j)]
    · rintro rfl
      simp
  · intro j k n x y θ
    have h₁ := cos_second (j : ℝ) ((k : ℝ) * y + (n : ℝ) * θ) x
    have h₂ := cos_second (k : ℝ) ((j : ℝ) * x + (n : ℝ) * θ) y
    have h₃ := cos_second (n : ℝ) ((j : ℝ) * x + (k : ℝ) * y) θ
    rw [show (fun s : ℝ => Real.cos ((j : ℝ) * s + (k : ℝ) * y + (n : ℝ) * θ)) =
        (fun s => Real.cos ((j : ℝ) * s + ((k : ℝ) * y + (n : ℝ) * θ))) by
          funext s; congr 1; ring,
      show (fun s : ℝ => Real.cos ((j : ℝ) * x + (k : ℝ) * s + (n : ℝ) * θ)) =
        (fun s => Real.cos ((k : ℝ) * s + ((j : ℝ) * x + (n : ℝ) * θ))) by
          funext s; congr 1; ring,
      show (fun s : ℝ => Real.cos ((j : ℝ) * x + (k : ℝ) * y + (n : ℝ) * s)) =
        (fun s => Real.cos ((n : ℝ) * s + ((j : ℝ) * x + (k : ℝ) * y))) by
          funext s; congr 1; ring,
      h₁, h₂, h₃]
    rw [← add_assoc, add_left_comm ((k : ℝ) * y), add_comm ((n : ℝ) * θ)]
    ring
