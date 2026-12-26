import OMAStatements.S_mo_24229
import Mathlib

lemma D {n} {f g : ℝ → Fin n → ℝ} (a : ContinuousOn f (Set.Icc 0 1)) (b : ContinuousOn g (Set.Icc 0 1)) :
    ContinuousOn (fun t => f t ⬝ᵥ g t) (Set.Icc 0 1) ∧
      IntervalIntegrable (fun t => f t ⬝ᵥ g t) MeasureTheory.volume 0 1 :=
  have h := (continuous_fst.dotProduct continuous_snd).comp_continuousOn (a.prodMk b)
  ⟨h, h.intervalIntegrable_of_Icc zero_le_one⟩

open intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_mo_24229.main := by
  refine ⟨fun _ v a => ?_, fun _ g w a b => ?_, fun _ _ _ _ _ p d a b c e => ?_,
    fun _ _ _ _ a b c => ?_, fun _ _ _ _ _ _ F G _ _ h _ _ hF hG x => by nlinarith [hG (F x), hF x]⟩
  · generalize e : ∫ t in 0..1, √(v t ⬝ᵥ v t) = L
    have := integral_mono_on zero_le_one
      (((D a a).1.sqrt.intervalIntegrable_of_Icc zero_le_one).const_mul (2 * L))
      ((D a a).2.add (intervalIntegrable_const (c := L ^ 2))) fun t _ => ?_
    · simp [integral_add (D a a).2, e] at this
      linarith
    · have h : 0 ≤ v t ⬝ᵥ v t := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      nlinarith [sq_nonneg (√(v t ⬝ᵥ v t) - L), Real.sq_sqrt h]
  · refine (((hasDerivAt_mul_const 2).mul_const (∫ t in 0..1, g t ⬝ᵥ w t)).const_add
      (∫ t in 0..1, g t ⬝ᵥ g t)).fun_add ((hasDerivAt_pow 2 0).mul_const (∫ t in 0..1, w t ⬝ᵥ w t))
      |>.congr_deriv (by simp) |>.congr_of_eventuallyEq (.of_eq (funext fun s => ?_))
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (D a a).2 ((D a b).2.const_mul _),
      ← integral_add ((D a a).2.add ((D a b).2.const_mul _)) ((D b b).2.const_mul _)]
    congr 1; ext; simp [dotProduct_comm]; ring
  · have := integral_eq_sub_of_hasDerivAt_of_le zero_le_one (D a c).1
      (fun t h => (HasDerivAt.fun_sum fun i _ => (d i t ⟨h.1.le, h.2.le⟩).elim HasDerivAt.mul).congr_deriv
        (by rw [Finset.sum_add_distrib, add_comm]; rfl)) ((D a e).2.add (D b c).2)
    rw [integral_add (D a e).2 (D b c).2] at this
    simp only [dotProduct, p, sub_self] at this ⊢
    linarith
  · simpa using integral_mono_on zero_le_one (D b b).2 ((D a a).2.const_mul _) c
