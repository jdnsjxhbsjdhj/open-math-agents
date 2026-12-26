import OMAStatements.S_mo_328060
import Mathlib

section
open Real Complex OMA.S_mo_328060

lemma mo328060_mode (m : ℤ) (hm : m ≠ 0) :
    (∫ x in 0..1, cexp (2 * π * I * m * x)) = 0 := by
  simp [integral_exp_mul_complex, hm, mul_comm _ (m : ℂ)]

lemma mo328060_per : Function.Periodic (fun x => (Real.sin (π * x) : ℂ) ^ 2) 1 := fun x => by
  simp [mul_add]

lemma mo328060_ht (x y z : ℝ) :
    heisTwist x y z = Real.sin (π * Int.fract x) ^ 2 * cexp (2 * π * I * ↑(z - ⌊x⌋ * y)) + 1 := by
  rw [heisTwist, ← mo328060_per.sub_int_mul_eq ⌊x⌋, mul_one]
  rfl

lemma mo328060_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ heisTwist p.1 p.2.1 p.2.2) :=
  (ContinuousOn.comp_fract (f := fun (p : ℝ × ℝ × ℝ) t => Real.sin (π * t) ^ 2 *
    cexp (2 * π * I * ↑(p.2.2 - (p.1 - t) * p.2.1)) + 1) (by fun_prop) continuous_fst
    (by simp)).congr fun p => by rw [mo328060_ht, Int.self_sub_fract]

theorem OMA.solution : type_of% @OMA.S_mo_328060.main := by
  refine ⟨by simp, mo328060_mode, fun _ _ ⟨j, hj⟩ => Finset.prod_eq_zero (Finset.mem_univ j)
    (mo328060_mode _ hj), ?_, by simp [heis], ?_, mo328060_cont, ?_, ?_, ?_⟩
  · simp [heis, Matrix.det_fin_three]
    ring_nf
    simp
  · intro F _ hF F₁
    have hz : ∀ x y, Function.Periodic (fun z => F (x, y, z)) 1 := fun x y z => by
      simpa [heisAct] using hF 0 0 1 (x, y, z)
    refine ⟨hz, fun x y => ?_, fun x y => ?_⟩
    · simp only [F₁, (hz _ _).intervalIntegral_add_eq y 0, ← fun z => (by
        simpa [heisAct] using hF 1 0 0 (x, y, z) : F (x + 1, y, z + y) = F (x, y, z)),
        intervalIntegral.integral_comp_add_right (fun z => F (x + 1, y, z)), zero_add, add_comm 1 y]
    · simp only [F₁]
      congr 1
      ext z
      simpa [heisAct] using hF 0 1 0 (x, y, z)
  · rintro a b c ⟨x, y, z⟩
    simp [heisAct, mo328060_ht]
    exact .inl (exp_eq_exp_iff_exists_int.2 ⟨c - ⌊x⌋ * b - a * b, by push_cast; ring⟩)
  · norm_num [mo328060_ht, mul_one_div π, show (2 * π * I * (1 / 2) : ℂ) = π * I by ring]
  · intro x y
    simp only [mo328060_ht]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const]
    simp [integral_exp_mul_complex, mul_sub, Complex.exp_sub]

end
