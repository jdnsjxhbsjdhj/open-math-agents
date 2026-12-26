import OMAStatements.S_mo_409323
import Mathlib

lemma mo409323_hq (c s : ℝ) : HasDerivAt (fun t => 1 + t ^ 2 + c) (2 * s) s := by
  simpa using ((hasDerivAt_pow 2 s).const_add 1).add_const c

lemma mo409323_d2 (k d x : ℝ) :
    deriv (deriv fun t => -k * Real.log (1 + t ^ 2 + d ^ 2)) x =
      -2 * k * (1 + d ^ 2 - x ^ 2) / (1 + x ^ 2 + d ^ 2) ^ 2 := by
  rw [show deriv (fun t => -k * Real.log (1 + t ^ 2 + d ^ 2)) =
      fun s => -k * (2 * s / (1 + s ^ 2 + d ^ 2)) from
      funext fun s => (((mo409323_hq (d ^ 2) s).log (by positivity)).const_mul (-k)).deriv,
    ((((hasDerivAt_id' x).const_mul 2).fun_div (mo409323_hq (d ^ 2) x) (by positivity)).const_mul
      (-k)).deriv]
  ring

open OMA.S_mo_409323 Filter Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_409323.main := by
  have hftc (k R : ℝ) : ∫ r in 0..R, 2 * r * k / (1 + r ^ 2) ^ 2 = k * (1 - 1 / (1 + R ^ 2)) := by
    have hd (r : ℝ) : HasDerivAt (fun r => -k / (1 + r ^ 2 + 0)) (2 * r * k / (1 + r ^ 2) ^ 2) r :=
      ((hasDerivAt_const r (-k)).div (mo409323_hq 0 r) (by positivity)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      (Continuous.intervalIntegrable (by fun_prop (disch := intro; positivity)) _ _)]
    ring
  refine ⟨⟨fun a => ⟨?_, ?_⟩, ?_, ?_, ?_⟩, fun u hu => ⟨?_, ?_⟩,
    fun u v hu => ⟨dot_self_cross u v, fun huv => ?_, ?_⟩, fun k x y => ?_, fun k R _ => hftc k R,
    fun k => ?_⟩
  any_goals ((try fin_cases a) <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sdComb, Matrix.mul_apply, Fin.sum_univ_four] <;> simp [sdJ, cross3] <;>
    first | ring1 | linarith)
  · show u ⨯₃ (u ⨯₃ v) = -v
    rw [cross_cross_eq_smul_sub_smul', huv]
    simp [vec3_dotProduct, ← sq, hu]
  · simp only [logHk, add_right_comm 1 (x ^ 2)]
    rw [mo409323_d2, mo409323_d2, omegaFS]
    ring
  · simpa [hftc] using ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
      (tendsto_pow_atTop two_ne_zero))).const_sub 1).const_mul k
