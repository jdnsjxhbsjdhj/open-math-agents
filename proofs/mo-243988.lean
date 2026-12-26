import OMAStatements.S_mo_243988

open OMA.S_mo_243988

private theorem pair_zero (a b : ℂ) :
    (-b + Complex.I * a) ^ 2 + (a + Complex.I * b) ^ 2 = 0 := by
  calc
    _ = (a ^ 2 + b ^ 2) * (1 + Complex.I ^ 2) := by ring
    _ = 0 := by simp [Complex.I_sq]

theorem OMA.solution : type_of% @OMA.S_mo_243988.main := by
  have h00 : e0 0 = 1 := by simp [e0]
  have h01 : e0 1 = 0 := by norm_num [e0, Pi.single_apply]
  have h10 : e1 0 = 0 := by norm_num [e1, Pi.single_apply]
  have h11 : e1 1 = 1 := by simp [e1]
  have strict_line (s : ℂ) :
      P_strict (fun i => (e1 i : ℂ) + s * (e0 i : ℂ)) = s ^ 2 - 1 := by
    simp [P_strict, h00, h01, h10, h11]
  have weak_line (s : ℂ) :
      P_weak (fun i => (e1 i : ℂ) + s * (e0 i : ℂ)) = (s ^ 2 - 1) ^ 2 := by
    simp [P_weak, h00, h01, h10, h11]
  have strict_deriv (s : ℂ) : HasDerivAt (fun z : ℂ => z ^ 2 - 1) (2 * s) s := by
    simpa [id] using (((hasDerivAt_id s).pow 2).sub_const (1 : ℂ))
  have strict_hyp : isGardingHyperbolic P_strict e0 := by
    constructor
    · simp [P_strict, h00, h01]
    · intro ξ t ht
      have h : ((ξ 0 : ℂ) + t) ^ 2 - (ξ 1 : ℂ) ^ 2 = 0 := by
        simpa [P_strict, h00, h01] using ht
      have hf : (((ξ 0 : ℂ) + t) - ξ 1) * (((ξ 0 : ℂ) + t) + ξ 1) = 0 := by
        calc
          _ = ((ξ 0 : ℂ) + t) ^ 2 - (ξ 1 : ℂ) ^ 2 := by ring
          _ = 0 := h
      rcases mul_eq_zero.mp hf with hm | hp
      · simpa using congrArg Complex.im hm
      · simpa using congrArg Complex.im hp
  refine ⟨?_, ?_, ?_, strict_hyp, ?_⟩
  · intro θ hθ
    let ξ : Fin 4 → ℝ := ![-θ 1, θ 0, -θ 3, θ 2]
    have he : P_ell (fun i => (ξ i : ℂ) + Complex.I * (θ i : ℂ)) = 0 := by
      simp only [P_ell, ξ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Complex.ofReal_neg]
      calc
        _ = ((-(θ 1 : ℂ) + Complex.I * θ 0) ^ 2 +
            ((θ 0 : ℂ) + Complex.I * θ 1) ^ 2) +
            ((-(θ 3 : ℂ) + Complex.I * θ 2) ^ 2 +
            ((θ 2 : ℂ) + Complex.I * θ 3) ^ 2) := by ring
        _ = 0 := by rw [pair_zero, pair_zero, add_zero]
    have hi := hθ.2 ξ Complex.I he
    simpa using hi
  · change isGardingHyperbolic (fun x => P_strict x ^ 2) e0
    refine ⟨pow_ne_zero 2 strict_hyp.1, ?_⟩
    intro ξ t h
    apply strict_hyp.2 ξ t
    simpa only [pow_two, mul_eq_zero, or_self] using h
  · intro t ht
    rw [weak_line] at ht
    have hz : t ^ 2 - 1 = 0 := by
      simpa only [pow_two, mul_eq_zero, or_self] using ht
    simp only [weak_line]
    simpa [hz] using ((strict_deriv t).pow 2).deriv
  · refine ⟨1, -1, by norm_num, ?_, ?_, ?_, ?_⟩
    · rw [strict_line]
      norm_num
    · rw [strict_line]
      norm_num
    · simp only [strict_line, (strict_deriv _).deriv]
      norm_num
    · simp only [strict_line, (strict_deriv _).deriv]
      norm_num
