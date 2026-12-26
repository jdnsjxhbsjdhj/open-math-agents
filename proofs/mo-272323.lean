import OMAStatements.S_mo_272323
import Mathlib

namespace OMA_Helpers

lemma rpow_deriv_param (x a r : ℝ) (h : a < x) :
    HasDerivAt (fun t : ℝ => (x - t) ^ (-r)) (r / (x - a) * (x - a) ^ (-r)) a := by
  have hp : 0 < x - a := sub_pos.mpr h
  have h1 : HasDerivAt (fun t : ℝ => x - t) (-1) a := by
    simpa using (hasDerivAt_id a).const_sub x
  have h2 := h1.rpow_const (p := -r) (Or.inl hp.ne')
  convert h2 using 1
  rw [Real.rpow_sub_one hp.ne']
  field_simp

lemma rpow_deriv_var (x a r : ℝ) (h : a < x) :
    HasDerivAt (fun t : ℝ => (t - a) ^ (-r)) (-r / (x - a) * (x - a) ^ (-r)) x := by
  have hp : 0 < x - a := sub_pos.mpr h
  have h1 : HasDerivAt (fun t : ℝ => t - a) 1 x := (hasDerivAt_id x).sub_const a
  have h2 := h1.rpow_const (p := -r) (Or.inl hp.ne')
  convert h2 using 1
  rw [Real.rpow_sub_one hp.ne']
  field_simp

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_272323.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ l
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have e9 : ∀ i : Fin 3, MvPolynomial.pderiv i (9 : MvPolynomial (Fin 3) R) = 0 := fun i => by
      exact_mod_cast (MvPolynomial.pderiv (R := R) i).map_natCast 9
    have e3 : ∀ i : Fin 3, MvPolynomial.pderiv i (3 : MvPolynomial (Fin 3) R) = 0 := fun i => by
      exact_mod_cast (MvPolynomial.pderiv (R := R) i).map_natCast 3
    refine ⟨?_, ?_, ?_⟩
    · simp [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_apply, e9, e3]
      ring
    · simp [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_apply, e9, e3]
      ring
    · simp [MvPolynomial.pderiv_mul]
  · intro c hc
    refine ⟨?_, ?_⟩
    · have h := hc 0
      simp at h
      rw [h]; norm_num
    · intro n
      have h0 := hc n
      have h1 := hc (n + 1)
      have e : 3 * (n + 1) = 3 * n + 1 + 1 + 1 := by ring
      rw [e, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ] at h1
      push_cast at h1
      rw [← h0] at h1
      have hf : ((n.factorial : ℤ)) ^ 3 * ((n : ℤ) + 1) ≠ 0 := by
        have := n.factorial_ne_zero
        positivity
      apply mul_left_cancel₀ hf
      linear_combination (-9 : ℤ) * h1
  · intro p q r s a b x h0 h1 ha hb f Fa Fb Faa Fab al ga
    have hxa : x - a ≠ 0 := (sub_pos.mpr ha).ne'
    have hxb : x - b ≠ 0 := (sub_pos.mpr hb).ne'
    have hx1 : x - 1 ≠ 0 := (sub_pos.mpr h1).ne'
    have hx0 : x ≠ 0 := h0.ne'
    have dA : HasDerivAt (fun t => f t b x) Fa a := by
      refine (((rpow_deriv_param x a r ha).const_mul (x ^ (-p) * (x - 1) ^ (-q))).mul_const
        ((x - b) ^ (-s))).congr_deriv ?_
      dsimp only [Fa, f]; ring
    have dB : HasDerivAt (fun t => f a t x) Fb b := by
      refine ((rpow_deriv_param x b s hb).const_mul
        (x ^ (-p) * (x - 1) ^ (-q) * (x - a) ^ (-r))).congr_deriv ?_
      dsimp only [Fb, f]; ring
    have dq : HasDerivAt (fun t : ℝ => r / (x - t)) (r / (x - a) ^ 2) a := by
      have h1 : HasDerivAt (fun t : ℝ => x - t) (-1) a := by
        simpa using (hasDerivAt_id a).const_sub x
      refine ((hasDerivAt_const a r).div h1 hxa).congr_deriv ?_
      ring
    refine ⟨dA, dB, ?_, ?_, ?_, ?_⟩
    · refine (dq.mul dA).congr_deriv ?_
      dsimp only [Faa, Fa]; field_simp; ring
    · refine (dB.const_mul (r / (x - a))).congr_deriv ?_
      dsimp only [Fab, Fb]; field_simp
    · dsimp only [Fab, Fa, Fb]; field_simp; ring
    · have g0 : HasDerivAt (fun t : ℝ => t ^ (-p)) (-p / x * x ^ (-p)) x := by
        simpa using rpow_deriv_var x 0 p h0
      have g := ((g0.mul (rpow_deriv_var x 1 q h1)).mul (rpow_deriv_var x a r ha)).mul
        (rpow_deriv_var x b s hb)
      have k1 : HasDerivAt (fun t : ℝ => t * (t - 1)) (1 * (x - 1) + x * 1) x :=
        (hasDerivAt_id x).mul ((hasDerivAt_id x).sub_const 1)
      have k := (k1.div ((hasDerivAt_id x).sub_const a) hxa).mul g
      refine ⟨_, k, ?_⟩
      simp only [Faa, Fab, Fa, Fb, al, ga, f, Pi.mul_apply, Pi.div_apply, id]
      generalize x ^ (-p) = P
      generalize (x - 1) ^ (-q) = Q
      generalize (x - a) ^ (-r) = S
      generalize (x - b) ^ (-s) = T
      field_simp
      ring
