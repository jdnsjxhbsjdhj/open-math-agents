import OMAStatements.S_mo_74156
import Mathlib

namespace OMA.P_mo_74156

open OMA.S_mo_74156

lemma eulerOp_iter (n k : ℕ) (u : ℕ → ℚ) : eulerOp^[n] u k = (k : ℚ) ^ n * u k := by
  induction n generalizing u with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, eulerOp, pow_succ']
    ring

end OMA.P_mo_74156

open OMA.P_mo_74156 OMA.S_mo_74156 in
theorem OMA.solution : type_of% @OMA.S_mo_74156.main := by
  intro n k m a b c u f f' t
  refine ⟨eulerOp_iter n k u, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eulerOp_iter]
    unfold iFuncCoeff
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hfk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
    have hpow : (((k + 1 : ℕ) : ℚ) ^ n) ≠ 0 := pow_ne_zero n hk1
    field_simp [hpow, hfk]
  · intro hn
    rw [eulerOp_iter, Nat.cast_zero, zero_pow (by omega : n ≠ 0), zero_mul]
  · intro hf
    have hp : HasDerivAt (fun s : ℝ => s ^ m) ((m : ℝ) * t ^ (m - 1)) t := hasDerivAt_pow m t
    have hcomp : HasDerivAt (fun s : ℝ => f (s ^ m)) (f' * ((m : ℝ) * t ^ (m - 1))) t :=
      hf.comp t hp
    rw [hcomp.deriv]
    cases m with
    | zero => simp
    | succ r =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  · intro hrec
    unfold hyp2F1Op
    have h := hrec k
    linear_combination h
  · unfold iFuncCoeff
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    have hfk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
    field_simp [hk1, hfk]
    ring
