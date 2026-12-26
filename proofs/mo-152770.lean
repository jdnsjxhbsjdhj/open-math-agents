import OMAStatements.S_mo_152770
import Mathlib

namespace OMA_H_S
open OMA.S_mo_152770

lemma q (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

lemma dpow (a r : ℝ) : HasDerivAt (fun x : ℝ => (1 + x ^ 2) ^ a) (2 * r * a * (1 + r ^ 2) ^ (a - 1)) r :=
  ((q r).const_add 1).rpow_const (Or.inl (by positivity))

lemma R (r y : ℝ) : (1 + r ^ 2) ^ (y - 1) = (1 + r ^ 2) ^ y / (1 + r ^ 2) :=
  Real.rpow_sub_one (by positivity) y

lemma key {f g : ℝ → ℝ} {c r : ℝ} (N : ℕ) (h1 : ∀ x, HasDerivAt f (g x) x) (h2 : HasDerivAt g c r) :
    radLap N f r = c + (N - 1) / r * g r := by
  rw [radLap, funext fun x => (h1 x).deriv, h2.deriv]

lemma E (N : ℕ) (r : ℝ) (h : 0 < (N : ℝ) - 2) : bubble N r ^ pCrit N = bubble N r / (1 + r ^ 2) ^ 2 := by
  rw [bubble, ← Real.rpow_mul (by positivity), ← Real.rpow_sub_natCast (by positivity)]
  congr 1
  rw [pCrit]
  field_simp
  ring

end OMA_H_S

open OMA.S_mo_152770 Filter OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_152770.main := by
  refine ⟨fun N hN => ?_, fun N r hN hr => ?_, fun N r hN hr => ?_⟩ <;>
    have h2 : (0:ℝ) < N - 2 := sub_pos.2 (by exact_mod_cast hN)
  · refine ⟨(one_lt_div h2).2 (by linarith), by norm_num [pCrit], by norm_num [pCrit], by norm_num [pCrit],
      by rw [pCrit]; field_simp; ring, ((tendsto_add_atTop_iff_nat 5).2
        (tendsto_natCast_div_add_atTop (-4 : ℝ))).congr fun k => by push_cast [pCrit]; ring⟩
  · refine ⟨by unfold bubble; positivity, by simp [bubble], (tendsto_rpow_neg_atTop (by linarith)).comp
      (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)), ?_⟩
    rw [E N r h2, key N (f := bubble N) (fun x => dpow _ x)
      ((((hasDerivAt_id' r).const_mul 2).mul_const _).mul (dpow _ r)), bubble]
    simp only [R]
    field_simp
    ring
  · refine ⟨?_, ?_, by norm_num [dilMode]; linarith, by simp [dilMode],
      fun h => mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by nlinarith)) (by positivity)⟩
    · refine ((Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).mul
        ((dpow _ _).comp 1 ((hasDerivAt_id' 1).mul_const r))).deriv.trans ?_
      simp only [Function.comp_apply, one_mul, Real.one_rpow, mul_one, dilMode]
      rw [show -((N : ℝ) / 2) = -((N - 2) / 2) - 1 by ring, R]
      field_simp
      ring
    · rw [linCrit, Real.rpow_sub_one (by unfold bubble; positivity), E N r h2,
        key N (f := dilMode N) (fun x => (((q x).const_sub 1).const_mul _).mul (dpow _ x))
          (((((hasDerivAt_id' r).const_mul 2).fun_neg.const_mul _).mul (dpow _ r)).add
            ((((q r).const_sub 1).const_mul _).mul
              ((((hasDerivAt_id' r).const_mul 2).mul_const _).mul (dpow _ r)))),
        dilMode, bubble, pCrit]
      simp only [R]
      field_simp
      ring
