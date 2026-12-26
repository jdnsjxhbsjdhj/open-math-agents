import OMAStatements.S_mo_486261
import Mathlib

namespace OMA_H_S
open OMA.S_mo_486261 Real

lemma dQ {ω r θ t : ℝ} : HasDerivAt (orbQ ω r θ) (ω * orbP ω r θ t) t :=
  ((((hasDerivAt_id t).const_mul ω).const_add θ).cos.const_mul r).congr_deriv
    (by simp [orbP]; ring)

lemma dP {ω r θ t : ℝ} : HasDerivAt (orbP ω r θ) (-ω * orbQ ω r θ t) t :=
  ((((hasDerivAt_id t).const_mul ω).const_add θ).sin.const_mul (-r)).congr_deriv
    (by simp [orbQ]; ring)

lemma act {ω r θ t : ℝ} : actionVar (orbQ ω r θ t) (orbP ω r θ t) = r ^ 2 / 2 := by
  unfold actionVar orbQ orbP
  linear_combination (r^2/2) * cos_sq_add_sin_sq (θ + ω * t)

lemma key {ω r θ t : ℝ} :
    orbP ω r θ t * deriv (orbQ ω r θ) t - orbQ ω r θ t * deriv (orbP ω r θ) t = ω * r ^ 2 := by
  have a := @act ω r θ t
  rw [dQ.deriv, dP.deriv]
  unfold actionVar at a
  linear_combination 2 * ω * a

lemma recover {r x y : ℝ} (hr : 0 < r) (hc : r * cos x = r * cos y)
    (hs : -r * sin x = -r * sin y) : ∃ k : ℤ, k * (2 * π) = x - y :=
  (cos_eq_one_iff _).1 (by
    rw [cos_sub, mul_left_cancel₀ hr.ne' hc, mul_left_cancel₀ (neg_ne_zero.2 hr.ne') hs]
    linear_combination cos_sq_add_sin_sq y)

lemma per (ω r θ T : ℝ) (k : ℤ) (h : ω * T = k * (2 * π)) (t : ℝ) :
    orbQ ω r θ (t + T) = orbQ ω r θ t ∧ orbP ω r θ (t + T) = orbP ω r θ t := by
  have e : θ + ω * (t + T) = (θ + ω * t) + k * (2 * π) := by rw [← h]; ring
  unfold orbQ orbP
  rw [e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

end OMA_H_S

open OMA.S_mo_486261 Real OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_486261.main := by
  refine ⟨?_, fun _ _ _ _ _ _ _ => ⟨act, by unfold hamOsc; rw [act, act], dQ, dP⟩, ?_, ?_, ?_⟩
  · intros
    unfold pb2
    refine ⟨by ring, by ring, by ring⟩
  · intro ω₁ ω₂ r₁ r₂ θ₁ θ₂ h1 h2 hr1 hr2
    constructor
    · rintro ⟨T, hT, h⟩
      obtain ⟨a, b, c, d⟩ := h 0
      obtain ⟨m, hm⟩ := recover hr1 a b
      obtain ⟨n, hn⟩ := recover hr2 c d
      have : (n:ℝ) ≠ 0 := by
        rintro h0
        rw [h0] at hn
        linarith [mul_pos h2 hT]
      refine ⟨m / n, ?_⟩
      push_cast
      rw [div_eq_div_iff this h2.ne']
      exact mul_right_cancel₀ two_pi_pos.ne' (by linear_combination ω₂ * hm - ω₁ * hn)
    · rintro ⟨q, hq⟩
      have hd : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
      refine ⟨2 * π * q.den / ω₂, by positivity, fun t => ?_⟩
      have A := per ω₁ r₁ θ₁ (2 * π * q.den / ω₂) q.num (by
        rw [Rat.cast_def, div_eq_div_iff hd.ne' h2.ne'] at hq
        field_simp
        linear_combination -hq) t
      have B := per ω₂ r₂ θ₂ (2 * π * q.den / ω₂) q.den (by push_cast; field_simp) t
      exact ⟨A.1, A.2, B.1, B.2⟩
  · intros
    simp only [key, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  · rintro r₁ r₂ θ₁ θ₂ α t₁ t₂ hr1 hr2 hα ⟨a, b, c, d⟩
    obtain ⟨m, hm⟩ := recover hr1 a b
    obtain ⟨n, hn⟩ := recover hr2 c d
    exact hα ((cos_eq_one_iff _).2 ⟨m - n, by push_cast; linear_combination hm - hn⟩)
