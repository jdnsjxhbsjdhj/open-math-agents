import OMAStatements.S_mo_164989
import Mathlib

open Filter

namespace OMA_Helpers

lemma sin_freq (a : ℝ) (P : ℝ → Prop) (h : ∀ᶠ x in atTop, P (Real.sin x)) :
    P (Real.sin a) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨n, hn⟩ := exists_nat_ge (N - a)
  have h1 := hN (a + n * (2 * Real.pi)) (by
    have h3 := Real.pi_gt_three
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith)
  rwa [Real.sin_add_nat_mul_two_pi] at h1

lemma not_le : ¬ (∀ᶠ x in atTop, Real.sin x ≤ 0) := fun h => by
  have := sin_freq (Real.pi / 2) (fun y => y ≤ 0) h
  rw [Real.sin_pi_div_two] at this
  linarith

lemma not_ge : ¬ (∀ᶠ x in atTop, 0 ≤ Real.sin x) := fun h => by
  have := sin_freq (-(Real.pi / 2)) (fun y => 0 ≤ y) h
  rw [Real.sin_neg, Real.sin_pi_div_two] at this
  linarith

lemma poly_sign (p : Polynomial ℝ) (hp : p ≠ 0) :
    (∀ᶠ x in atTop, 0 < p.eval x) ∨ (∀ᶠ x in atTop, p.eval x < 0) := by
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp
  by_cases hd : 0 < p.degree
  · rcases lt_or_gt_of_ne hl with h | h
    · exact Or.inr ((p.tendsto_atBot_of_leadingCoeff_nonpos hd h.le).eventually_lt_atBot 0)
    · exact Or.inl ((p.tendsto_atTop_of_leadingCoeff_nonneg hd h.le).eventually_gt_atTop 0)
  · have hc := Polynomial.eq_C_of_degree_le_zero (not_lt.1 hd)
    have h0 : p.coeff 0 ≠ 0 := fun h => hp (by rw [hc, h, Polynomial.C_0])
    rw [hc]
    simp only [Polynomial.eval_C]
    rcases lt_or_gt_of_ne h0 with h | h
    · exact Or.inr (Eventually.of_forall fun _ => h)
    · exact Or.inl (Eventually.of_forall fun _ => h)

lemma poly_ne (p : Polynomial ℝ) (hp : p ≠ 0) : ∀ᶠ x in atTop, p.eval x ≠ 0 := by
  rcases poly_sign p hp with h | h
  · exact h.mono fun _ h => h.ne'
  · exact h.mono fun _ h => h.ne

lemma diff_eq (a b c d : ℝ) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = ((a * d - c * b) * (b * d)) / (b * d) ^ 2 := by
  field_simp

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_164989.main := by
  refine ⟨⟨not_le, not_ge⟩, ⟨fun x => max (Real.sin x) 0, fun x => max (-Real.sin x) 0, ?_, ?_, ?_⟩,
    poly_sign, ?_, ⟨fun c => eventually_gt_atTop c, ?_⟩, ?_, ?_, ?_⟩
  · intro h
    exact not_le (h.mono fun x hx => (le_max_left _ _).trans (le_of_eq hx))
  · intro h
    refine not_ge (h.mono fun x hx => ?_)
    have h1 : -Real.sin x ≤ 0 := (le_max_left _ _).trans (le_of_eq hx)
    linarith
  · refine Eventually.of_forall fun x => ?_
    change max (Real.sin x) 0 * max (-Real.sin x) 0 = 0
    rcases le_total (Real.sin x) 0 with h | h
    · rw [max_eq_right h, zero_mul]
    · rw [max_eq_right (neg_nonpos.2 h), mul_zero]
  · intro p q r s hq hs
    have key : ∀ x : ℝ, q.eval x ≠ 0 → s.eval x ≠ 0 →
        p.eval x / q.eval x - r.eval x / s.eval x =
          ((p * s - r * q) * (q * s)).eval x / (q.eval x * s.eval x) ^ 2 := by
      intro x h1 h2
      rw [diff_eq _ _ _ _ h1 h2]
      simp
    by_cases ht : (p * s - r * q) * (q * s) = 0
    · left
      filter_upwards [poly_ne q hq, poly_ne s hs] with x h1 h2
      have := key x h1 h2
      rw [ht, Polynomial.eval_zero, zero_div] at this
      exact (sub_eq_zero.1 this).le
    · rcases poly_sign _ ht with h | h
      · right
        filter_upwards [poly_ne q hq, poly_ne s hs, h] with x h1 h2 h3
        have := key x h1 h2
        exact sub_nonneg.1 (this ▸ div_nonneg h3.le (sq_nonneg _))
      · left
        filter_upwards [poly_ne q hq, poly_ne s hs, h] with x h1 h2 h3
        have := key x h1 h2
        exact sub_nonpos.1 (this ▸ div_nonpos_of_nonpos_of_nonneg h3.le (sq_nonneg _))
  · intro ε hε
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (1 / ε)] with x h0 h1
    exact ⟨one_div_pos.2 h0, (one_div_lt hε h0).1 h1⟩
  · intro p
    filter_upwards [(Polynomial.tendsto_div_exp_atTop p).eventually_lt_const one_pos] with x hx
    exact (div_lt_one (Real.exp_pos x)).1 hx
  · exact fun c => Real.tendsto_log_atTop.eventually_gt_atTop c
  · intro ε hε
    filter_upwards [(isLittleO_log_rpow_atTop hε).bound (show (0 : ℝ) < 1 / 2 by norm_num),
      eventually_gt_atTop 0] with x hx h0
    have hp := Real.rpow_pos_of_pos h0 ε
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp] at hx
    have := le_abs_self (Real.log x)
    linarith
