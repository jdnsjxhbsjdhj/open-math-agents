import OMAStatements.S_mo_294365
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_294365.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro h
    have h2 : Real.exp 1 = Real.exp (-1) := by
      have := congrArg Complex.re h
      rw [← Complex.ofReal_one, ← Complex.ofReal_neg, Complex.exp_ofReal_re,
        Complex.exp_ofReal_re] at this
      exact this
    have := Real.exp_injective h2
    norm_num at this
  · intro z
    simp [Complex.exp_ne_zero]
  · intro z
    rw [Complex.exp_neg, inv_eq_one]
  · intro z
    rw [Complex.exp_neg, inv_eq_iff_eq_inv, inv_neg, inv_one]
  · intro q Tf Tg S ef eg e0 hq h1 h2 h3
    have hq' : (5 : ℝ) ≤ q := by exact_mod_cast hq
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  · intro a b c d a' b' c' d' z1 z2 z3 _ _ h12 h13 h23 h z hz hz'
    obtain ⟨u1, v1, e1⟩ := h z1 (by simp)
    obtain ⟨u2, v2, e2⟩ := h z2 (by simp)
    obtain ⟨u3, v3, e3⟩ := h z3 (by simp)
    rw [div_eq_div_iff u1 v1] at e1
    rw [div_eq_div_iff u2 v2] at e2
    rw [div_eq_div_iff u3 v3] at e3
    rw [div_eq_div_iff hz hz']
    have k12 : (a * c' - a' * c) * (z1 + z2) + (a * d' + b * c' - a' * d - b' * c) = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr h12)
      linear_combination e1 - e2
    have k13 : (a * c' - a' * c) * (z1 + z3) + (a * d' + b * c' - a' * d - b' * c) = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr h13)
      linear_combination e1 - e3
    have kA : a * c' - a' * c = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr h23)
      linear_combination k12 - k13
    linear_combination e1 + (z - z1) * k12 + (z - z1) * (z - z2) * kA
  · intro q r h hr
    have h1 : ∑ _i : Fin q, (1 / 2 : ℝ) ≤ ∑ i : Fin q, (1 - r i) :=
      Finset.sum_le_sum fun i _ => by linarith [hr i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (q : ℝ) ≤ 4 := by linarith
    exact_mod_cast h2
