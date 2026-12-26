import OMAStatements.S_mo_313858
import Mathlib

open OMA.S_mo_313858

private lemma rpow_add_le_add_rpow (α a b : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ α ≤ a ^ α + b ^ α := by
  by_cases hs : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0; simp [Real.zero_rpow hα0.ne']
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hs)
    have h1 : (a / (a + b)) ^ α ≥ a / (a + b) :=
      Real.self_le_rpow_of_le_one (div_nonneg ha hpos.le)
        ((div_le_one hpos).mpr (by linarith)) hα1.le
    have h2 : (b / (a + b)) ^ α ≥ b / (a + b) :=
      Real.self_le_rpow_of_le_one (div_nonneg hb hpos.le)
        ((div_le_one hpos).mpr (by linarith)) hα1.le
    have hsum : (1 : ℝ) ≤ (a / (a + b)) ^ α + (b / (a + b)) ^ α := by
      have : a / (a + b) + b / (a + b) = 1 := by field_simp [hpos.ne']
      linarith
    rw [Real.div_rpow ha hpos.le, Real.div_rpow hb hpos.le, ← add_div] at hsum
    have hpr : 0 < (a + b) ^ α := Real.rpow_pos_of_pos hpos α
    simpa only [one_mul] using (le_div_iff₀ hpr).mp hsum

theorem OMA.solution : type_of% @OMA.S_mo_313858.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Iterate formula, contraction hierarchy, and unbounded ratio
    intro lam mu hmu hml hl2
    refine ⟨?_, ?_, ?_⟩
    · intro n p
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        ext <;> simp [linSol, pow_succ'] <;> ring
    · intro n hn
      have hn0 : n ≠ 0 := by omega
      exact ⟨pow_lt_pow_left₀ hml hmu.le hn0,
             pow_lt_pow_left₀ hl2 (by linarith) hn0,
             pow_lt_one₀ (by norm_num) (by norm_num) hn0,
             one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hn0⟩
    · have hgt : 1 < lam / mu := (one_lt_div hmu).mpr hml
      exact tendsto_pow_atTop_atTop_of_one_lt hgt
  · -- (2) Weak-vs-strong Holder exponent beta = log lam / log mu in (0, 1)
    intro lam mu hmu hml hl1
    dsimp only
    have hl_pos : 0 < lam := lt_trans hmu hml
    have hlog_mu : Real.log mu < 0 := Real.log_neg hmu (lt_trans hml hl1)
    have hlog_lam : Real.log lam < 0 := Real.log_neg hl_pos hl1
    have hlog_lt : Real.log mu < Real.log lam := Real.log_lt_log hmu hml
    refine ⟨div_pos_of_neg_of_neg hlog_lam hlog_mu,
            (div_lt_one_of_neg hlog_mu).mpr hlog_lt, ?_⟩
    rw [Real.rpow_def_of_pos hmu]
    have hcancel : Real.log mu * (Real.log lam / Real.log mu) = Real.log lam :=
      mul_div_cancel₀ _ hlog_mu.ne
    rw [hcancel, Real.exp_log hl_pos]
  · -- (3) x^alpha is globally alpha-Holder yet not Lipschitz on [0, 1]
    intro α hα0 hα1
    constructor
    · intro x y hx hy
      rcases le_or_gt y x with hyx | hxy
      · have hmono : y ^ α ≤ x ^ α := Real.rpow_le_rpow hy hyx hα0.le
        rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hyx)]
        have h := rpow_add_le_add_rpow α (x - y) y hα0 hα1 (sub_nonneg.mpr hyx) hy
        rw [sub_add_cancel] at h
        linarith
      · have hmono : x ^ α ≤ y ^ α := Real.rpow_le_rpow hx hxy.le hα0.le
        rw [abs_sub_comm, abs_sub_comm x y,
            abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hxy.le)]
        have h := rpow_add_le_add_rpow α (y - x) x hα0 hα1 (sub_nonneg.mpr hxy.le) hx
        rw [sub_add_cancel] at h
        linarith
    · intro L hL
      set M : ℝ := max (2 * L) 2
      have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      have hM_gt1 : 1 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      have hML : L < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      set x : ℝ := M ^ (-(1 / (1 - α)))
      have hx_pos : 0 < x := Real.rpow_pos_of_pos hM_pos _
      have hx_le1 : x ≤ 1 := by
        exact Real.rpow_le_one_of_one_le_of_nonpos hM_gt1.le
          (neg_nonpos.mpr (div_nonneg zero_le_one (by linarith)))
      have hratio : x ^ α / x = M := by
        rw [show x ^ α / x = x ^ (α - 1) from by
          rw [Real.rpow_sub hx_pos, Real.rpow_one]]
        rw [← Real.rpow_mul hM_pos.le]
        have hexp : -(1 / (1 - α)) * (α - 1) = 1 := by
          field_simp [show 1 - α ≠ 0 by linarith]; ring
        rw [hexp, Real.rpow_one]
      have hlt : L * x < x ^ α := by
        have := mul_lt_mul_of_pos_right hML hx_pos
        have hmx : M * x = x ^ α := (eq_div_iff hx_pos.ne').mp hratio.symm
        linarith
      exact ⟨x, hx_pos, hx_le1, hlt⟩
