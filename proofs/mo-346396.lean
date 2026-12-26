import OMAStatements.S_mo_346396
import Mathlib

open OMA.S_mo_346396

theorem OMA.solution : type_of% @OMA.S_mo_346396.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Round-sphere scalar curvature positivity and dilation scaling
    intro n r c hn hr hc
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    refine ⟨?_, ?_⟩
    · unfold sphereScalar
      exact div_pos (mul_pos (by linarith) (by linarith)) (pow_pos hr 2)
    · unfold sphereScalar
      field_simp [hr.ne', hc.ne']
  · -- (2) Unit sphere scalar curvatures S^2, S^3, S^4
    unfold sphereScalar; norm_num
  · -- (3) Product metric PSC preservation
    intro R1 R2 h1 h2; linarith
  · -- (4) Lichnerowicz vanishing
    intro gradSq spinSq c hg hs hc heq
    have hprod_nn : 0 ≤ (c / 4) * spinSq := mul_nonneg (by positivity) hs
    have hg0 : gradSq = 0 := by linarith
    have hp0 : (c / 4) * spinSq = 0 := by linarith
    exact ⟨hg0, (mul_eq_zero.mp hp0).resolve_left (by positivity)⟩
  · -- (5) Carr/Hitchin dimension classes and n = 4 Yamabe exponents
    exact ⟨fun k hk => ⟨by omega, by omega⟩,
      fun n hn hmod => ⟨by omega, by omega⟩,
      by norm_num, by norm_num⟩
