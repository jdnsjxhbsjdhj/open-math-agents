import OMAStatements.S_mo_82223
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

-- Original formal disproof by @ChimdinduDenalexOrakwue (#32693). Incumbent by @AmitPinchasi (#91179).
-- Formal proof history in #32693, #37826, #60471, #91179.
-- The six-cell probability table separates the two suprema by explicit variance bounds.
-- Perplexity Claude Opus 5.6 High drafted the shortening.
-- Codex GPT-6.3 Astra independently checked this version.
open OMA.S_mo_82223

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82223.main) := by
  intro h
  -- The left function 1, 0, -1 has correlation 1/2 with the right event; no left event reaches 2/5.
  let w : Fin 3 → Fin 2 → ℝ := fun i j =>
    if i = 1 then 3 / 8 else if i = 0 ↔ j = 0 then 1 / 8 else 0
  have ⟨p, q, r⟩ : (∀ f g, covariance w f g = (g 0 - g 1) * (f 0 - f 2) / 16) ∧
      (∀ f, varLeft w f = (f 0 - f 2) ^ 2 / 16 + 3 / 64 * (f 0 + f 2 - 2 * f 1) ^ 2) ∧
      ∀ g, varRight w g = (g 0 - g 1) ^ 2 / 4 := by
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp [covariance, varLeft, varRight, meanLeft, meanRight,
      Fin.sum_univ_three, w] <;> ring
  have k c f g (z : 0 ≤ c) (a : 0 < varLeft w f) (b : 0 < varRight w g)
      (h : covariance w f g ^ 2 ≤ c ^ 2 * (varLeft w f * varRight w g)) : correlation w f g ≤ c :=
    (div_le_iff₀ (Real.sqrt_pos.2 (mul_pos a b))).2 (abs_le_of_sq_le_sq'
      (by rwa [mul_pow, Real.sq_sqrt (mul_pos a b).le]) (by positivity)).2
  have u : 1 / 2 ≤ sSup (allCorrelations w) := le_csSup ⟨1 / 2, by
      rintro _ ⟨f, g, a, b, rfl⟩
      refine k _ _ _ (by norm_num) a b ?_
      rw [p, q, r]
      linarith [sq_nonneg ((g 0 - g 1) * (f 0 + f 2 - 2 * f 1))]⟩
    ⟨![1, 0, -1], ![1, 0], by simp [q], by simp [r], by
      simp [correlation, p, q, r]; norm_num⟩
  have l : sSup (indicatorCorrelations w) ≤ 2 / 5 := Real.sSup_le (by
    rintro _ ⟨a, b, x, y, rfl⟩
    refine k _ _ _ (by norm_num) x y ?_
    rw [p, q, r]
    simp only [indicator]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases b 0 <;> cases b 1 <;> norm_num) (by norm_num)
  rw [h 3 2 w ⟨fun i j => by dsimp only [w]; split_ifs <;> norm_num, by
    simp [Fin.sum_univ_three, w]; norm_num⟩] at u
  linarith
