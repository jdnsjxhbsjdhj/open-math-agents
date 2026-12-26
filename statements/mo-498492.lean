import Mathlib

namespace OMA.S_mo_498492

/-- 问题 A 中 Ω 背景参数的一种归一化。在非零参数区，两个分量依次为 k 和 λ。 -/
noncomputable def omegaParams (e : ℂˣ × ℂˣ) : ℂˣ × ℂˣ :=
  (e.1 / e.2, e.1 * e.2)

/-- 该参数映射是二重覆盖。对偶 (k, λ) ↦ (k⁻¹, λ) 的连续提升恰为交换及其同时变号。
沿单项式曲线连续选取 Ω 参数有一个奇偶性障碍，特别是固定 λ 时不能全局连续选取。 -/
theorem main :
    IsCoveringMap omegaParams ∧
    (∀ p : ℂˣ × ℂˣ, ∃ e : ℂˣ × ℂˣ, e ≠ (-e.1, -e.2) ∧
      ∀ x, omegaParams x = p ↔ x = e ∨ x = (-e.1, -e.2)) ∧
    (∀ F : ℂˣ × ℂˣ → ℂˣ × ℂˣ, Continuous F →
      ((∀ e, omegaParams (F e) = ((omegaParams e).1⁻¹, (omegaParams e).2)) ↔
        F = Prod.swap ∨ F = fun e => (-e.2, -e.1))) ∧
    (∀ (k₀ l₀ : ℂˣ) (m n : ℤ),
      (∃ s : ℂˣ → ℂˣ × ℂˣ, Continuous s ∧
        ∀ z, omegaParams (s z) = (k₀ * z ^ m, l₀ * z ^ n)) ↔ Even (m + n)) := by sorry

end OMA.S_mo_498492
