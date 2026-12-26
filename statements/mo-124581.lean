import Mathlib

namespace OMA.S_mo_124581

/-- 高斯整数矩阵群的一个无挠有限指数子群具有下述迹集和短复长度谱。
用迹的平方消去提升到 SL₂ 时的符号。长度取正，扭角取主值。
在长度 arcosh 9 以下恰有题中所述的一对复长度。 -/
theorem main :
    ∃ Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) GaussianInt), Γ.FiniteIndex ∧
      (∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) ∧
      (∀ t : GaussianInt, (∃ g ∈ Γ, Matrix.trace g.val = t) ↔
        t.re % 4 = 2 ∧ t.im % 2 = 0) ∧
      ∀ ℓ θ : ℝ,
        (0 < ℓ ∧ ℓ < Real.arcosh 9 ∧ |θ| ≤ Real.pi ∧
          ∃ g ∈ Γ, GaussianInt.toComplex (Matrix.trace g.val) ^ 2 =
            2 + 2 * Complex.cosh ((ℓ : ℂ) + θ * Complex.I)) ↔
        ℓ = Real.arcosh (2 + Real.sqrt 5) ∧ |θ| = Real.arccos (2 - Real.sqrt 5) := by sorry

end OMA.S_mo_124581
