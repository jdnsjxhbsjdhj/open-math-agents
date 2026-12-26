import Mathlib

namespace OMA.S_mo_143849

/-- 在实正交直和 ℝ^(n+1) ⊕ ℂ 中实现环境球面 S^(n+2)。 -/
abbrev Ambient (n : ℕ) :=
  ↥(Metric.sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin (n + 1)) × ℂ)) 1)

/-- 标准余维二球结 S^n，由复坐标为零的点组成。 -/
def equator (n : ℕ) : Set (Ambient n) := {p | p.val.snd = 0}

/-- 环境同胚限制为补空间的同胚，并保持对应基点的基本群。
这适用于球结和 S^(n-1) × S¹ 的嵌入，无需假设基本群交换。
若 K 能由环境同胚送到标准赤道，则补空间同胚于 ℝ^(n+1) × S¹，
且在每个基点的基本群均为无限循环群。 -/
theorem main :
    ∀ (n : ℕ) (K : Set (Ambient n)),
      (∀ (L : Set (Ambient n)) (h : Ambient n ≃ₜ Ambient n), h '' K = L →
        ∃ e : ↥(Kᶜ) ≃ₜ ↥(Lᶜ), ∀ x : ↥(Kᶜ),
          (e x).val = h x.val ∧
          Nonempty (FundamentalGroup ↥(Kᶜ) x ≃* FundamentalGroup ↥(Lᶜ) (e x))) ∧
      ((∃ h : Ambient n ≃ₜ Ambient n, h '' K = equator n) →
        Nonempty (↥(Kᶜ) ≃ₜ (EuclideanSpace ℝ (Fin (n + 1)) × Circle)) ∧
        ∀ x : ↥(Kᶜ), Nonempty (FundamentalGroup ↥(Kᶜ) x ≃* Multiplicative ℤ)) := by sorry

end OMA.S_mo_143849
