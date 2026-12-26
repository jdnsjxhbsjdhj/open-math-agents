import Mathlib

namespace OMA.S_mo_22873

/-- 由给定曲线类生成的闭凸锥，坐标取自数值除子格的一组基。 -/
def curveCone {ρ : ℕ} (s : Set (Fin ρ → ℝ)) : ProperCone ℝ (Fin ρ → ℝ) :=
  Submodule.closure (PointedCone.hull ℝ s)

/-- 沿一个射影空间作 Mukai flop 的数值判据。ℓ 是中心内的直线类，
c i 遍历不包含在中心内的不可约曲线的类，m i 是其严格变换与例外除子的交数。
在除子严格变换给出的坐标下，新的直线类为 -ℓ，其余曲线类为 c i + m i • ℓ。

假设原闭曲线锥上存在严格正的线性泛函。新闭曲线锥上存在严格正的整系数
泛函，当且仅当 ℓ 不属于其余原曲线类生成的闭凸锥，且交数受原曲线类的
范数一致控制。这里证明的是射影性问题中的数值部分。 -/
theorem main :
    ∀ (ρ : ℕ) (ι : Type) (ℓ : Fin ρ → ℝ) (c : ι → Fin ρ → ℝ) (m : ι → ℝ),
      ℓ ≠ 0 → (∀ i, 0 ≤ m i) →
      (∃ H : (Fin ρ → ℝ) →L[ℝ] ℝ,
        ∀ x ∈ curveCone (insert ℓ (Set.range c)), x ≠ 0 → 0 < H x) →
      ((∃ D : Fin ρ → ℤ,
          ∀ x ∈ curveCone (insert (-ℓ) (Set.range fun i => c i + m i • ℓ)),
            x ≠ 0 → 0 < (fun j => (D j : ℝ)) ⬝ᵥ x) ↔
        ℓ ∉ curveCone (Set.range c) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ i, m i ≤ B * ‖c i‖) := by sorry

end OMA.S_mo_22873
