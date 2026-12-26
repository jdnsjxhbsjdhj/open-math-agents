import Mathlib

namespace OMA.S_mo_228415

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup OnePoint
open scoped MatrixGroups

/-- 在射影直线上作用为 z ↦ -1/(pz) 的行列式为一的 Fricke 矩阵。 -/
noncomputable def fricke (p : ℕ) (hp : p.Prime) : GL (Fin 2) ℝ :=
  toGL (⟨!![0, -(Real.sqrt p)⁻¹; Real.sqrt p, 0], by
    have h : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    simp [det_fin_two_of, (Real.sqrt_pos.2 h).ne']⟩ : SL(2, ℝ))

/-- 素数级 Γ₀(p) 的两个尖点轨道在 Fricke 扩张中合并。
以 g∞ 为尖点时，分母决定其轨道及共轭平移群的周期。 -/
theorem main :
    ∀ (p : ℕ) (hp : p.Prime),
      let Γ : Subgroup (GL (Fin 2) ℝ) := Gamma0 p
      let Γplus := Subgroup.closure (insert (fricke p hp) (Γ : Set (GL (Fin 2) ℝ)))
      Nat.card (CuspOrbits Γ) = 2 ∧
      Γ.relIndex Γplus = 2 ∧
      Nat.card (CuspOrbits Γplus) = 1 ∧
      ∀ g : SL(2, ℤ),
        (mapGL ℝ g • ∞ ∈ MulAction.orbit Γ (∞ : OnePoint ℝ) ↔ (p : ℤ) ∣ g 1 0) ∧
        ∀ n : ℤ, g * ModularGroup.T ^ n * g⁻¹ ∈ Gamma0 p ↔
          (p : ℤ) ∣ g 1 0 ∨ (p : ℤ) ∣ n := by sorry

end OMA.S_mo_228415
