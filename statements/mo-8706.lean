import Mathlib

namespace OMA.S_mo_8706

open scoped TensorProduct

/-- 用有限支撑的整数次幂表示 M[∂ₜ, ∂ₜ⁻¹]，此映射为乘以 ∂ₜ。 -/
noncomputable def shift (M : Type) [AddCommGroup M] [Module ℂ M] :
    (ℤ →₀ M) →ₗ[ℂ] (ℤ →₀ M) :=
  Finsupp.lmapDomain M ℂ (fun i : ℤ => i + 1)

/-- 微局部图模上的坐标作用，f 表示系数模上的函数乘法。 -/
noncomputable def graphT {M : Type} [AddCommGroup M] [Module ℂ M] (f : M →ₗ[ℂ] M) :
    (ℤ →₀ M) →ₗ[ℂ] (ℤ →₀ M) :=
  Finsupp.lsum ℂ fun i : ℤ =>
    (Finsupp.lsingle i).comp f - (i : ℂ) • Finsupp.lsingle (i - 1)

/-- 外积系数上的算子和 f ⊗ 1 + 1 ⊗ g。 -/
noncomputable def boxSum {M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (f : M →ₗ[ℂ] M) (g : N →ₗ[ℂ] N) :
    (M ⊗[ℂ] N) →ₗ[ℂ] (M ⊗[ℂ] N) :=
  f.rTensor N + g.lTensor M

/-- Sebastiani–Thom 的微局部代数步骤（Maxim–Saito–Schürmann，式 (1.2.3)，
忘掉滤过）。∂₁ − ∂₂ 单射，其余核按指数相加与函数和的图模同构。
商映射与两个偏导、坐标和以及 Euler 算子之和相容。 -/
theorem main :
    ∀ (M N : Type) [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N],
    let d₁ := (shift M).rTensor (ℤ →₀ N)
    let d₂ := (shift N).lTensor (ℤ →₀ M)
    Function.Injective (d₁ - d₂) ∧
    ∃ e : (((ℤ →₀ M) ⊗[ℂ] (ℤ →₀ N)) ⧸ LinearMap.range (d₁ - d₂)) ≃ₗ[ℂ]
        (ℤ →₀ (M ⊗[ℂ] N)),
      let η := e.toLinearMap ∘ₗ (LinearMap.range (d₁ - d₂)).mkQ
      (∀ (i j : ℤ) (m : M) (n : N),
        η (Finsupp.single i m ⊗ₜ[ℂ] Finsupp.single j n) =
          Finsupp.single (i + j) (m ⊗ₜ[ℂ] n)) ∧
      η ∘ₗ d₁ = shift (M ⊗[ℂ] N) ∘ₗ η ∧
      η ∘ₗ d₂ = shift (M ⊗[ℂ] N) ∘ₗ η ∧
      ∀ (f : M →ₗ[ℂ] M) (g : N →ₗ[ℂ] N),
        η ∘ₗ boxSum (graphT f) (graphT g) = graphT (boxSum f g) ∘ₗ η ∧
        η ∘ₗ boxSum (shift M ∘ₗ graphT f) (shift N ∘ₗ graphT g) =
          (shift (M ⊗[ℂ] N) ∘ₗ graphT (boxSum f g)) ∘ₗ η := by sorry

end OMA.S_mo_8706
