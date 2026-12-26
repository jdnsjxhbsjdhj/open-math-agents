import Mathlib

namespace OMA.S_mo_336616

/-- 有限递增过滤。最后一个条件说，商空间 W i / W (i-1) 上的每个特征值都属于 P i。 -/
def HasPureGraded {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (P : ℤ → Set K) (F : Module.End K V) (W : ℤ → Submodule K V) : Prop :=
  Monotone W ∧ (∃ a, W a = ⊥) ∧ (∃ b, W b = ⊤) ∧
  (∀ i, ∀ x ∈ W i, F x ∈ W i) ∧
  ∀ i μ x, x ∈ W i → x ∉ W (i - 1) → F x - μ • x ∈ W (i - 1) → μ ∈ P i

/-- 选定算子后，将同一权的广义特征空间合并。 -/
noncomputable def weightSpace {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (P : ℤ → Set K) (F : Module.End K V) (i : ℤ) : Submodule K V :=
  ⨆ μ ∈ P i, F.maxGenEigenspace μ

/-- 有限维的 Frobenius 分裂。纯权谱互不相交，且特征值相乘时权相加。
所得分次恢复原过滤，交织映射保分次且对过滤严格，张量积分次诱导卷积过滤。 -/
theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (P : ℤ → Set K),
    (∀ i j μ, μ ∈ P i → μ ∈ P j → i = j) →
    (∀ i j μ ν, μ ∈ P i → ν ∈ P j → μ * ν ∈ P (i + j)) →
    ∀ (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (F : Module.End K V) (W : ℤ → Submodule K V), HasPureGraded P F W →
    DirectSum.IsInternal (weightSpace P F) ∧
    (∀ n, W n = ⨆ i ≤ n, weightSpace P F i) ∧
    ∀ (U : Type) [AddCommGroup U] [Module K U] [FiniteDimensional K U]
      (G : Module.End K U) (L : ℤ → Submodule K U), HasPureGraded P G L →
    (∀ f : V →ₗ[K] U, (∀ x, f (F x) = G (f x)) → ∀ n,
      (weightSpace P F n).map f ≤ weightSpace P G n ∧
      (W n).map f = L n ⊓ LinearMap.range f) ∧
    (∀ n : ℤ, weightSpace P (TensorProduct.map F G) n =
      ⨆ i : ℤ, Submodule.map₂ (TensorProduct.mk K V U)
        (weightSpace P F i) (weightSpace P G (n - i))) ∧
    (∀ n : ℤ, (⨆ i : ℤ, Submodule.map₂ (TensorProduct.mk K V U) (W i) (L (n - i))) =
      ⨆ k ≤ n, weightSpace P (TensorProduct.map F G) k) := by sorry

end OMA.S_mo_336616
