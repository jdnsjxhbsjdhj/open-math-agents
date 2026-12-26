import Mathlib

namespace OMA.S_mo_432160

open scoped TensorProduct
open CommAlgCat

/-- 仿射常值族 Spec A 在幂零增厚 R → Ω 上的特化。
只要求几何纤维上的有限 étale 代数能从 A 下降，这是 π₁-properness
在该域扩张下给出的本质满性。结论还包括所有态射的唯一提升。 -/
theorem main :
    ∀ (k : Type) [Field k] (A R : Type) [CommRing A] [CommRing R]
      [Algebra k A] [Algebra k R] (Ω : Type) [Field Ω] [Algebra k Ω]
      (q : R →ₐ[k] Ω), Function.Surjective q → IsNilpotent (RingHom.ker q) →
      (FiniteEtale.baseChange.{0} A (A ⊗[k] Ω)).EssSurj →
      letI := (Algebra.TensorProduct.map (AlgHom.id A A) q).toRingHom.toAlgebra
      (FiniteEtale.baseChange.{0} (A ⊗[k] R) (A ⊗[k] Ω)).IsEquivalence := by sorry

end OMA.S_mo_432160
