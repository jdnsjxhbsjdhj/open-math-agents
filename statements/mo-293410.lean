import Mathlib

namespace OMA.S_mo_293410

open SymmetricAlgebra
open scoped TensorProduct

/-- 在交换 ℚ-代数上的模中，余平方零扩张到对称代数的映射在约化部分
唯一经过一次项。这也给出对称代数作为双代数时的全忠实性。 -/
theorem main :
    ∀ (R : Type) [CommRing R] [Algebra ℚ R]
      (X Y : Type) [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y],
    (∀ g : X →ₗ[R] SymmetricAlgebra R Y,
      (∀ x, Coalgebra.comul (R := R) (g x) = g x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] g x) ↔
        ∃! f : X →ₗ[R] Y, (ι R Y).comp f = g) ∧
    (∃ e : (X →ₗ[R] Y) ≃ (SymmetricAlgebra R X →ₐc[R] SymmetricAlgebra R Y),
      ∀ (f : X →ₗ[R] Y) (x : X), e f (ι R X x) = ι R Y (f x)) := by sorry

end OMA.S_mo_293410
