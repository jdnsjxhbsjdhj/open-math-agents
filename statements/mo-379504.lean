import Mathlib

/-!
# Norm-`1` Units `M¹ ⊴ Mˣ` in Quaternion Algebras and `SL₂ ⊴ GL₂`

Source: https://mathoverflow.net/questions/379504 (question body on the
Jacquet–Langlands correspondence comparing `M_𝔸ˣ` and `GL₂(𝔸)` versus the
norm-`1` unit group `M_𝔸¹` and `SL₂(𝔸)`).

This statement formalizes the exact algebraic normal-subgroup and quotient
structures for both sides:
1. **Quaternion norm-`1` units:** for any commutative ring `R` and parameters
   `a b : R`, on the quaternion algebra `M := QuaternionAlgebra R a 0 b` with
   reduced norm `nrm x := x.re ^ 2 - a * x.imI ^ 2 - b * x.imJ ^ 2 + a * b * x.imK ^ 2`,
   `nrm` is multiplicative (`nrm (x * y) = nrm x * nrm y`), equals `1` at `1`,
   and the norm-`1` subgroup `M¹ := {u : Mˣ | nrm u.1 = 1}` is a normal
   subgroup of `Mˣ`.
2. **Split side `SL₂ ⊴ GL₂`:** for any commutative ring `R`, the determinant
   homomorphism `Matrix.GeneralLinearGroup.det : GL (Fin 2) R →* Rˣ` is
   surjective (split by `u ↦ !![u, 0; 0, 1]`) and induces a group isomorphism
   `(GL (Fin 2) R ⧸ Matrix.GeneralLinearGroup.det.ker) ≃* Rˣ`.

What is not formalized: adelic `L²`-spaces, automorphic representations, or the
Jacquet–Langlands correspondence for `M_𝔸¹` and `SL₂(𝔸)`.

Credit: @yhay81
-/

namespace OMA.S_mo_379504

theorem main : ∀ (R : Type) [CommRing R], (∀ (a b : R), let nrm : QuaternionAlgebra R a 0 b → R := fun x ↦ x.re ^ 2 - a * x.imI ^ 2 - b * x.imJ ^ 2 + a * b * x.imK ^ 2; (∀ x y : QuaternionAlgebra R a 0 b, nrm (x * y) = nrm x * nrm y) ∧ nrm 1 = 1) ∧ (∀ (a b : R), let nrm : QuaternionAlgebra R a 0 b → R := fun x ↦ x.re ^ 2 - a * x.imI ^ 2 - b * x.imJ ^ 2 + a * b * x.imK ^ 2; ∀ (u g : (QuaternionAlgebra R a 0 b)ˣ), nrm u.1 = 1 → nrm (g * u * g⁻¹).1 = 1) ∧ (Function.Surjective (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin 2) R →* Rˣ) ∧ Nonempty ((Matrix.GeneralLinearGroup (Fin 2) R ⧸ (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin 2) R →* Rˣ).ker) ≃* Rˣ)) := by sorry

end OMA.S_mo_379504
