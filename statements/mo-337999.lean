import Mathlib

/-!
Source: https://mathoverflow.net/questions/337999
Credit: @Kay0k1

Are star products on a Poisson-Lie group that are compatible with the group law the same thing as
deformations of the coproduct of Ug, and are both governed by a Maurer-Cartan equation?

K is a commutative ring of deformation parameters, for example k[ħ]/ħ^m, and H is a K-algebra
that is free as a K-module, for example K ⊗ Ug. Elements of the dual of H are functions near the
identity of the group (formal jets), and elements of the dual of H ⊗ H are functions of two group
variables. A linear map Δ : H → H ⊗ H is the same as a star product given by left invariant
bidifferential operators evaluated at the identity:  (f ⋆ g)(x) = (f ⊗ g)(Δ x).
-/

namespace OMA.S_mo_337999

open TensorProduct

variable {K H : Type} [CommRing K] [Ring H] [Algebra K H]

/-- The external product of two functionals. -/
noncomputable def extP {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (f : Module.Dual K M) (g : Module.Dual K N) : Module.Dual K (M ⊗[K] N) :=
  LinearMap.mul' K K ∘ₗ TensorProduct.map f g

/-- The star product attached to Δ. -/
noncomputable def starP (Δ : H →ₗ[K] H ⊗[K] H) (f g : Module.Dual K H) : Module.Dual K H :=
  extP f g ∘ₗ Δ

/-- Pullback of a function along the group law: f(x, y) = f(xy). -/
noncomputable def pull (f : Module.Dual K H) : Module.Dual K (H ⊗[K] H) :=
  f ∘ₗ LinearMap.mul' K H

/-- The star product on functions of two group variables. -/
noncomputable def starTwo (Δ : H →ₗ[K] H ⊗[K] H) (F G : Module.Dual K (H ⊗[K] H)) :
    Module.Dual K (H ⊗[K] H) :=
  extP F G ∘ₗ (TensorProduct.tensorTensorTensorComm K H H H H).toLinearMap ∘ₗ
    TensorProduct.map Δ Δ

/-- The associator of two maps H → H ⊗ H, whose diagonal value is the coassociativity defect. -/
noncomputable def assocr (A B : H →ₗ[K] H ⊗[K] H) : H →ₗ[K] H ⊗[K] (H ⊗[K] H) :=
  (TensorProduct.assoc K H H H).toLinearMap ∘ₗ A.rTensor H ∘ₗ B - A.lTensor H ∘ₗ B

theorem main :
    ∀ (K H : Type) [CommRing K] [Ring H] [Algebra K H] [Module.Free K H]
      (Δ : H →ₗ[K] H ⊗[K] H),
      -- the star product determines Δ
      (∀ Δ' : H →ₗ[K] H ⊗[K] H, (∀ f g, starP Δ f g = starP Δ' f g) → Δ = Δ') ∧
      -- associativity is coassociativity
      ((∀ f g h, starP Δ (starP Δ f g) h = starP Δ f (starP Δ g h)) ↔ assocr Δ Δ = 0) ∧
      -- a functional is a unit for the star product exactly when it is a counit for Δ
      (∀ ε : Module.Dual K H, (∀ f, starP Δ ε f = f ∧ starP Δ f ε = f) ↔
        ∀ x, TensorProduct.lid K H (ε.rTensor H (Δ x)) = x ∧
          TensorProduct.rid K H (ε.lTensor H (Δ x)) = x) ∧
      -- compatibility with the group law is multiplicativity of Δ
      ((∀ f g, pull (starP Δ f g) = starTwo Δ (pull f) (pull g)) ↔
        ∀ x y, Δ (x * y) = Δ x * Δ y) ∧
      -- gauge equivalence on both sides
      (∀ (Δ' : H →ₗ[K] H ⊗[K] H) (T : H →ₗ[K] H),
        ((∀ f g, starP Δ' f g ∘ₗ T = starP Δ (f ∘ₗ T) (g ∘ₗ T)) ↔
          TensorProduct.map T T ∘ₗ Δ = Δ' ∘ₗ T) ∧
        ((∀ f, pull f ∘ₗ TensorProduct.map T T = pull (f ∘ₗ T)) ↔
          ∀ x y, T (x * y) = T x * T y)) ∧
      -- Maurer-Cartan equation for perturbations of a coassociative Δ
      (assocr Δ Δ = 0 → ∀ m : H →ₗ[K] H ⊗[K] H,
        ((∀ f g h, starP (Δ + m) (starP (Δ + m) f g) h = starP (Δ + m) f (starP (Δ + m) g h)) ↔
          (assocr Δ m + assocr m Δ) + assocr m m = 0)) := by
  sorry

end OMA.S_mo_337999
