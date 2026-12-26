import Mathlib

/- Formal coefficient model for a smooth local deformation chart. With equal finite tangent dimensions and injective Kodaira–Spencer map, every triangular jet map whose nonlinear term depends only on earlier coefficients is bijective at every finite order. Separation of closed fibers is not identified with tangent injectivity. Existence of this chart for sheaves remains open here. -/
namespace OMA.S_mo_464089

theorem main : ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ks : V →ₗ[ℂ] W), Module.finrank ℂ V = Module.finrank ℂ W →
    Function.Injective ks →
    ∀ (n : ℕ) (R : (Fin n → V) → Fin n → W),
    (∀ i x y, (∀ j, j < i → x j = y j) → R x i = R y i) →
    Function.Bijective (fun x : Fin n → V => fun i => ks (x i) + R x i) := by
  sorry

end OMA.S_mo_464089
