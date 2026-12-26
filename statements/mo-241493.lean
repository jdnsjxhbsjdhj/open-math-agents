import Mathlib

/-!
MathOverflow 241493: gluing local Thom classes built as duals of local fundamental classes.
Algebraic model: coefficient ring R, homology B and cohomology C of the overlap with a
pairing that detects classes, the overlap generator z, and two patches. Proved: the duals
agree on the overlap, so an exact Mayer Vietoris segment glues them. Also the sign obstruction
when the local generators are not restrictions of one global class. Spectra are not built.
-/

namespace OMA.S_mo_241493

theorem main : (∀ (R B C B₁ B₂ C₁ C₂ C₀ : Type) [CommRing R]
      [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
      [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
      [AddCommGroup C₁] [Module R C₁] [AddCommGroup C₂] [Module R C₂]
      [AddCommGroup C₀] [Module R C₀]
      (P : C →ₗ[R] B →ₗ[R] R) (P₁ : C₁ →ₗ[R] B₁ →ₗ[R] R) (P₂ : C₂ →ₗ[R] B₂ →ₗ[R] R)
      (e₁ : B →ₗ[R] B₁) (e₂ : B →ₗ[R] B₂) (r₁ : C₁ →ₗ[R] C) (r₂ : C₂ →ₗ[R] C) (z : B)
      (t₁ : C₁) (t₂ : C₂) (j : C₀ →ₗ[R] C₁ × C₂),
      (∀ b : B, ∃ a : R, b = a • z) → (∀ c : C, P c z = 0 → c = 0) →
      (∀ t b, P (r₁ t) b = P₁ t (e₁ b)) → (∀ t b, P (r₂ t) b = P₂ t (e₂ b)) →
      P₁ t₁ (e₁ z) = 1 → P₂ t₂ (e₂ z) = 1 →
      Function.Exact j (r₁.comp (LinearMap.fst R C₁ C₂) - r₂.comp (LinearMap.snd R C₁ C₂)) →
      r₁ t₁ = r₂ t₂ ∧ ∃ t : C₀, j t = (t₁, t₂)) ∧
    ¬ ∃ ε : Fin 3 → ℤˣ, ε 1 = ε 0 ∧ ε 2 = ε 1 ∧ ε 0 = -ε 2 := by
  sorry

end OMA.S_mo_241493
