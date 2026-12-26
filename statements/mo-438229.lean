import Mathlib

namespace OMA.S_mo_438229

theorem main : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] (f : Matrix (Fin n) (Fin n) ℂ → M), Continuous f →
    (∀ (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (A : Matrix (Fin n) (Fin n) ℂ), f (g.val * A * g⁻¹.val) = f A) →
    ∀ A B : Matrix (Fin n) (Fin n) ℂ, A.charpoly = B.charpoly → f A = f B := by
  sorry

end OMA.S_mo_438229
