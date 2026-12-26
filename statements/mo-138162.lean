import Mathlib

namespace OMA.S_mo_138162

theorem main :
    ∀ (n m : ℕ) (A₀ : Matrix (Fin n) (Fin n) ℝ)
      (A : Fin m → Matrix (Fin n) (Fin n) ℝ),
      LinearIndependent ℝ A →
      ∀ (P : Matrix (Fin n) (Fin n) ℝ),
      P.PosSemidef →
      ∀ (x : Fin m → ℝ),
      A₀ + ∑ i : Fin m, x i • A i = P →
      let G : Matrix (Fin m) (Fin m) ℝ := fun i j => Matrix.trace (Matrix.transpose (A i) * A j)
      let b : Fin m → ℝ := fun i => Matrix.trace (Matrix.transpose (A i) * (P - A₀))
      G.PosDef ∧ x = G⁻¹.mulVec b ∧
        ∀ y : Fin m → ℝ, A₀ + ∑ i : Fin m, y i • A i = P → y = x := by
  sorry

end OMA.S_mo_138162
