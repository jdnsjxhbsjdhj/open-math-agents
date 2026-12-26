import Mathlib

/- Split representation model at a point for the infinite cyclic group. Two complex characters stay distinct after adding any common finite dimensional representation. Determinants of the generator recover the character. This distinguishes classes in the group completion of the direct sum monoid and makes no Bott periodicity or proper theory claim. -/
namespace OMA.S_mo_461201

open Matrix

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (a b : ℂ),
    A.det ≠ 0 → a ≠ 0 → b ≠ 0 →
    ((∃ P : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ, P.det ≠ 0 ∧
      P * Matrix.fromBlocks (a • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 A =
        Matrix.fromBlocks (b • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 A * P) ↔ a = b) := by
  sorry

end OMA.S_mo_461201
