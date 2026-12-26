import Mathlib

/- MathOverflow 310387. First homology of the boundary N of a 2-complex thickened in dimension four, presented by the block matrix (0, A^T; A, B), where the rows of A are the exponent sums of the words and B records linking and framings of the attaching circles. -/
namespace OMA.S_mo_310387

open Matrix

/-- The abelian group presented by the columns of an integer matrix. -/
abbrev Cok {m n : Type} [Fintype n] (M : Matrix m n ℤ) : Type :=
  (m → ℤ) ⧸ (LinearMap.range M.mulVecLin).toAddSubgroup

theorem main : (∀ (n k : ℕ) (A : Matrix (Fin k) (Fin n) ℤ) (Y : Matrix (Fin n) (Fin k) ℤ),
      Nonempty (Cok (fromBlocks 0 Aᵀ A (A * Y + Yᵀ * Aᵀ)) ≃+ Cok Aᵀ × Cok A)) ∧
    Nonempty (Cok (!![2, -2; 2, 3] : Matrix (Fin 2) (Fin 2) ℤ) ≃+ ZMod 10) ∧
    Nonempty (Cok (!![2, 2; -2, 3] : Matrix (Fin 2) (Fin 2) ℤ) ≃+ ZMod 10) ∧
    IsEmpty (ZMod 10 × ZMod 10 ≃+ ZMod 2 × ZMod 2 × ZMod 5) ∧
    Nonempty (Cok (fromBlocks 0 !![2] !![2] !![0] : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ) ≃+ ZMod 2 × ZMod 2) ∧
    Nonempty (Cok (fromBlocks 0 !![2] !![2] !![1] : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ) ≃+ ZMod 4) := by
  sorry

end OMA.S_mo_310387
