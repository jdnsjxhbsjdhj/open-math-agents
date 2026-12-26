import OMAStatements.S_mo_273856
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273856.main := by
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ⊗ₜ[ℤ] (1 : LaurentPolynomial ℤ)
        = (1 : LaurentPolynomial ℤ) ⊗ₜ[ℤ] (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) := by
      apply h
      simp
    let p : LaurentPolynomial ℤ →ₗ[ℤ] ℤ :=
      (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)).toAddMonoidHom.toIntLinearMap
    let q : LaurentPolynomial ℤ →ₗ[ℤ] ℤ :=
      (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)).toAddMonoidHom.toIntLinearMap
    have h2 := congrArg (fun t => LinearMap.mul' ℤ ℤ (TensorProduct.map p q t)) h1
    simp [p, q] at h2
  · rintro X _ _ ⟨n, f, g, h⟩
    let e : Fin (n + 1) ↪ X := Fin.valEmbedding.trans (Infinite.natEmbedding X)
    let A : Matrix (Fin (n + 1)) (Fin n) (LaurentPolynomial ℤ) := fun a i => f i (e a)
    let B : Matrix (Fin n) (Fin (n + 1)) (LaurentPolynomial ℤ) := fun i a => g i (e a)
    have h1 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (LaurentPolynomial ℤ)) = A * B := by
      ext1 a b
      rw [Matrix.mul_apply, Matrix.one_apply, ← h (e a) (e b)]
      simp only [e.injective.eq_iff]
    have h2 := Matrix.rank_mul_le_left A B
    rw [← h1, Matrix.rank_one, Fintype.card_fin] at h2
    have h3 := A.rank_le_width
    omega
