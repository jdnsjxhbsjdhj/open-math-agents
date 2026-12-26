import OMAStatements.S_mo_180561
import Mathlib

namespace OMA_Helpers
open Matrix

lemma expand {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℤ) (hQ : Qᵀ = -Q)
    (v w : n → ℤ) :
    (1 + (2:ℤ) • vecMulVec v w)ᵀ * Q * (1 + (2:ℤ) • vecMulVec v w)
      = Q + (2:ℤ) • (vecMulVec (Q *ᵥ v) w - vecMulVec w (Q *ᵥ v)) := by
  have h1 : v ᵥ* Q = -(Q *ᵥ v) := by
    rw [← mulVec_transpose, hQ, neg_mulVec]
  have h2 : (Q *ᵥ v) ⬝ᵥ v = 0 := by
    have h3 : (v ᵥ* Q) ⬝ᵥ v = v ⬝ᵥ (Q *ᵥ v) := (dotProduct_mulVec v Q v).symm
    rw [h1, neg_dotProduct, dotProduct_comm v] at h3
    omega
  have h4 : vecMulVec w v * Q = - vecMulVec w (Q *ᵥ v) := by
    rw [vecMulVec_mul, h1]
    ext i j
    simp [vecMulVec_apply]
  have h5 : vecMulVec w (Q *ᵥ v) * vecMulVec v w = 0 := by
    rw [vecMulVec_mul_vecMulVec, h2]
    ext i j
    simp [vecMulVec_apply]
  rw [transpose_add, transpose_one, transpose_smul, transpose_vecMulVec, add_mul, one_mul,
    smul_mul_assoc, h4, mul_add, mul_one, add_mul, mul_smul_comm, mul_vecMulVec,
    mul_smul_comm, smul_mul_assoc, neg_mul, h5]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.zero_apply, smul_eq_mul]
  ring

lemma key (g : ℕ) (J Q : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (hJ : J = Matrix.fromBlocks 0 1 (-1) 0) (hQ : Qᵀ = -Q)
    (h : ∀ M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      Mᵀ * J * M = J → (∀ i j, (2 : ℤ) ∣ (M - 1) i j) → Mᵀ * Q * M = Q) :
    ∃ c : ℤ, Q = c • J := by
  have hJt : Jᵀ = -J := by
    subst hJ
    simp [fromBlocks_transpose, fromBlocks_neg]
  have par : ∀ v i j, (Q *ᵥ v) i * (J *ᵥ v) j = (J *ᵥ v) i * (Q *ᵥ v) j := by
    intro v i j
    have := h (1 + (2:ℤ) • vecMulVec v (J *ᵥ v)) (by rw [expand J hJt]; simp)
      (by
        intro i j
        rw [add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]
        exact dvd_mul_right _ _)
    rw [expand Q hQ] at this
    have h2 := congrFun (congrFun this i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply,
      smul_eq_mul] at h2
    linarith
  have pol : ∀ i j a b, Q i a * J j b + Q i b * J j a = J i a * Q j b + J i b * Q j a := by
    intro i j a b
    have h1 := par (Pi.single a 1 + Pi.single b 1) i j
    have h2 := par (Pi.single a 1) i j
    have h3 := par (Pi.single b 1) i j
    simp only [mulVec_add, mulVec_single_one, Pi.add_apply, col_apply] at h1 h2 h3
    linarith
  rcases Nat.eq_zero_or_pos g with h0 | h0
  · subst h0
    exact ⟨0, by ext i; rcases i with i | i <;> exact i.elim0⟩
  let j0 : Fin g ⊕ Fin g := Sum.inl ⟨0, h0⟩
  let b0 : Fin g ⊕ Fin g := Sum.inr ⟨0, h0⟩
  have e1 : J j0 b0 = 1 := by subst hJ; simp [j0, b0]
  have e2 : ∀ a, a ≠ b0 → J j0 a = 0 := by
    intro a ha
    subst hJ
    rcases a with a | a
    · simp [j0]
    · simp only [j0, fromBlocks_apply₁₂]
      exact one_apply_ne (fun hh => ha (by rw [← hh]))
  have e3 : ∀ i, i ≠ j0 → J i b0 = 0 := by
    intro a ha
    subst hJ
    rcases a with a | a
    · simp only [b0, fromBlocks_apply₁₂]
      exact one_apply_ne (fun hh => ha (by rw [hh]))
    · simp [b0]
  have qa : ∀ i j, Q j i = - Q i j := fun i j => congrFun (congrFun hQ i) j
  have ja : ∀ i j, J j i = - J i j := fun i j => congrFun (congrFun hJt i) j
  refine ⟨Q j0 b0, ?_⟩
  ext i a
  have h1 := pol i j0 a b0
  rw [e1] at h1
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases ha : a = b0 <;> by_cases hi : i = j0
  · rw [ha, hi, e1]; ring
  · rw [ha, e1, e3 i hi] at h1; rw [ha, e3 i hi]; linarith
  · have h2 := pol a j0 j0 b0
    have h3 : Q j0 j0 = 0 := by have := qa j0 j0; omega
    rw [e1, e2 j0 (by simp [j0, b0]), ja j0 a, e2 a ha, h3, qa j0 a] at h2
    rw [hi, e2 a ha]; linarith
  · rw [e2 a ha, e3 i hi] at h1; linarith

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_180561.main := by
  intro g J hJ Γ hΓ
  refine ⟨fun Q hQ => ⟨fun h => ?_, ?_⟩, ?_⟩
  · exact OMA_Helpers.key g J Q hJ hQ (fun M h1 h2 => h M ((hΓ M).2 ⟨h1, h2⟩))
  · rintro ⟨c, rfl⟩ M hM
    rw [Matrix.mul_smul, Matrix.smul_mul, ((hΓ M).1 hM).1]
  · intro X act F hF hact hinv x
    refine OMA_Helpers.key g J (F x) hJ (hF x) (fun M h1 h2 => ?_)
    have hM := (hΓ M).2 ⟨h1, h2⟩
    have := hinv M hM x
    rwa [hact M hM x] at this
