import OMAStatements.S_mo_332603
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_332603

lemma JJ (p q : ℕ) : J p q * J p q = 1 := by
  simp [J, Matrix.fromBlocks_multiply]

lemma mem_so {p q : ℕ} {X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ} :
    X ∈ soPQ p q ↔ X.transpose * J p q = -(J p q * X) := by
  rw [← add_eq_zero_iff_eq_neg]; rfl

lemma tr {p q : ℕ} {X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ}
    (h : X ∈ soPQ p q) : X.transpose ∈ soPQ p q := by
  rw [mem_so] at h ⊢
  rw [Matrix.transpose_transpose]
  have h2 : J p q * (X.transpose * J p q) * J p q = J p q * (-(J p q * X)) * J p q := by rw [h]
  have h3 : J p q * (X.transpose * J p q) * J p q = J p q * X.transpose := by
    rw [mul_assoc, mul_assoc, JJ, mul_one]
  have h4 : J p q * (-(J p q * X)) * J p q = -(X * J p q) := by
    rw [mul_neg, ← mul_assoc, JJ, one_mul, neg_mul]
  rw [h3, h4] at h2
  rw [h2, neg_neg]

lemma lie {p q : ℕ} {X Y : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ}
    (hX : X ∈ soPQ p q) (hY : Y ∈ soPQ p q) : X * Y - Y * X ∈ soPQ p q := by
  rw [mem_so] at *
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, sub_mul,
    mul_assoc, mul_assoc, hX, hY, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, hX, hY]
  noncomm_ring

lemma mem_p {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ) :
    Matrix.fromBlocks 0 B B.transpose 0 ∈ pSub p q := by
  refine ⟨?_, ?_⟩
  · rw [mem_so]
    simp [J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
  · simp [Matrix.fromBlocks_transpose]

lemma p_form {p q : ℕ} {X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ} (h : X ∈ pSub p q) :
    Matrix.fromBlocks 0 X.toBlocks₁₂ X.toBlocks₁₂.transpose 0 = X := by
  obtain ⟨h1, h2⟩ := h
  rw [mem_so, h2] at h1
  have e : ∀ i j, X j i = X i j := fun i j => congrFun (congrFun h2 i) j
  rw [← Matrix.fromBlocks_toBlocks X] at h1
  simp only [J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg, Matrix.fromBlocks_inj] at h1
  obtain ⟨a, -, -, d⟩ := h1
  ext (i | i) (j | j)
  · have := congrFun (congrFun a i) j
    simp [Matrix.toBlocks₁₁] at this ⊢
    linarith
  · rfl
  · exact e _ _
  · have := congrFun (congrFun d i) j
    simp [Matrix.toBlocks₂₂] at this ⊢
    linarith

def eqv (p q : ℕ) : pSub p q ≃ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ where
  toFun X := X.1.toBlocks₁₂
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun B := ⟨_, mem_p B⟩
  left_inv X := Subtype.ext (p_form X.2)
  right_inv B := by simp

theorem sol : type_of% @OMA.S_mo_332603.main := by
  intro p q
  refine ⟨fun X h => tr h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro X ⟨⟨-, h1⟩, ⟨-, h2⟩⟩
    rw [Submodule.mem_bot]
    ext i j
    have := congrFun (congrFun (h2.symm.trans h1) i) j
    simp only [Matrix.neg_apply] at this
    simp only [Matrix.zero_apply]
    linarith
  · apply le_antisymm
    · exact sup_le (fun X h => h.1) (fun X h => h.1)
    · intro X h
      rw [Submodule.mem_sup]
      refine ⟨(1/2 : ℝ) • (X - X.transpose),
        ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ h (tr h)), ?_⟩,
        (1/2 : ℝ) • (X + X.transpose),
        ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ h (tr h)), ?_⟩, ?_⟩
      · ext i j; simp; ring
      · ext i j; simp; ring
      · ext i j; simp; ring
  · rintro X ⟨hX, tX⟩ Y ⟨hY, tY⟩
    refine ⟨lie hX hY, ?_⟩
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, tX, tY]
    noncomm_ring
  · rintro X ⟨hX, tX⟩ Y ⟨hY, tY⟩
    refine ⟨lie hX hY, ?_⟩
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, tX, tY]
    noncomm_ring
  · rintro X ⟨hX, tX⟩ Y ⟨hY, tY⟩
    refine ⟨lie hX hY, ?_⟩
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, tX, tY]
    noncomm_ring
  · rw [(eqv p q).finrank_eq, Module.finrank_matrix]
    simp

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_332603.main := by
  exact OMA_Helpers.sol
