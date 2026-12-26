import OMAStatements.S_mo_366838
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_366838 Matrix

variable {R : Type} [CommRing R] {r h : ℕ}

lemma proj_emb (M : Matrix (SymplIdx h) (SymplIdx h) R) : projMat r h (embMat r h M) = M := by
  simp [projMat, embMat, fromBlocks_toBlocks]

lemma emb_sympl (M : Matrix (SymplIdx h) (SymplIdx h) R) (hM : IsSympl M) :
    IsSymplP (embMat r h M) := by
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, M = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks M).symm⟩
  simp only [IsSympl, OMA.S_mo_366838.J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_inj] at hM
  obtain ⟨h1, h2, h3, h4⟩ := hM
  simp at h1 h2 h3 h4
  simp only [IsSymplP, JP, embMat, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj,
    ← fromBlocks_one, fromBlocks_neg, ← fromBlocks_zero, fromBlocks_add]
  simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, fromBlocks_neg, h1, h2, h3, h4]

lemma proj_sympl (M : Matrix (PIdx r h) (PIdx r h) R) (hM : IsParabolic r h M) :
    IsSympl (projMat r h M) := by
  obtain ⟨hs, h1, h2, h3, h4, h5, h6⟩ := hM
  have key : ∀ i j : SymplIdx h, (M.transpose * JP r h R * M)
      (Sum.map Sum.inr Sum.inr i) (Sum.map Sum.inr Sum.inr j)
      = JP r h R (Sum.map Sum.inr Sum.inr i) (Sum.map Sum.inr Sum.inr j) := by
    intro i j; rw [hs]
  have e4 : ∀ i j, M (Sum.inr (Sum.inl i)) (Sum.inl (Sum.inr j)) = 0 := fun i j =>
    congrFun (congrFun h4 i) j
  have e6 : ∀ i j, M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = 0 := fun i j =>
    congrFun (congrFun h6 i) j
  unfold IsSympl
  ext i j
  have k := key i j
  rcases i with i | i <;> rcases j with j | j <;>
  simpa [Matrix.mul_apply, JP, OMA.S_mo_366838.J, projMat, Fintype.sum_sum_type, e4, e6,
    Matrix.one_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂] using k

lemma proj_mul (M N : Matrix (PIdx r h) (PIdx r h) R) (hM : IsParabolic r h M)
    (hN : IsParabolic r h N) : projMat r h (M * N) = projMat r h M * projMat r h N := by
  obtain ⟨-, h1, -, -, -, h5, -⟩ := hM
  obtain ⟨-, -, -, -, h4, -, h6⟩ := hN
  have e1 : ∀ i j, M (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl j)) = 0 := fun i j =>
    congrFun (congrFun h1 i) j
  have e5 : ∀ i j, M (Sum.inr (Sum.inr i)) (Sum.inl (Sum.inl j)) = 0 := fun i j =>
    congrFun (congrFun h5 i) j
  have e4 : ∀ i j, N (Sum.inr (Sum.inl i)) (Sum.inl (Sum.inr j)) = 0 := fun i j =>
    congrFun (congrFun h4 i) j
  have e6 : ∀ i j, N (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = 0 := fun i j =>
    congrFun (congrFun h6 i) j
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
  simp [Matrix.mul_apply, projMat, Fintype.sum_sum_type, e1, e4, e5, e6,
    toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]

lemma emb_mul (M N : Matrix (SymplIdx h) (SymplIdx h) R) :
    embMat r h (M * N) = embMat r h M * embMat r h N := by
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, M = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks M).symm⟩
  obtain ⟨A', B', C', D', rfl⟩ : ∃ A B C D, N = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks N).symm⟩
  simp [embMat, fromBlocks_multiply, fromBlocks_add]

lemma emb_par (M : Matrix (SymplIdx h) (SymplIdx h) R) (hM : IsSympl M) :
    IsParabolic r h (embMat r h M) :=
  ⟨emb_sympl M hM, by simp [embMat], by simp [embMat], by simp [embMat], by simp [embMat],
    by simp [embMat], by simp [embMat]⟩

lemma cusp_eq (hr : 0 < r) : cuspTrans r h R hr =
    fromBlocks 1 (fromBlocks (Matrix.single ⟨0, hr⟩ ⟨0, hr⟩ 1) 0 0 0) 0 1 := by
  unfold cuspTrans
  ext i j
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [Matrix.single_apply, Matrix.one_apply]

lemma cusp_par (hr : 0 < r) : IsParabolic r h (cuspTrans r h R hr) := by
  rw [cusp_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [IsSymplP, JP, fromBlocks_transpose, fromBlocks_multiply]
  all_goals
    ext i j
    simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_366838.main := by
  intro R _ r h
  refine ⟨emb_sympl, fun M => ⟨fun hM => ?_, emb_par M⟩, proj_emb, emb_mul, proj_mul,
    proj_sympl, ?_⟩
  · have := proj_sympl _ hM
    rwa [proj_emb] at this
  · intro _ hr
    refine ⟨cusp_par hr, ?_, ?_⟩
    · rw [cusp_eq]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
      simp [OMA.S_mo_366838.projMat, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
        Matrix.toBlocks₂₂, Matrix.one_apply]
    · intro H
      have := congrFun (congrFun H (Sum.inl (Sum.inl ⟨0, hr⟩))) (Sum.inr (Sum.inl ⟨0, hr⟩))
      simp [OMA.S_mo_366838.cuspTrans] at this
