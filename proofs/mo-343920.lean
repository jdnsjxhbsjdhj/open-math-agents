import OMAStatements.S_mo_343920
import Mathlib

namespace OMA_Helpers
open Matrix OMA.S_mo_343920

variable {g : ℕ} {R : Type} [CommRing R]

lemma symm_iff (A B C D : Matrix (Fin g) (Fin g) R) :
    fromBlocks A B C D ∈ symplecticGroup (Fin g) R ↔
      Aᵀ * C = Cᵀ * A ∧ Aᵀ * D - Cᵀ * B = 1 ∧ Bᵀ * D = Dᵀ * B := by
  rw [SymplecticGroup.mem_iff', J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_inj]
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero, Matrix.neg_mul]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [add_neg_eq_zero] at h1; exact h1.symm
    · rw [← neg_inj, ← h2]; abel
    · rw [add_neg_eq_zero] at h4; exact h4.symm
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1]; abel
    · rw [← h2]; abel
    · have := congrArg transpose h2
      simp only [transpose_sub, transpose_mul, transpose_transpose, transpose_one] at this
      rw [← this]; abel
    · rw [h3]; abel

lemma hb_iff (P : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) (h : Handlebody P) :
    ∃ A B D : Matrix (Fin g) (Fin g) R, P = fromBlocks A B 0 D ∧ IsUnit A ∧ IsUnit D := by
  obtain ⟨h1, h2⟩ := h
  have e := fromBlocks_toBlocks P
  rw [h2] at e
  refine ⟨_, _, _, e.symm, ?_⟩
  rw [← e, symm_iff] at h1
  have h3 := h1.2.1
  simp only [transpose_zero, Matrix.zero_mul, sub_zero] at h3
  refine ⟨?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, ← det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact IsUnit.of_mul_eq_one _ h3
  · exact IsUnit.of_mul_eq_one_right _ h3

lemma block (A B D A' B' D' : Matrix (Fin g) (Fin g) R)
    (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) :
    (fromBlocks A B 0 D * M * fromBlocks A' B' 0 D').toBlocks₂₁ = D * M.toBlocks₂₁ * A' := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [fromBlocks_multiply, fromBlocks_multiply, toBlocks_fromBlocks₂₁]
  simp

lemma sub_iff (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) :
    Subsingleton (H1 M) ↔ IsUnit M.toBlocks₂₁.det := by
  rw [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top,
    ← Matrix.isUnit_iff_isUnit_det]
  change Function.Surjective M.toBlocks₂₁.mulVec ↔ _
  rw [Matrix.mulVec_surjective_iff_exists_right_inverse]
  constructor
  · rintro ⟨B, hB⟩
    exact IsUnit.of_mul_eq_one _ hB
  · rintro h
    exact h.exists_right_inv

lemma part1 (P M Q : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) (hP : Handlebody P)
    (hQ : Handlebody Q) : Nonempty (H1 (P * M * Q) ≃ₗ[R] H1 M) := by
  obtain ⟨A, B, D, rfl, -, hD⟩ := hb_iff P hP
  obtain ⟨A', B', D', rfl, hA, -⟩ := hb_iff Q hQ
  obtain ⟨⟨D, E, h1, h2⟩, rfl⟩ := hD
  obtain ⟨⟨A', F, h3, h4⟩, rfl⟩ := hA
  let e : (Fin g → R) ≃ₗ[R] (Fin g → R) := Matrix.toLin'OfInv h2 h1
  have he : ∀ x, (e : (Fin g → R) →ₗ[R] (Fin g → R)) x = D *ᵥ x := fun x => rfl
  refine ⟨(Submodule.Quotient.equiv _ _ e ?_).symm⟩
  rw [block]
  ext x
  simp only [Submodule.mem_map, LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨F *ᵥ y, ?_⟩
    erw [he]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, h3, Matrix.mul_one]
  · rintro ⟨y, rfl⟩
    refine ⟨_, ⟨A' *ᵥ y, rfl⟩, ?_⟩
    erw [he]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma part2 (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) (hM : M ∈ symplecticGroup (Fin g) R) :
    IsUnit M.toBlocks₂₁.det ↔
      ∃ P Q, Handlebody P ∧ Handlebody Q ∧ M = P * Matrix.J (Fin g) R * Q := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro h
    obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, M = fromBlocks A B C D :=
      ⟨_, _, _, _, (fromBlocks_toBlocks M).symm⟩
    rw [toBlocks_fromBlocks₂₁] at h
    obtain ⟨⟨C, E, h1, h2⟩, rfl⟩ := h
    simp only at hM ⊢
    have hs := ((symm_iff _ _ _ _).1 hM).1
    have h1t : Eᵀ * Cᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
    have hX : (A * E)ᵀ = A * E := by
      calc (A * E)ᵀ = Eᵀ * (Aᵀ * C) * E := by
            rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
        _ = (Eᵀ * Cᵀ) * (A * E) := by rw [hs]; simp only [Matrix.mul_assoc]
        _ = A * E := by rw [h1t, Matrix.one_mul]
    have hP : ∀ X : Matrix (Fin g) (Fin g) R, Xᵀ = X →
        fromBlocks 1 X 0 1 ∈ symplecticGroup (Fin g) R := by
      intro X hX
      rw [symm_iff]; simp [hX]
    have hQ : fromBlocks C D 0 (A * E * D - B) =
        (-J (Fin g) R) * fromBlocks 1 (-(A * E)) 0 1 * fromBlocks A B C D := by
      rw [J, fromBlocks_neg, fromBlocks_multiply, fromBlocks_multiply]
      simp [Matrix.mul_assoc, h2, sub_eq_add_neg, add_comm]
    refine ⟨fromBlocks 1 (A * E) 0 1, fromBlocks C D 0 (A * E * D - B),
      ⟨hP _ hX, by simp⟩, ⟨?_, by simp⟩, ?_⟩
    · rw [hQ]
      exact mul_mem (mul_mem (SymplecticGroup.neg_mem (SymplecticGroup.J_mem _ _))
        (hP _ (by rw [transpose_neg, hX]))) hM
    · rw [J, fromBlocks_multiply, fromBlocks_multiply]
      simp [Matrix.mul_assoc, h2]
  · rintro ⟨P, Q, hP, hQ, rfl⟩
    obtain ⟨A, B, D, rfl, -, hD⟩ := hb_iff P hP
    obtain ⟨A', B', D', rfl, hA, -⟩ := hb_iff Q hQ
    rw [block, J, toBlocks_fromBlocks₂₁, Matrix.mul_one]
    exact hD.mul hA

end OMA_Helpers

open Matrix OMA.S_mo_343920 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_343920.main := by
  intro g R _
  refine ⟨part1, fun M hM => ⟨sub_iff M, (sub_iff M).trans (part2 M hM)⟩, ?_, ?_⟩
  · intro S _ f K hK
    constructor
    · rw [sub_iff, Matrix.map_mul, hK, Matrix.mul_one, J, fromBlocks_map, toBlocks_fromBlocks₂₁]
      simp
    · refine ⟨Submodule.quotEquivOfEqBot _ ?_⟩
      rw [hK, ← fromBlocks_one, toBlocks_fromBlocks₂₁]
      simp
  · intro T hT
    rw [symm_iff]
    simp [hT]
