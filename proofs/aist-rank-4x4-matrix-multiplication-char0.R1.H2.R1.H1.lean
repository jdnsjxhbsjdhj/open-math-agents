import OMAReductions.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1

/-!
Rank-nullity on the image of A. The projection 1 - T P kills precisely
the image of T. Thus the loss of rank is the dimension of the intersection
of the two images. Equality with the output dimension means that each
output column has a preimage under A, and the preimages assemble into W.
-/

open scoped Matrix

theorem OMA.solution : OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1.H1 := by
  intro I J K _ _ _ _ _ A T P leftInv
  let D : Matrix I I ℚ := 1 - T * P
  have kerD : D.mulVecLin.ker = T.mulVecLin.range := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    change (1 - T * P) *ᵥ x = 0 ↔ _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, ← Matrix.mulVec_mulVec]
    constructor
    · intro hx
      exact ⟨P *ᵥ x, hx.symm⟩
    · rintro ⟨y, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec y P T, leftInv, Matrix.one_mulVec]
  have full : T.rank = Fintype.card K := by
    have low := Matrix.rank_mul_le_right P T
    rw [leftInv, Matrix.rank_one] at low
    exact le_antisymm T.rank_le_card_width low
  let S := A.mulVecLin.range
  have dims : (D * A).rank + Module.finrank ℚ ↥(T.mulVecLin.range ⊓ S) = A.rank := by
    have rn := (D.mulVecLin.comp S.subtype).finrank_range_add_finrank_ker
    rw [← Submodule.finrank_map_subtype_eq S, LinearMap.ker_comp,
      Submodule.map_comap_eq, Submodule.range_subtype, kerD, LinearMap.range_comp,
      Submodule.range_subtype, inf_comm S] at rn
    rw [Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
    exact rn
  change A.rank = (D * A).rank + Fintype.card K ↔ _
  constructor
  · intro ranks
    have dim : Module.finrank ℚ ↥(T.mulVecLin.range ⊓ S) = T.rank :=
      (Nat.add_left_cancel (dims.trans ranks)).trans full.symm
    have contained : T.mulVecLin.range ≤ S :=
      inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left dim)
    have cols (k : K) : ∃ c : J → ℚ, A.mulVecLin c = T.col k :=
      contained (show T.col k ∈ T.mulVecLin.range from
        ⟨Pi.single k 1, Matrix.mulVec_single_one T k⟩)
    choose c hc using cols
    refine ⟨Matrix.of fun j k => c k j, ?_⟩
    ext i k
    exact congrFun (hc k) i
  · rintro ⟨W, hw⟩
    have contained : T.mulVecLin.range ≤ S := by
      rw [← hw, Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    rw [inf_eq_left.mpr contained] at dims
    rw [← full]
    exact dims.symm
