import OMAStatements.S_mo_225490
open OMA.S_mo_225490 Matrix Norms.L2Operator
-- B ↦ blockDiagonal (B, ..., B) is a star homomorphism, hence norm-contractive, and it commutes with traceFree.
-- Its five homomorphism laws and the compatibility with traceFree are checked entrywise by one simp/grind call.
theorem OMA.solution : type_of% @OMA.S_mo_225490.main := by
  intro r n _ h A
  refine (congrArg norm ?_).trans_le (NonUnitalStarAlgHom.norm_apply_le (⟨⟨⟨⟨fun B => blockDiagonal fun _ => B, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩ : _ →⋆ₙₐ[ℂ] _) (traceFree A)) <;> intros <;> ext ⟨i, k⟩ ⟨j, l⟩ <;> simp [traceFree, trace_blockDiagonal, blockDiagonal_apply, one_apply, ← blockDiagonal_mul] <;> grind [n.cast_ne_zero (R := ℂ)]
