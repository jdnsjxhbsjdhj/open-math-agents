import OMAStatements.S_mo_317648
import Mathlib

open OMA.S_mo_317648 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_317648.main := by
  constructor
  · intro n R _ G _ χ
    have e : ∀ M ∈ diagSubmodule R n, diagonal (fun i => M i i) = M := fun M => IsDiag.diagonal_diag
    refine ⟨fun g M i j => by simp [adMat]; ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨Submodule.disjoint_def.2 fun M hd ho => e M hd ▸ by simp [ho _],
        codisjoint_iff_le_sup.2 fun M _ => Submodule.mem_sup.2
          ⟨_, isDiag_diagonal M.diag, _, fun i => ?_, add_sub_cancel _ _⟩⟩,
      fun g M hM => e M hM ▸ ?_,
      fun g M hM i => by simp [adMat, hM i],
      fun A B hA hB => e A hA ▸ e B hB ▸ ?_,
      fun A B hA hB i => e A hA ▸ ?_⟩ <;>
    simp [adMat, mul_assoc, mul_comm, mul_add, add_mul, mul_sub, sub_mul,
      ← mul_assoc (diagonal _) (diagonal _)]
  · intro k _ h2 G _ c hc χ hdet
    refine ⟨fun h => h2 ?_, fun h => h2 ?_⟩ <;>
    simp [h, ← Units.val_mul, ← map_mul, hc] at hdet <;>
    grind
